{-# OPTIONS --safe --without-K #-}
-- The rank-table order on permutations is the Bruhat order.
--
-- For a permutation u of {0,…,n−1} put  P u i j = #{c < i | j ≤ u c}. A Bruhat step u → v exchanges the values at positions
-- a < b with u a < u b (this increases the number of inversions, `Lattice.Inversions`), and ≤B is the reflexive transitive
-- closure. `criterion`: u ≤B v iff P u i j ≤ P v i j for all i ≤ n and all j.
-- Reference: A. Björner, F. Brenti, Combinatorics of Coxeter Groups, Springer GTM 231, 2005, Theorem 2.1.5
-- (number and statement as quoted in secondary lecture notes; the book was not consulted).
module Lattice.BruhatCriterion where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Relation.Nullary.Decidable using (_×-dec_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Lattice.PermutationTable using (sumTo; bit; bit-yes; bit-no; sumTo-cong-<)

record Perm (n : ℕ) : Set where
  field
    to from : ℕ → ℕ
    to< : ∀ c → c < n → to c < n
    from< : ∀ y → y < n → from y < n
    from-to : ∀ c → c < n → from (to c) ≡ c
    to-from : ∀ y → y < n → to (from y) ≡ y
open Perm

ge : ℕ → ℕ → ℕ
ge j x = bit (j ≤? x)

P : (ℕ → ℕ) → ℕ → ℕ → ℕ
P u i j = sumTo i (λ c → ge j (u c))

_≈_ : ∀ {n} → Perm n → Perm n → Set
_≈_ {n} u v = ∀ c → c < n → to u c ≡ to v c

-- The transposition (a b).
swap : ℕ → ℕ → ℕ → ℕ
swap a b c with c ≟ a
... | yes _ = b
... | no _ with c ≟ b
...   | yes _ = a
...   | no _ = c

swap-a : ∀ a b → swap a b a ≡ b
swap-a a b with a ≟ a
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

swap-b : ∀ a b → swap a b b ≡ a
swap-b a b with b ≟ a
... | yes e = e
... | no _ with b ≟ b
...   | yes _ = refl
...   | no ne = ⊥-elim (ne refl)

swap-other : ∀ a b c → c ≢ a → c ≢ b → swap a b c ≡ c
swap-other a b c na nb with c ≟ a
... | yes e = ⊥-elim (na e)
... | no _ with c ≟ b
...   | yes e = ⊥-elim (nb e)
...   | no _ = refl

data Case (a b c : ℕ) : Set where
  is-a : c ≡ a → Case a b c
  is-b : c ≡ b → Case a b c
  other : c ≢ a → c ≢ b → Case a b c

case : ∀ a b c → Case a b c
case a b c with c ≟ a
... | yes e = is-a e
... | no na with c ≟ b
...   | yes e = is-b e
...   | no nb = other na nb

swap-invol : ∀ a b c → swap a b (swap a b c) ≡ c
swap-invol a b c with case a b c
... | is-a refl = trans (cong (swap a b) (swap-a a b)) (swap-b a b)
... | is-b refl = trans (cong (swap a b) (swap-b a b)) (swap-a a b)
... | other na nb = trans (cong (swap a b) (swap-other a b c na nb)) (swap-other a b c na nb)

swap< : ∀ {a b n} → a < n → b < n → ∀ c → c < n → swap a b c < n
swap< {a} {b} {n} a<n b<n c c<n with case a b c
... | is-a refl = subst (_< n) (sym (swap-a a b)) b<n
... | is-b refl = subst (_< n) (sym (swap-b a b)) a<n
... | other na nb = subst (_< n) (sym (swap-other a b c na nb)) c<n

exchange : ∀ {n} (u : Perm n) a b → a < n → b < n → Perm n
exchange u a b a<n b<n = record
  { to = λ c → to u (swap a b c)
  ; from = λ y → swap a b (from u y)
  ; to< = λ c c<n → to< u _ (swap< a<n b<n c c<n)
  ; from< = λ y y<n → swap< a<n b<n _ (from< u y y<n)
  ; from-to = λ c c<n → trans (cong (swap a b) (from-to u _ (swap< a<n b<n c c<n))) (swap-invol a b c)
  ; to-from = λ y y<n → trans (cong (to u) (swap-invol a b (from u y))) (to-from u y y<n) }

record Step {n} (u v : Perm n) : Set where
  constructor step
  field
    a b : ℕ
    a<b : a < b
    b<n : b < n
    up : to u a < to u b
    values : ∀ c → c < n → to v c ≡ to u (swap a b c)

data _≤B_ {n} (u : Perm n) (v : Perm n) : Set where
  done : u ≈ v → u ≤B v
  next : ∀ {w} → Step u w → w ≤B v → u ≤B v

_≤R_ : ∀ {n} → Perm n → Perm n → Set
_≤R_ {n} u v = ∀ i j → i ≤ n → P (to u) i j ≤ P (to v) i j

------------------------------------------------------------------------
-- A step raises the rank table.

-- Sequences agreeing off a.
one-point : ∀ i a (f g : ℕ → ℕ) → a < i → (∀ c → c < i → c ≢ a → f c ≡ g c) → sumTo i f + g a ≡ sumTo i g + f a
one-point (suc i) a f g a<si agree with a ≟ i
... | yes refl = trans (cong (λ s → (s + f a) + g a) (sumTo-cong-< a (λ c c<a → agree c (m<n⇒m<1+n c<a) (λ e → <-irrefl e c<a))))
      (trans (+-assoc (sumTo a g) (f a) (g a)) (trans (cong (sumTo a g +_) (+-comm (f a) (g a))) (sym (+-assoc (sumTo a g) (g a) (f a)))))
... | no a≢i = trans (swapʳ (sumTo i f) (f i) (g a))
      (trans (cong₂ _+_ (one-point i a f g a<i (λ c c<i → agree c (m<n⇒m<1+n c<i))) (agree i (n<1+n i) (λ e → a≢i (sym e))))
             (swapʳ (sumTo i g) (f a) (g i)))
  where
  a<i = ≤∧≢⇒< (≤-pred a<si) a≢i
  swapʳ : ∀ x y z → (x + y) + z ≡ (x + z) + y
  swapʳ x y z = trans (+-assoc x y z) (trans (cong (x +_) (+-comm y z)) (sym (+-assoc x z y)))

ge-mono : ∀ j {x y} → x ≤ y → ge j x ≤ ge j y
ge-mono j {x} {y} x≤y with j ≤? x
... | yes j≤x = ≤-reflexive (sym (bit-yes (j ≤? y) (≤-trans j≤x x≤y)))
... | no _ = z≤n

module _ {n} {u w : Perm n} (s : Step u w) where
  open Step s

  private
    a<n = <-trans a<b b<n
    g f : ℕ → ℕ → ℕ
    g j c = ge j (to u c)
    f j c = ge j (to w c)

    off : ∀ j c → c < n → c ≢ a → c ≢ b → f j c ≡ g j c
    off j c c<n na nb = cong (ge j) (trans (values c c<n) (cong (to u) (swap-other a b c na nb)))
    fa : ∀ j → f j a ≡ g j b
    fa j = cong (ge j) (trans (values a a<n) (cong (to u) (swap-a a b)))
    fb : ∀ j → f j b ≡ g j a
    fb j = cong (ge j) (trans (values b b<n) (cong (to u) (swap-b a b)))

    middle : ∀ i j → a < i → i ≤ b → sumTo i (f j) + g j a ≡ sumTo i (g j) + g j b
    middle i j a<i i≤b = trans (one-point i a (f j) (g j) a<i (λ c c<i ne → off j c (<-≤-trans c<i (≤-trans i≤b (<⇒≤ b<n))) ne (λ e → <-irrefl e (<-≤-trans c<i i≤b))))
      (cong (sumTo i (g j) +_) (fa j))

  middle-count : ∀ i j → a < i → i ≤ b → P (to w) i j + ge j (to u a) ≡ P (to u) i j + ge j (to u b)
  middle-count = middle

  step-raises : u ≤R w
  step-raises i j i≤n with a <? i | b <? i
  ... | no a≮i | _ = ≤-reflexive (sumTo-cong-< i (λ c c<i → sym (off j c (<-≤-trans c<i i≤n)
        (λ e → a≮i (subst (_< i) e c<i)) (λ e → a≮i (<-trans a<b (subst (_< i) e c<i))))))
  ... | yes a<i | no b≮i = +-cancelʳ-≤ (g j a) _ _ (≤-trans (+-monoʳ-≤ (sumTo i (g j)) (ge-mono j (<⇒≤ up)))
        (≤-reflexive (sym (middle i j a<i (≮⇒≥ b≮i)))))
  ... | yes a<i | yes b<i = ≤-reflexive (sym (+-cancelʳ-≡ (g j b) _ _ (trans e₂ e₁)))
    where
    h : ℕ → ℕ
    h c = sel (c ≟ a)
      where
      sel : Dec (c ≡ a) → ℕ
      sel (yes _) = f j a
      sel (no _) = g j c
    h-a : h a ≡ f j a
    h-a with a ≟ a
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne refl)
    h-other : ∀ c → c ≢ a → h c ≡ g j c
    h-other c ne with c ≟ a
    ... | yes e = ⊥-elim (ne e)
    ... | no _ = refl
    a≢b : b ≢ a
    a≢b e = <-irrefl (sym e) a<b
    -- Σh + g a = Σg + g b
    e₁ : sumTo i h + g j a ≡ sumTo i (g j) + g j b
    e₁ = trans (one-point i a h (g j) a<i (λ c _ ne → h-other c ne)) (cong (sumTo i (g j) +_) (trans h-a (fa j)))
    -- Σf + g b = Σh + g a
    agree : ∀ c → c < i → c ≢ b → f j c ≡ h c
    agree c c<i nb with c ≟ a
    ... | yes e = cong (f j) e
    ... | no na = off j c (<-≤-trans c<i i≤n) na nb
    e₂ : sumTo i (f j) + g j b ≡ sumTo i h + g j a
    e₂ = trans (cong (sumTo i (f j) +_) (sym (h-other b a≢b))) (trans (one-point i b (f j) h b<i agree) (cong (sumTo i h +_) (fb j)))

  step-strict : P (to u) (suc a) (to u b) < P (to w) (suc a) (to u b)
  step-strict = ≤-reflexive (trans (+-comm 1 _) (trans (cong (sumTo (suc a) (g (to u b)) +_) (sym (bit-yes (to u b ≤? to u b) ≤-refl)))
    (trans (sym (middle (suc a) (to u b) (n<1+n a) a<b)) (trans (cong (sumTo (suc a) (f (to u b)) +_) (bit-no (to u b ≤? to u a) (<⇒≱ up))) (+-identityʳ _)))))

soundness : ∀ {n} {u v : Perm n} → u ≤B v → u ≤R v
soundness (done e) i j i≤n = ≤-reflexive (sumTo-cong-< i (λ c c<i → cong (ge j) (e c (<-≤-trans c<i i≤n))))
soundness (next s r) i j i≤n = ≤-trans (step-raises s i j i≤n) (soundness r i j i≤n)

------------------------------------------------------------------------
-- Completeness.

-- The least c < n satisfying Q, if any.
least : ∀ {Q : ℕ → Set} → (∀ c → Dec (Q c)) → ∀ n → (∀ c → c < n → ¬ Q c) ⊎ (Σ ℕ λ c → c < n × Q c × (∀ d → d < c → ¬ Q d))
least Q? zero = inj₁ (λ c ())
least Q? (suc n) with least Q? n
... | inj₂ (c , c<n , qc , min) = inj₂ (c , m<n⇒m<1+n c<n , qc , min)
... | inj₁ none with Q? n
...   | yes qn = inj₂ (n , n<1+n n , qn , none)
...   | no ¬qn = inj₁ all
  where
  all : ∀ c → c < suc n → ¬ _
  all c c<sn qc with c ≟ n
  ... | yes refl = ¬qn qc
  ... | no ne = none c (≤∧≢⇒< (≤-pred c<sn) ne) qc

-- [j ≤ x ≤ t].
band : ℕ → ℕ → ℕ → ℕ
band j t x = sel (j ≤? x) (x ≤? t)
  where
  sel : Dec (j ≤ x) → Dec (x ≤ t) → ℕ
  sel (yes _) (yes _) = 1
  sel _ _ = 0

band-in : ∀ j t x → j ≤ x → x ≤ t → band j t x ≡ 1
band-in j t x p q with j ≤? x | x ≤? t
... | yes _ | yes _ = refl
... | yes _ | no nq = ⊥-elim (nq q)
... | no np | _ = ⊥-elim (np p)

band-out : ∀ j t x → ¬ (j ≤ x × x ≤ t) → band j t x ≡ 0
band-out j t x no-both with j ≤? x | x ≤? t
... | yes p | yes q = ⊥-elim (no-both (p , q))
... | yes _ | no _ = refl
... | no _ | _ = refl

ge-split : ∀ j t x → j ≤ suc t → ge j x ≡ ge (suc t) x + band j t x
ge-split j t x j≤st = go (x ≤? t)
  where
  lower : x ≤ t → Dec (j ≤ x) → ge j x ≡ band j t x
  lower x≤t (yes p) = trans (bit-yes (j ≤? x) p) (sym (band-in j t x p x≤t))
  lower x≤t (no np) = trans (bit-no (j ≤? x) np) (sym (band-out j t x (λ pq → np (proj₁ pq))))
  go : Dec (x ≤ t) → ge j x ≡ ge (suc t) x + band j t x
  go (yes x≤t) = trans (lower x≤t (j ≤? x)) (cong (_+ band j t x) (sym (bit-no (suc t ≤? x) (≤⇒≯ x≤t))))
  go (no x≰t) = trans (bit-yes (j ≤? x) (≤-trans j≤st (≰⇒> x≰t)))
    (sym (cong₂ _+_ (bit-yes (suc t ≤? x) (≰⇒> x≰t)) (band-out j t x (λ pq → x≰t (proj₂ pq)))))

Σband : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
Σband u j t i = sumTo i (λ c → band j t (u c))

P-split : ∀ u i j t → j ≤ suc t → P u i j ≡ P u i (suc t) + Σband u j t i
P-split u zero j t h = refl
P-split u (suc i) j t h = trans (cong₂ _+_ (P-split u i j t h) (ge-split j t (u i) h)) (mix (P u i (suc t)) (Σband u j t i) (ge (suc t) (u i)) (band j t (u i)))
  where
  mix : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  mix a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

sumTo-mono : ∀ {m k} f → m ≤′ k → sumTo m f ≤ sumTo k f
sumTo-mono f ≤′-refl = ≤-refl
sumTo-mono f (≤′-step le) = ≤-trans (sumTo-mono f le) (m≤m+n _ _)

module _ {n} (u v : Perm n) (u≤v : u ≤R v) where

  -- At the first difference a there is a step u → w with w ≤R v.
  module First (a : ℕ) (a<n : a < n) (diff : to u a ≢ to v a) (same : ∀ c → c < a → to u c ≡ to v c) where

    private
      ua = to u a
      t = to v a

      prefix : ∀ j → P (to u) a j ≡ P (to v) a j
      prefix j = sumTo-cong-< a (λ c c<a → cong (ge j) (same c c<a))

    ua<t : ua < t
    ua<t with <-cmp ua t
    ... | tri< lt _ _ = lt
    ... | tri≈ _ e _ = ⊥-elim (diff e)
    ... | tri> _ _ t<ua = ⊥-elim (<-irrefl refl (≤-trans (≤-reflexive strict) (u≤v (suc a) ua a<n)))
      where
      strict : suc (P (to v) (suc a) ua) ≡ P (to u) (suc a) ua
      strict = trans (cong suc (trans (cong (P (to v) a ua +_) (bit-no (ua ≤? t) (<⇒≱ t<ua))) (+-identityʳ _)))
        (trans (+-comm 1 _) (sym (cong₂ _+_ (prefix ua) (bit-yes (ua ≤? ua) ≤-refl))))

    private
      t<n = to< v a a<n
      b₀ = from u t
      b₀<n = from< u t t<n

      a<b₀ : a < b₀
      a<b₀ with <-cmp a b₀
      ... | tri< lt _ _ = lt
      ... | tri≈ _ e _ = ⊥-elim (<-irrefl (trans (cong (to u) e) (to-from u t t<n)) ua<t)
      ... | tri> _ _ b<a = ⊥-elim (<-irrefl (trans (sym (from-to v b₀ b₀<n)) (trans (cong (from v) (trans (sym (same b₀ b<a)) (to-from u t t<n))) (from-to v a a<n))) b<a)

      Q : ℕ → Set
      Q c = a < c × ua < to u c × to u c ≤ t

      search : Σ ℕ λ b → b < n × Q b × (∀ d → d < b → ¬ Q d)
      search with least (λ c → (a <? c) ×-dec ((ua <? to u c) ×-dec (to u c ≤? t))) n
      ... | inj₂ found = found
      ... | inj₁ none = ⊥-elim (none b₀ b₀<n (a<b₀ , subst (ua <_) (sym (to-from u t t<n)) ua<t , ≤-reflexive (to-from u t t<n)))

    b : ℕ
    b = proj₁ search

    private
      b<n = proj₁ (proj₂ search)
      a<b = proj₁ (proj₁ (proj₂ (proj₂ search)))
      up = proj₁ (proj₂ (proj₁ (proj₂ (proj₂ search))))
      ub≤t = proj₂ (proj₂ (proj₁ (proj₂ (proj₂ search))))
      minimal = proj₂ (proj₂ (proj₂ search))

    w : Perm n
    w = exchange u a b a<n b<n

    s : Step u w
    s = step a b a<b b<n up (λ c _ → refl)

    -- On the changed rows and columns P u is strictly below P v.
    gap : ∀ i j → a < i → i ≤ b → i ≤ n → ua < j → j ≤ to u b → P (to u) i j < P (to v) i j
    gap i j a<i i≤b i≤n ua<j j≤ub = subst₂ (λ x y → x < y) (sym (P-split (to u) i j t j≤st)) (sym (P-split (to v) i j t j≤st))
      (+-mono-≤-< (u≤v i (suc t) i≤n) lt)
      where
      j≤t = ≤-trans j≤ub ub≤t
      j≤st = ≤-trans j≤t (n≤1+n t)
      -- no row of [a, i) has a value of u in the band
      outside : ∀ c → a ≤ c → c < i → ¬ (j ≤ to u c × to u c ≤ t)
      outside c a≤c c<i (p , q) with c ≟ a
      ... | yes refl = <⇒≱ ua<j p
      ... | no ne = minimal c (<-≤-trans c<i i≤b) (≤∧≢⇒< a≤c (λ e → ne (sym e)) , <-≤-trans ua<j p , q)
      flat : ∀ k → a ≤′ k → k ≤ i → Σband (to u) j t k ≡ Σband (to u) j t a
      flat k ≤′-refl _ = refl
      flat (suc k) (≤′-step le) sk≤i = trans (cong₂ _+_ (flat k le (≤-trans (n≤1+n k) sk≤i)) (band-out j t (to u k) (outside k (≤′⇒≤ le) sk≤i))) (+-identityʳ _)
      agree : Σband (to u) j t a ≡ Σband (to v) j t a
      agree = sumTo-cong-< a (λ c c<a → cong (band j t) (same c c<a))
      lt : Σband (to u) j t i < Σband (to v) j t i
      lt = ≤-trans (≤-reflexive (trans (cong suc (trans (flat i (≤⇒≤′ (<⇒≤ a<i)) ≤-refl) agree))
                (trans (+-comm 1 _) (cong (Σband (to v) j t a +_) (sym (band-in j t t j≤t ≤-refl))))))
             (sumTo-mono (λ c → band j t (to v c)) (≤⇒≤′ a<i))

    w≤v : w ≤R v
    w≤v i j i≤n with a <? i | b <? i | ua <? j | j ≤? to u b
    ... | no a≮i | _ | _ | _ = ≤-trans (≤-reflexive (sumTo-cong-< i (λ c c<i → cong (λ x → ge j (to u x))
          (swap-other a b c (λ e → a≮i (subst (_< i) e c<i)) (λ e → a≮i (<-trans a<b (subst (_< i) e c<i))))))) (u≤v i j i≤n)
    ... | yes a<i | yes b<i | _ | _ = ≤-trans (≤-reflexive outer) (u≤v i j i≤n)
      where
      -- beyond b the exchange does not change the count
      outer : P (to w) i j ≡ P (to u) i j
      outer = ≤-antisym (≤-reflexive (sym (beyond i (≤⇒≤′ b<i) i≤n))) (step-raises s i j i≤n)
        where
        beyond : ∀ k → suc b ≤′ k → k ≤ n → P (to u) k j ≡ P (to w) k j
        beyond k ≤′-refl _ = sym (at-b)
          where
          at-b : P (to w) (suc b) j ≡ P (to u) (suc b) j
          at-b = trans (cong (P (to w) b j +_) (cong (λ x → ge j (to u x)) (swap-b a b)))
            (trans (one-point b a (λ c → ge j (to w c)) (λ c → ge j (to u c)) a<b (λ c c<b ne → cong (λ x → ge j (to u x)) (swap-other a b c ne (λ e → <-irrefl e c<b))))
              (cong (P (to u) b j +_) (cong (λ x → ge j (to u x)) (swap-a a b))))
        beyond (suc k) (≤′-step le) sk≤n = cong₂ _+_ (beyond k le (≤-trans (n≤1+n k) sk≤n))
          (cong (λ x → ge j (to u x)) (sym (swap-other a b k (λ e → <-irrefl (sym e) (<-trans a<b (≤′⇒≤ le))) (λ e → <-irrefl (sym e) (≤′⇒≤ le)))))
    ... | yes a<i | no b≮i | yes ua<j | yes j≤ub = ≤-trans (≤-reflexive count) (gap i j a<i i≤b i≤n ua<j j≤ub)
      where
      i≤b = ≮⇒≥ b≮i
      count : P (to w) i j ≡ suc (P (to u) i j)
      count = +-cancelʳ-≡ 0 _ _ (trans (cong (P (to w) i j +_) (sym (bit-no (j ≤? ua) (<⇒≱ ua<j))))
        (trans (middle-count s i j a<i i≤b) (trans (cong (P (to u) i j +_) (bit-yes (j ≤? to u b) j≤ub)) (trans (+-comm _ 1) (sym (+-identityʳ _))))))
    ... | yes a<i | no b≮i | no ua≮j | _ = ≤-trans (≤-reflexive (+-cancelʳ-≡ 1 _ _ (trans (cong (P (to w) i j +_) (sym (bit-yes (j ≤? ua) (≮⇒≥ ua≮j))))
          (trans (middle-count s i j a<i (≮⇒≥ b≮i)) (cong (P (to u) i j +_) (bit-yes (j ≤? to u b) (≤-trans (≮⇒≥ ua≮j) (<⇒≤ up)))))))) (u≤v i j i≤n)
    ... | yes a<i | no b≮i | yes ua<j | no j≰ub = ≤-trans (≤-reflexive (+-cancelʳ-≡ 0 _ _ (trans (cong (P (to w) i j +_) (sym (bit-no (j ≤? ua) (<⇒≱ ua<j))))
          (trans (middle-count s i j a<i (≮⇒≥ b≮i)) (cong (P (to u) i j +_) (bit-no (j ≤? to u b) j≰ub)))))) (u≤v i j i≤n)

------------------------------------------------------------------------
-- Termination: the total gap between the rank tables drops at each step.

Σ< : ℕ → (ℕ → ℕ) → ℕ
Σ< = sumTo

Σ<-mono : ∀ k {f g} → (∀ i → i < k → f i ≤ g i) → Σ< k f ≤ Σ< k g
Σ<-mono zero h = z≤n
Σ<-mono (suc k) h = +-mono-≤ (Σ<-mono k (λ i i<k → h i (m<n⇒m<1+n i<k))) (h k (n<1+n k))

Σ<-strict : ∀ k {f g} → (∀ i → i < k → f i ≤ g i) → ∀ m → m < k → f m < g m → Σ< k f < Σ< k g
Σ<-strict (suc k) h m m<sk lt with m ≟ k
... | yes refl = +-mono-≤-< (Σ<-mono k (λ i i<k → h i (m<n⇒m<1+n i<k))) lt
... | no ne = +-mono-<-≤ (Σ<-strict k (λ i i<k → h i (m<n⇒m<1+n i<k)) m (≤∧≢⇒< (≤-pred m<sk) ne) lt) (h k (n<1+n k))

distance : ∀ {n} → Perm n → Perm n → ℕ
distance {n} u v = Σ< (suc n) (λ i → Σ< n (λ j → P (to v) i j ∸ P (to u) i j))

distance-drops : ∀ {n} {u w v : Perm n} (s : Step u w) → w ≤R v → distance w v < distance u v
distance-drops {n} {u} {w} {v} s w≤v = Σ<-strict (suc n) row (suc a) (s≤s a<n) strict
  where
  open Step s
  a<n = <-trans a<b b<n
  cell : ∀ i j → i < suc n → P (to v) i j ∸ P (to w) i j ≤ P (to v) i j ∸ P (to u) i j
  cell i j i<sn = ∸-monoʳ-≤ (P (to v) i j) (step-raises s i j (≤-pred i<sn))
  row : ∀ i → i < suc n → Σ< n (λ j → P (to v) i j ∸ P (to w) i j) ≤ Σ< n (λ j → P (to v) i j ∸ P (to u) i j)
  row i i<sn = Σ<-mono n (λ j _ → cell i j i<sn)
  strict : Σ< n (λ j → P (to v) (suc a) j ∸ P (to w) (suc a) j) < Σ< n (λ j → P (to v) (suc a) j ∸ P (to u) (suc a) j)
  strict = Σ<-strict n (λ j _ → cell (suc a) j (s≤s a<n)) (to u b) (to< u b b<n)
    (∸-monoʳ-< (step-strict s) (w≤v (suc a) (to u b) a<n))

completeness : ∀ {n} (u v : Perm n) → u ≤R v → u ≤B v
completeness {n} u v h = go u h (<-wellFounded (distance u v))
  where
  go : ∀ u → u ≤R v → Acc _<_ (distance u v) → u ≤B v
  go u h (acc rec) with least (λ c → ¬? (to u c ≟ to v c)) n
  ... | inj₁ none = done (λ c c<n → decide c c<n)
    where
    decide : ∀ c → c < n → to u c ≡ to v c
    decide c c<n with to u c ≟ to v c
    ... | yes e = e
    ... | no ne = ⊥-elim (none c c<n ne)
  ... | inj₂ (a , a<n , diff , min) = next F.s (go F.w F.w≤v (rec (distance-drops {u = u} {w = F.w} {v = v} F.s F.w≤v)))
    where
    same : ∀ c → c < a → to u c ≡ to v c
    same c c<a with to u c ≟ to v c
    ... | yes e = e
    ... | no ne = ⊥-elim (min c c<a ne)
    module F = First u v h a a<n diff same

criterion : ∀ {n} (u v : Perm n) → (u ≤B v → u ≤R v) × (u ≤R v → u ≤B v)
criterion u v = soundness , completeness u v
