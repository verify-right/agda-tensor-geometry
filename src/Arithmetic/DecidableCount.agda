{-# OPTIONS --safe --without-K #-}

-- Counting the elements of Fin n that satisfy a decidable predicate, and guarded sums.
--
--   # P? = #{ w : P w }           (a sum of 0/1 indicators in ℕ)
--   Σ_w when (P? w) (f w)         (a sum over the elements satisfying P, in ℤ)
--
-- Counting laws: monotonicity (`#-mono`, `#-strict`), disjoint unions (`#-⊎`), and the two
-- pigeonhole bounds for a labelling r : Fin n → ℕ of the elements satisfying K:
--   * `#-upper`: if r is injective on K then #{ K w, r w < i } ≤ i;
--   * `#-lower`: if every label below i is attained on K then i ≤ #{ K w, r w < i }.
-- `#-labels` counts by labels, `#-permute` transports a count along a transposition, and
-- `sumTo-two` compares two finite sums that are only comparable at two indices taken together.
-- Guarded sums: `sum-only-one`, `sum-only-two` (all other terms vanish), `sum-guard-constant`,
-- and `sum-guard-fibres` (a sum over { κ w < J } whose fibre sums over κ w = j all equal q is J·q).

module Arithmetic.DecidableCount where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Permutation as Perm
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)

private
  module N = Sum ℕP.+-0-commutativeMonoid
  module Z = Sum ZP.+-0-commutativeMonoid

------------------------------------------------------------------------
-- Indicators

flag : ∀ {P : Set} → Dec P → ℕ
flag d = if does d then 1 else 0

flag-yes : ∀ {P : Set} (d : Dec P) → P → flag d ≡ 1
flag-yes (yes _) _ = refl
flag-yes (no ¬p) p = ⊥-elim (¬p p)

flag-no : ∀ {P : Set} (d : Dec P) → ¬ P → flag d ≡ 0
flag-no (yes p) ¬p = ⊥-elim (¬p p)
flag-no (no _)  _  = refl

flag-mono : ∀ {P Q : Set} (d : Dec P) (d′ : Dec Q) → (P → Q) → flag d ≤ flag d′
flag-mono (yes p) d′ f = ℕP.≤-reflexive (sym (flag-yes d′ (f p)))
flag-mono (no _)  d′ f = z≤n

flag-× : ∀ {P Q : Set} (d : Dec P) (d′ : Dec Q) → flag (d ×? d′) ≡ flag d ℕ.* flag d′
flag-× (yes _) (yes _) = refl
flag-× (yes _) (no _)  = refl
flag-× (no _)  _       = refl

------------------------------------------------------------------------
-- Counting

private
  sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ w → f w ≤ g w) → N.sum f ≤ N.sum g
  sum-mono {ℕ.zero}  h = z≤n
  sum-mono {ℕ.suc _} h = ℕP.+-mono-≤ (h zero) (sum-mono (h ∘ suc))

  sum-strict : ∀ {n} {f g : Fin n → ℕ} w → (∀ v → f v ≤ g v) → f w < g w → N.sum f < N.sum g
  sum-strict zero    h lt = ℕP.+-mono-<-≤ lt (sum-mono (h ∘ suc))
  sum-strict (suc w) h lt = ℕP.+-mono-≤-< (h zero) (sum-strict w (h ∘ suc) lt)

module _ {n : ℕ} where

  # : {P : Fin n → Set} → (∀ w → Dec (P w)) → ℕ
  # P? = N.sum (λ w → flag (P? w))

  #-mono : ∀ {P Q : Fin n → Set} (P? : ∀ w → Dec (P w)) (Q? : ∀ w → Dec (Q w)) →
    (∀ w → P w → Q w) → # P? ≤ # Q?
  #-mono P? Q? f = sum-mono (λ w → flag-mono (P? w) (Q? w) (f w))

  #-cong : ∀ {P Q : Fin n → Set} (P? : ∀ w → Dec (P w)) (Q? : ∀ w → Dec (Q w)) →
    (∀ w → P w → Q w) → (∀ w → Q w → P w) → # P? ≡ # Q?
  #-cong P? Q? f g = ℕP.≤-antisym (#-mono P? Q? f) (#-mono Q? P? g)

  #-strict : ∀ {P Q : Fin n → Set} (P? : ∀ w → Dec (P w)) (Q? : ∀ w → Dec (Q w)) →
    (∀ w → P w → Q w) → ∀ w → ¬ P w → Q w → # P? < # Q?
  #-strict P? Q? f w ¬p q = sum-strict w (λ v → flag-mono (P? v) (Q? v) (f v))
    (subst₂ _<_ (sym (flag-no (P? w) ¬p)) (sym (flag-yes (Q? w) q)) (s≤s z≤n))

  -- a disjoint union
  #-⊎ : ∀ {P Q R : Fin n → Set} (P? : ∀ w → Dec (P w)) (Q? : ∀ w → Dec (Q w)) (R? : ∀ w → Dec (R w)) →
    (∀ w → P w → Q w ⊎ R w) → (∀ w → Q w → P w) → (∀ w → R w → P w) → (∀ w → Q w → ¬ R w) →
    # P? ≡ # Q? + # R?
  #-⊎ {P} {Q} {R} P? Q? R? split l r disj =
    trans (N.sum-cong-≗ (λ w → point w (P? w) (Q? w) (R? w)))
      (N.∑-distrib-+ (λ w → flag (Q? w)) (λ w → flag (R? w)))
    where
    point : ∀ w (p : Dec (P w)) (q : Dec (Q w)) (r : Dec (R w)) → flag p ≡ flag q + flag r
    point w (yes p) (yes q) (yes r′) = ⊥-elim (disj w q r′)
    point w (yes p) (yes q) (no _)   = refl
    point w (yes p) (no _)  (yes _)  = refl
    point w (yes p) (no ¬q) (no ¬r)  = ⊥-elim (neither (split w p))
      where neither : ¬ (Q w ⊎ R w)
            neither (inj₁ q) = ¬q q
            neither (inj₂ s) = ¬r s
    point w (no ¬p) (yes q) _        = ⊥-elim (¬p (l w q))
    point w (no ¬p) (no _)  (yes s)  = ⊥-elim (¬p (r w s))
    point w (no _)  (no _)  (no _)   = refl

  #-none : ∀ {P : Fin n → Set} (P? : ∀ w → Dec (P w)) → (∀ w → ¬ P w) → # P? ≡ 0
  #-none P? none = trans (N.sum-cong-≗ (λ w → flag-no (P? w) (none w))) (N.sum-replicate-zero n)

  #-some : ∀ {P : Fin n → Set} (P? : ∀ w → Dec (P w)) w → P w → 1 ≤ # P?
  #-some P? w p = subst (_< # P?) (#-none never (λ _ ())) (#-strict never P? (λ _ ()) w (λ ()) p)
    where
    never : (w : Fin n) → Dec ⊥
    never _ = no (λ ())

#-single : ∀ {n} {P : Fin n → Set} (P? : ∀ w → Dec (P w)) → (∀ v w → P v → P w → v ≡ w) → # P? ≤ 1
#-single {ℕ.zero}  P? _ = z≤n
#-single {ℕ.suc n} {P} P? u = go (P? zero)
  where
  go : (d : Dec (P zero)) → flag d + # (P? ∘ suc) ≤ 1
  go (yes p) = ℕP.≤-reflexive (cong ℕ.suc (#-none (P? ∘ suc) (λ w q → zero≢suc (u zero (suc w) p q))))
    where zero≢suc : ∀ {w : Fin n} → zero ≢ suc w
          zero≢suc ()
  go (no _)  = #-single (P? ∘ suc) (λ v w p q → suc-injective (u (suc v) (suc w) p q))

#-permute : ∀ {n} {P : Fin n → Set} (P? : ∀ w → Dec (P w)) x y →
  # P? ≡ # (λ w → P? (PC.transpose x y w))
#-permute {n} P? x y = N.sum-permute {n} {n} (λ w → flag (P? w)) (Perm.transpose x y)

------------------------------------------------------------------------
-- Finite sums over ℕ

-- f 0 + … + f (N − 1)
sumTo : ℕ → (ℕ → ℕ) → ℕ
sumTo ℕ.zero    f = 0
sumTo (ℕ.suc N) f = sumTo N f + f N

sumTo-cong : ∀ N {f g : ℕ → ℕ} → (∀ j → j < N → f j ≡ g j) → sumTo N f ≡ sumTo N g
sumTo-cong ℕ.zero    h = refl
sumTo-cong (ℕ.suc N) h = cong₂ _+_ (sumTo-cong N (λ j lt → h j (ℕP.m≤n⇒m≤1+n lt))) (h N ℕP.≤-refl)

sumTo-mono : ∀ N {f g : ℕ → ℕ} → (∀ j → f j ≤ g j) → sumTo N f ≤ sumTo N g
sumTo-mono ℕ.zero    h = z≤n
sumTo-mono (ℕ.suc N) h = ℕP.+-mono-≤ (sumTo-mono N h) (h N)

private
  dropAt : ∀ {i j : ℕ} → Dec (j ≡ i) → ℕ → ℕ
  dropAt (yes _) a = 0
  dropAt (no _)  a = a

  drop : ℕ → (ℕ → ℕ) → ℕ → ℕ
  drop i f j = dropAt (j ℕP.≟ i) (f j)

  drop-other : ∀ i f {j} → j ≢ i → drop i f j ≡ f j
  drop-other i f {j} ne = go (j ℕP.≟ i)
    where
    go : (d : Dec (j ≡ i)) → dropAt d (f j) ≡ f j
    go (yes p) = ⊥-elim (ne p)
    go (no _)  = refl

  drop-self : ∀ i f → drop i f i ≡ 0
  drop-self i f = go (i ℕP.≟ i)
    where
    go : (d : Dec (i ≡ i)) → dropAt d (f i) ≡ 0
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne refl)

  extract : ∀ N i f → i < N → sumTo N f ≡ sumTo N (drop i f) + f i
  extract (ℕ.suc N) i f lt = go (ℕP.m<1+n⇒m<n∨m≡n lt)
    where
    go : i < N ⊎ i ≡ N → sumTo N f + f N ≡ sumTo N (drop i f) + drop i f N + f i
    go (inj₁ l) = trans (cong₂ _+_ (extract N i f l) (sym (drop-other i f (λ e → ℕP.<⇒≢ l (sym e)))))
      (trans (ℕP.+-assoc (sumTo N (drop i f)) (f i) (drop i f N))
        (trans (cong (λ z → sumTo N (drop i f) + z) (ℕP.+-comm (f i) (drop i f N)))
          (sym (ℕP.+-assoc (sumTo N (drop i f)) (drop i f N) (f i)))))
    go (inj₂ refl) = cong (_+ f N) (trans
      (sumTo-cong N (λ j l → sym (drop-other N f (ℕP.<⇒≢ l))))
      (trans (sym (ℕP.+-identityʳ _)) (cong (λ z → sumTo N (drop N f) + z) (sym (drop-self N f)))))

module _ {f g : ℕ → ℕ} (i j : ℕ) (i≢j : i ≢ j) (off : ∀ k → k ≢ i → k ≢ j → f k ≤ g k) where
  private
    split : ∀ N h → i < N → j < N → sumTo N h ≡ sumTo N (drop j (drop i h)) + (h i + h j)
    split N h li lj = trans (extract N i h li)
      (trans (cong (_+ h i) (trans (extract N j (drop i h) lj)
          (cong (λ z → sumTo N (drop j (drop i h)) + z) (drop-other i h (i≢j ∘ sym)))))
        (trans (ℕP.+-assoc _ (h j) (h i)) (cong (λ z → sumTo N (drop j (drop i h)) + z) (ℕP.+-comm (h j) (h i)))))

    rest : ∀ k → drop j (drop i f) k ≤ drop j (drop i g) k
    rest k = go (k ℕP.≟ j) (k ℕP.≟ i)
      where
      go : (d : Dec (k ≡ j)) (d′ : Dec (k ≡ i)) → dropAt d (dropAt d′ (f k)) ≤ dropAt d (dropAt d′ (g k))
      go (yes _) _       = z≤n
      go (no _)  (yes _) = z≤n
      go (no q)  (no p)  = off k p q

  sumTo-two : ∀ N → i < N → j < N → f i + f j ≤ g i + g j → sumTo N f ≤ sumTo N g
  sumTo-two N li lj h = subst₂ _≤_ (sym (split N f li lj)) (sym (split N g li lj))
    (ℕP.+-mono-≤ (sumTo-mono N rest) h)

  sumTo-two-strict : ∀ N → i < N → j < N → f i + f j < g i + g j → sumTo N f < sumTo N g
  sumTo-two-strict N li lj h = subst₂ _<_ (sym (split N f li lj)) (sym (split N g li lj))
    (ℕP.+-mono-≤-< (sumTo-mono N rest) h)

------------------------------------------------------------------------
-- Labelled elements

module _ {n : ℕ} {K : Fin n → Set} (K? : ∀ w → Dec (K w)) (r : Fin n → ℕ) where

  below? : ∀ i w → Dec (K w × r w < i)
  below? i w = K? w ×? (r w ℕP.<? i)

  label? : ∀ i w → Dec (K w × r w ≡ i)
  label? i w = K? w ×? (r w ℕP.≟ i)

  #-below-zero : # (below? 0) ≡ 0
  #-below-zero = #-none (below? 0) (λ w q → ℕP.n≮0 (proj₂ q))

  #-below-suc : ∀ i → # (below? (ℕ.suc i)) ≡ # (below? i) + # (label? i)
  #-below-suc i = #-⊎ (below? (ℕ.suc i)) (below? i) (label? i)
    (λ w q → split (proj₁ q) (ℕP.m<1+n⇒m<n∨m≡n (proj₂ q)))
    (λ w q → proj₁ q , ℕP.m≤n⇒m≤1+n (proj₂ q))
    (λ w q → proj₁ q , ℕP.≤-reflexive (cong ℕ.suc (proj₂ q)))
    (λ w q q′ → ℕP.<-irrefl (proj₂ q′) (proj₂ q))
    where
    split : ∀ {w} → K w → r w < i ⊎ r w ≡ i → (K w × r w < i) ⊎ (K w × r w ≡ i)
    split k (inj₁ l) = inj₁ (k , l)
    split k (inj₂ e) = inj₂ (k , e)

  #-labels : ∀ i → # (below? i) ≡ sumTo i (λ j → # (label? j))
  #-labels ℕ.zero    = #-below-zero
  #-labels (ℕ.suc i) = trans (#-below-suc i) (cong (_+ # (label? i)) (#-labels i))

  #-labels-all : ∀ i → (∀ w → r w < i) → # K? ≡ sumTo i (λ j → # (label? j))
  #-labels-all i h = trans (#-cong K? (below? i) (λ w k → k , h w) (λ w → proj₁)) (#-labels i)

  #-upper : (∀ v w → K v → K w → r v ≡ r w → v ≡ w) → ∀ i → # (below? i) ≤ i
  #-upper inj ℕ.zero    = ℕP.≤-reflexive #-below-zero
  #-upper inj (ℕ.suc i) = ℕP.≤-trans (ℕP.≤-reflexive (#-below-suc i))
    (ℕP.≤-trans (ℕP.+-mono-≤ (#-upper inj i)
        (#-single (label? i) (λ v w p q → inj v w (proj₁ p) (proj₁ q) (trans (proj₂ p) (sym (proj₂ q))))))
      (ℕP.≤-reflexive (ℕP.+-comm i 1)))

  #-lower : ∀ i → (∀ j → j < i → ∃ λ w → K w × r w ≡ j) → i ≤ # (below? i)
  #-lower ℕ.zero    _ = z≤n
  #-lower (ℕ.suc i) h = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-comm 1 i))
    (ℕP.≤-trans (ℕP.+-mono-≤ (#-lower i (λ j lt → h j (ℕP.m≤n⇒m≤1+n lt)))
        (#-some (label? i) (proj₁ (h i ℕP.≤-refl)) (proj₂ (h i ℕP.≤-refl))))
      (ℕP.≤-reflexive (sym (#-below-suc i))))

------------------------------------------------------------------------
-- Guarded sums in ℤ

when : ∀ {P : Set} → Dec P → ℤ → ℤ
when d a = if does d then a else + 0

when-yes : ∀ {P : Set} (d : Dec P) → P → ∀ a → when d a ≡ a
when-yes (yes _) _ a = refl
when-yes (no ¬p) p a = ⊥-elim (¬p p)

when-no : ∀ {P : Set} (d : Dec P) → ¬ P → ∀ a → when d a ≡ + 0
when-no (yes p) ¬p a = ⊥-elim (¬p p)
when-no (no _)  _  a = refl

sum-zero : ∀ {n} (f : Fin n → ℤ) → (∀ w → f w ≡ + 0) → Z.sum f ≡ + 0
sum-zero {n} f h = trans (Z.sum-cong-≗ h) (Z.sum-replicate-zero n)

sum-only-one : ∀ {n} (f : Fin n → ℤ) i → (∀ w → w ≢ i → f w ≡ + 0) → Z.sum f ≡ f i
sum-only-one f zero    h =
  trans (cong (λ z → f zero ℤ.+ z) (sum-zero (f ∘ suc) (λ w → h (suc w) (λ ())))) (ZP.+-identityʳ (f zero))
sum-only-one f (suc i) h =
  trans (cong (ℤ._+ Z.sum (f ∘ suc)) (h zero (λ ())))
    (trans (ZP.+-identityˡ _) (sum-only-one (f ∘ suc) i (λ w ne → h (suc w) (ne ∘ suc-injective))))

sum-only-two : ∀ {n} (f : Fin n → ℤ) i j → i ≢ j → (∀ w → w ≢ i → w ≢ j → f w ≡ + 0) →
  Z.sum f ≡ f i ℤ.+ f j
sum-only-two f i j i≢j h =
  trans (Z.sum-cong-≗ (λ w → point w (w ≟ i) (w ≟ j)))
    (trans (Z.∑-distrib-+ (at i) (at j)) (cong₂ ℤ._+_ (pick i) (pick j)))
  where
  at : ∀ k w → ℤ
  at k w = when (w ≟ k) (f w)
  pick : ∀ k → Z.sum (at k) ≡ f k
  pick k = trans (sum-only-one (at k) k (λ w ne → when-no (w ≟ k) ne (f w))) (when-yes (k ≟ k) refl (f k))
  point : ∀ w (d : Dec (w ≡ i)) (d′ : Dec (w ≡ j)) → f w ≡ when d (f w) ℤ.+ when d′ (f w)
  point w (yes p) (yes q) = ⊥-elim (i≢j (trans (sym p) q))
  point w (yes _) (no _)  = sym (ZP.+-identityʳ (f w))
  point w (no _)  (yes _) = sym (ZP.+-identityˡ (f w))
  point w (no p)  (no q)  = h w p q

sum-guard-constant : ∀ {n} {P : Fin n → Set} (P? : ∀ w → Dec (P w)) a →
  Z.sum (λ w → when (P? w) a) ≡ + # P? ℤ.* a
sum-guard-constant {ℕ.zero}  P? a = refl
sum-guard-constant {ℕ.suc n} {P} P? a =
  trans (cong₂ ℤ._+_ (head (P? zero)) (sum-guard-constant (P? ∘ suc) a))
    (sym (ZP.*-distribʳ-+ a (+ flag (P? zero)) (+ # (P? ∘ suc))))
  where
  head : (d : Dec (P zero)) → when d a ≡ + flag d ℤ.* a
  head (yes _) = sym (ZP.*-identityˡ a)
  head (no _)  = refl

module _ {n : ℕ} (κ : Fin n → ℕ) (f : Fin n → ℤ) (q : ℤ) where

  sum-guard-fibres : ∀ J → (∀ j → j < J → Z.sum (λ w → when (κ w ℕP.≟ j) (f w)) ≡ q) →
    Z.sum (λ w → when (κ w ℕP.<? J) (f w)) ≡ + J ℤ.* q
  sum-guard-fibres ℕ.zero    _ = sum-zero _ (λ w → when-no (κ w ℕP.<? 0) ℕP.n≮0 (f w))
  sum-guard-fibres (ℕ.suc J) h =
    trans (Z.sum-cong-≗ (λ w → point w (κ w ℕP.<? ℕ.suc J) (κ w ℕP.<? J) (κ w ℕP.≟ J)))
      (trans (Z.∑-distrib-+ (λ w → when (κ w ℕP.<? J) (f w)) (λ w → when (κ w ℕP.≟ J) (f w)))
        (trans (cong₂ ℤ._+_ (sum-guard-fibres J (λ j lt → h j (ℕP.m≤n⇒m≤1+n lt))) (h J ℕP.≤-refl))
          (trans (ZP.+-comm (+ J ℤ.* q) q) (sym (ZP.suc-* (+ J) q)))))
    where
    point : ∀ w (a : Dec (κ w < ℕ.suc J)) (b : Dec (κ w < J)) (c : Dec (κ w ≡ J)) →
      when a (f w) ≡ when b (f w) ℤ.+ when c (f w)
    point w (yes _) (yes l) (yes e) = ⊥-elim (ℕP.<-irrefl e l)
    point w (yes _) (yes _) (no _)  = sym (ZP.+-identityʳ (f w))
    point w (yes _) (no _)  (yes _) = sym (ZP.+-identityˡ (f w))
    point w (yes l) (no ¬l) (no ¬e) = ⊥-elim (neither (ℕP.m<1+n⇒m<n∨m≡n l))
      where neither : ¬ (κ w < J ⊎ κ w ≡ J)
            neither (inj₁ x) = ¬l x
            neither (inj₂ x) = ¬e x
    point w (no ¬l) (yes l) _       = ⊥-elim (¬l (ℕP.m≤n⇒m≤1+n l))
    point w (no ¬l) (no _)  (yes e) = ⊥-elim (¬l (ℕP.≤-reflexive (cong ℕ.suc e)))
    point w (no _)  (no _)  (no _)  = refl
