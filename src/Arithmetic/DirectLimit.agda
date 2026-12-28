{-# OPTIONS --safe --without-K #-}
-- The direct limit of a chain of ordered domains, with propositional equality.
--
-- A chain D₀ → D₁ → D₂ → … of ordered domains (Arithmetic.OrderedDomain) with
-- injective monotone homomorphisms `up n : Dₙ → Dₙ₊₁` has a colimit
-- Lim = ⋃ₙ Dₙ. The interfaces of this library (OrderedDomain, Embedding,
-- A10Limit) use propositional equality, so Lim is built with canonical
-- representatives instead of a quotient.
--
-- Canonical form. A pair (n , y) with y ∈ Dₙ is *tight* if n = 0 or y is not in
-- the image of `up (n−1)`. Every y ∈ Dₖ has a unique tight representative
-- `norm k y`: step down while the current element lies in the image of `up`
-- (decided by `split`; the preimage is unique by injectivity). Tightness is
-- decided by a Boolean, so two proofs of it are equal without function
-- extensionality.
--
-- Operations. `Rep k r u` says that the element r of Lim is represented by
-- u ∈ Dₖ. Every r has a representative at every stage k ≥ its level, and
-- two elements with the same representative at some stage are equal
-- (`rep-≡`, from `norm-lift`). A binary operation g, natural for the lifts
-- Dₖ → Dₖ′, is defined at the common stage of its arguments and satisfies
-- `Rep k (op r s) (g u v)` whenever r, s are represented by u, v at k.
-- Every law (ring, order, no zero divisors) then holds by choosing a common
-- stage and applying the law in Dₖ.
--
-- Assumptions on the chain: `up n` injective, monotone, ring homomorphism,
-- compatible with the embeddings of ℚ, and the image of `up n` is decidable.
-- Result: `Limit.Lim` is an OrderedDomain with an Embedding of ℚ, and each
-- stage maps into it by an injective monotone homomorphism.
module Arithmetic.DirectLimit where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)
open import Arithmetic.RadicalLift using (OHom)
open import Arithmetic.RadicalLiftInjective using (Injective; reflects)
open import Data.Bool.Base using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; _≤‴_; ≤‴-refl; ≤‴-step; _⊔_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Structures using (IsDecTotalOrder; IsTotalOrder; IsPartialOrder; IsPreorder)
import Relation.Binary.PropositionalEquality as PE
open import Data.Unit.Base using (⊤; tt)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Base as ℚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (⌊_⌋)

------------------------------------------------------------------------
-- Small lemmas

-- Composition of the proofs of m ≤‴ n (m ≤ n, with the steps taken from below).
trans‴ : ∀ {a b c} → a ≤‴ b → b ≤‴ c → a ≤‴ c
trans‴ ≤‴-refl q = q
trans‴ (≤‴-step p) q = ≤‴-step (trans‴ p q)

T-irr : ∀ b (p q : T b) → p ≡ q
T-irr true _ _ = refl
T-irr false () _

-- Homomorphisms of ordered domains compose.
idH : ∀ K → OHom K K
idH K = record { f = λ x → x ; f-0 = refl ; f-1 = refl ; f-+ = λ _ _ → refl ; f-* = λ _ _ → refl ; f-≤ = λ h → h }

_∘H_ : ∀ {K L M} → OHom L M → OHom K L → OHom K M
G ∘H F = record
  { f = λ x → G.f (F.f x) ; f-0 = trans (cong G.f F.f-0) G.f-0 ; f-1 = trans (cong G.f F.f-1) G.f-1
  ; f-+ = λ x y → trans (cong G.f (F.f-+ x y)) (G.f-+ _ _)
  ; f-* = λ x y → trans (cong G.f (F.f-* x y)) (G.f-* _ _)
  ; f-≤ = λ h → G.f-≤ (F.f-≤ h) }
  where module F = OHom F
        module G = OHom G

hom-neg : ∀ {K M} (H : OHom K M) a → OHom.f H (OrderedDomain.-_ K a) ≡ OrderedDomain.-_ M (OHom.f H a)
hom-neg {K} {M} H a = trans (solve 2 (λ u v → v := ((:- u) :+ (u :+ v))) refl (f a) (f (K.-_ a)))
  (trans (cong (λ s → - f a + s) (trans (sym (f-+ a (K.-_ a))) (trans (cong f (LK.+-inverseʳ a)) f-0)))
         (+-identityʳ (- f a)))
  where
  module K = OrderedDomain K
  module LK = Lemmas K
  open OrderedDomain M
  open Lemmas M
  open OHom H
  open S using (solve; _:+_; :-_; _:=_)

------------------------------------------------------------------------
-- Chains

record Chain : Set₁ where
  field
    D     : ℕ → OrderedDomain
    E     : ∀ n → Embedding (D n)
    up    : ∀ n → OHom (D n) (D (suc n))
    up-ι  : ∀ n q → OHom.f (up n) (Embedding.ι (E n) q) ≡ Embedding.ι (E (suc n)) q
    up-inj : ∀ n → Injective (D n) (D (suc n)) (OHom.f (up n))
    split : ∀ n (y : OrderedDomain.Carrier (D (suc n))) →
      Dec (Σ (OrderedDomain.Carrier (D n)) λ x → OHom.f (up n) x ≡ y)

module Limit (C : Chain) where
  open Chain C

  Cr : ℕ → Set
  Cr n = OrderedDomain.Carrier (D n)

  -- the lift Dₙ → Dₖ along n ≤‴ k
  liftH : ∀ {n k} → n ≤‴ k → OHom (D n) (D k)
  liftH {n} ≤‴-refl = idH (D n)
  liftH {m} (≤‴-step p) = liftH p ∘H up m

  ↑ : ∀ {n k} → n ≤‴ k → Cr n → Cr k
  ↑ p = OHom.f (liftH p)

  ↑-inj : ∀ {n k} (p : n ≤‴ k) → Injective (D n) (D k) (↑ p)
  ↑-inj ≤‴-refl x y h = h
  ↑-inj {m} (≤‴-step p) x y h = up-inj m x y (↑-inj p _ _ h)

  ↑-ι : ∀ {n k} (p : n ≤‴ k) q → ↑ p (Embedding.ι (E n) q) ≡ Embedding.ι (E k) q
  ↑-ι ≤‴-refl q = refl
  ↑-ι {m} (≤‴-step p) q = trans (cong (↑ p) (up-ι m q)) (↑-ι p q)

  ↑-comp : ∀ {a b c} (p : a ≤‴ b) (q : b ≤‴ c) x → ↑ q (↑ p x) ≡ ↑ (trans‴ p q) x
  ↑-comp ≤‴-refl q x = refl
  ↑-comp (≤‴-step p) q x = ↑-comp p q _

  ↑-coh : ∀ {n k} (p q : n ≤‴ k) x → ↑ p x ≡ ↑ q x
  ↑-coh p q x = cong (λ r → ↑ r x) (ℕP.≤‴-irrelevant p q)

  ------------------------------------------------------------------
  -- Tight representatives

  Tight : ∀ n → Cr n → Set
  Tight zero y = ⊤
  Tight (suc n) y = T (not ⌊ split n y ⌋)

  Tight-irr : ∀ n y (s t : Tight n y) → s ≡ t
  Tight-irr zero y _ _ = refl
  Tight-irr (suc n) y s t = T-irr _ s t

  Lim : Set
  Lim = Σ ℕ λ n → Σ (Cr n) (Tight n)

  mk : ∀ n y → Tight n y → Lim
  mk n y t = n , y , t

  lvl : Lim → ℕ
  lvl = proj₁

  val : (r : Lim) → Cr (lvl r)
  val r = proj₁ (proj₂ r)

  Lim-≡ : ∀ n y (s t : Tight n y) → mk n y s ≡ mk n y t
  Lim-≡ n y s t = cong (mk n y) (Tight-irr n y s t)

  Img : ∀ n → Cr (suc n) → Set
  Img n y = Σ (Cr n) λ x → OHom.f (up n) x ≡ y

  -- the tight representative of y ∈ Dₖ
  mutual
    norm : ∀ k → Cr k → Lim
    norm zero y = mk zero y tt
    norm (suc n) y = norm′ n y (split n y) refl

    norm′ : ∀ n y (d : Dec (Img n y)) → split n y ≡ d → Lim
    norm′ n y (yes (x , _)) _ = norm n x
    norm′ n y (no _) eq = mk (suc n) y (subst (λ d → T (not ⌊ d ⌋)) (sym eq) tt)

  -- r is represented by u ∈ Dₖ
  record Rep (k : ℕ) (r : Lim) (u : Cr k) : Set where
    constructor _,ʳ_
    field
      lev : lvl r ≤‴ k
      eq  : ↑ lev (val r) ≡ u
  open Rep

  rep : ∀ {k} (r : Lim) (p : lvl r ≤‴ k) → Rep k r (↑ p (val r))
  rep r p = p ,ʳ refl

  rep-up : ∀ {k k′ r u} → Rep k r u → (s : k ≤‴ k′) → Rep k′ r (↑ s u)
  rep-up {r = r} (p ,ʳ h) s = trans‴ p s ,ʳ trans (sym (↑-comp p s (val r))) (cong (↑ s) h)

  rep-unique : ∀ {k r u v} → Rep k r u → Rep k r v → u ≡ v
  rep-unique {r = r} (p ,ʳ h) (q ,ʳ h′) = trans (sym h) (trans (↑-coh p q (val r)) h′)

  -- norm k y represents y
  mutual
    norm-rep : ∀ k y → Rep k (norm k y) y
    norm-rep zero y = ≤‴-refl ,ʳ refl
    norm-rep (suc n) y = norm′-rep n y (split n y) refl

    norm′-rep : ∀ n y (d : Dec (Img n y)) (eq : split n y ≡ d) → Rep (suc n) (norm′ n y d eq) y
    norm′-rep n y (yes (x , e)) eq with norm-rep n x
    ... | p ,ʳ h = trans‴ p (≤‴-step ≤‴-refl) ,ʳ trans (sym (↑-comp p (≤‴-step ≤‴-refl) _)) (trans (cong (OHom.f (up n)) h) e)
    norm′-rep n y (no _) eq = ≤‴-refl ,ʳ refl

  norm′-self : ∀ n y (d : Dec (Img n y)) (eq : split n y ≡ d) (t : Tight (suc n) y) →
    norm′ n y d eq ≡ mk (suc n) y t
  norm′-self n y (yes _) eq t = ⊥-elim (subst (λ d → T (not ⌊ d ⌋)) eq t)
  norm′-self n y (no _) eq t = Lim-≡ (suc n) y (subst (λ d → T (not ⌊ d ⌋)) (sym eq) tt) t

  -- a tight element is the norm of its value
  norm-self : ∀ n y (t : Tight n y) → norm n y ≡ mk n y t
  norm-self zero y t = refl
  norm-self (suc n) y t = norm′-self n y (split n y) refl t

  norm′-up : ∀ k u r → norm k u ≡ r → ∀ d (eq : split k (OHom.f (up k) u) ≡ d) →
    norm′ k (OHom.f (up k) u) d eq ≡ r
  norm′-up k u r h (yes (x , e)) eq = trans (cong (norm k) (up-inj k x u e)) h
  norm′-up k u r h (no n) eq = ⊥-elim (n (u , refl))

  -- lifting does not change the tight representative
  norm-lift : ∀ {j k} (p : j ≤‴ k) u → norm k (↑ p u) ≡ norm j u
  norm-lift ≤‴-refl u = refl
  norm-lift {j} (≤‴-step p) u = trans (norm-lift p (OHom.f (up j) u)) (norm′-up j u (norm j u) refl (split j (OHom.f (up j) u)) refl)

  norm-tight : ∀ k (r : Lim) (p : lvl r ≤‴ k) → norm k (↑ p (val r)) ≡ r
  norm-tight k r p = trans (norm-lift p (val r)) (norm-self (lvl r) (val r) (proj₂ (proj₂ r)))

  -- two elements with a common representative are equal
  rep-≡ : ∀ {k r s u} → Rep k r u → Rep k s u → r ≡ s
  rep-≡ {k} {r} {s} (p ,ʳ h) (q ,ʳ h′) =
    trans (sym (norm-tight k r p)) (trans (cong (norm k) (trans h (sym h′))) (norm-tight k s q))

  rep-≡′ : ∀ {k r s u v} → Rep k r u → Rep k s v → u ≡ v → r ≡ s
  rep-≡′ {k} {s = s} R S e = rep-≡ R (subst (Rep k s) (sym e) S)

  rep-norm : ∀ {k r u} → Rep k r u → r ≡ norm k u
  rep-norm R = rep-≡ R (norm-rep _ _)

  ------------------------------------------------------------------
  -- Common stages

  lo : ∀ n m → n ≤‴ n ⊔ m
  lo n m = ℕP.≤⇒≤‴ (ℕP.m≤m⊔n n m)

  hi : ∀ n m → m ≤‴ n ⊔ m
  hi n m = ℕP.≤⇒≤‴ (ℕP.m≤n⊔m n m)

  lub : ∀ {n m k} → n ≤‴ k → m ≤‴ k → n ⊔ m ≤‴ k
  lub p q = ℕP.≤⇒≤‴ (ℕP.⊔-lub (ℕP.≤‴⇒≤ p) (ℕP.≤‴⇒≤ q))

  record Common2 (r s : Lim) : Set where
    field
      k : ℕ
      u v : Cr k
      Ru : Rep k r u
      Rv : Rep k s v

  common2 : ∀ r s → Common2 r s
  common2 r s = record { k = lvl r ⊔ lvl s ; Ru = rep r (lo (lvl r) (lvl s)) ; Rv = rep s (hi (lvl r) (lvl s)) }

  record Common3 (r s t : Lim) : Set where
    field
      k : ℕ
      u v w : Cr k
      Ru : Rep k r u
      Rv : Rep k s v
      Rw : Rep k t w

  common3 : ∀ r s t → Common3 r s t
  common3 r s t = record
    { k = (lvl r ⊔ lvl s) ⊔ lvl t
    ; Ru = rep r (trans‴ (lo (lvl r) (lvl s)) (lo (lvl r ⊔ lvl s) (lvl t)))
    ; Rv = rep s (trans‴ (hi (lvl r) (lvl s)) (lo (lvl r ⊔ lvl s) (lvl t)))
    ; Rw = rep t (hi (lvl r ⊔ lvl s) (lvl t)) }

  record Common4 (r s t x : Lim) : Set where
    field
      k : ℕ
      u v w z : Cr k
      Ru : Rep k r u
      Rv : Rep k s v
      Rw : Rep k t w
      Rz : Rep k x z

  common4 : ∀ r s t x → Common4 r s t x
  common4 r s t x = record
    { k = ((lvl r ⊔ lvl s) ⊔ lvl t) ⊔ lvl x
    ; Ru = rep r (trans‴ (trans‴ (lo (lvl r) (lvl s)) (lo (lvl r ⊔ lvl s) (lvl t))) (lo ((lvl r ⊔ lvl s) ⊔ lvl t) (lvl x)))
    ; Rv = rep s (trans‴ (trans‴ (hi (lvl r) (lvl s)) (lo (lvl r ⊔ lvl s) (lvl t))) (lo ((lvl r ⊔ lvl s) ⊔ lvl t) (lvl x)))
    ; Rw = rep t (trans‴ (hi (lvl r ⊔ lvl s) (lvl t)) (lo ((lvl r ⊔ lvl s) ⊔ lvl t) (lvl x)))
    ; Rz = rep x (hi ((lvl r ⊔ lvl s) ⊔ lvl t) (lvl x)) }

  ------------------------------------------------------------------
  -- Operations natural for the lifts

  module Bin (g : ∀ k → Cr k → Cr k → Cr k)
    (nat : ∀ {k k′} (s : k ≤‴ k′) u v → ↑ s (g k u v) ≡ g k′ (↑ s u) (↑ s v)) where

    op : Lim → Lim → Lim
    op r s = norm (lvl r ⊔ lvl s) (g (lvl r ⊔ lvl s) (↑ (lo (lvl r) (lvl s)) (val r)) (↑ (hi (lvl r) (lvl s)) (val s)))

    rep-op : ∀ {k r s u v} → Rep k r u → Rep k s v → Rep k (op r s) (g k u v)
    rep-op {k} {r} {s} {u} {v} (p ,ʳ h) (q ,ʳ h′) = lev R′ ,ʳ trans (eq R′) (trans (nat (lub p q) U V) (cong₂ (g k) a b))
      where
      U = ↑ (lo (lvl r) (lvl s)) (val r)
      V = ↑ (hi (lvl r) (lvl s)) (val s)
      R′ : Rep k (op r s) (↑ (lub p q) (g (lvl r ⊔ lvl s) U V))
      R′ = rep-up {lvl r ⊔ lvl s} {k} {op r s} {g (lvl r ⊔ lvl s) U V} (norm-rep (lvl r ⊔ lvl s) (g (lvl r ⊔ lvl s) U V)) (lub p q)
      a : ↑ (lub p q) U ≡ u
      a = trans (↑-comp (lo (lvl r) (lvl s)) (lub p q) (val r)) (trans (↑-coh (trans‴ (lo (lvl r) (lvl s)) (lub p q)) p (val r)) h)
      b : ↑ (lub p q) V ≡ v
      b = trans (↑-comp (hi (lvl r) (lvl s)) (lub p q) (val s)) (trans (↑-coh (trans‴ (hi (lvl r) (lvl s)) (lub p q)) q (val s)) h′)

  module Un (g : ∀ k → Cr k → Cr k)
    (nat : ∀ {k k′} (s : k ≤‴ k′) u → ↑ s (g k u) ≡ g k′ (↑ s u)) where

    op : Lim → Lim
    op r = norm (lvl r) (g (lvl r) (val r))

    rep-op : ∀ {k r u} → Rep k r u → Rep k (op r) (g k u)
    rep-op {k} {r} (p ,ʳ h) = lev R′ ,ʳ trans (eq R′) (trans (nat p (val r)) (cong (g k) h))
      where
      R′ : Rep k (op r) (↑ p (g (lvl r) (val r)))
      R′ = rep-up {lvl r} {k} {op r} {g (lvl r) (val r)} (norm-rep (lvl r) (g (lvl r) (val r))) p

  module Const (c : ∀ k → Cr k) (nat : ∀ {k k′} (s : k ≤‴ k′) → ↑ s (c k) ≡ c k′) where
    elt : Lim
    elt = norm zero (c zero)

    rep-elt : ∀ k → Rep k elt (c k)
    rep-elt k = lev R′ ,ʳ trans (eq R′) (nat (ℕP.≤⇒≤‴ (z≤n {k})))
      where
      R′ : Rep k elt (↑ (ℕP.≤⇒≤‴ (z≤n {k})) (c zero))
      R′ = rep-up {zero} {k} {elt} {c zero} (norm-rep zero (c zero)) (ℕP.≤⇒≤‴ (z≤n {k}))

  private module R (k : ℕ) = OrderedDomain (D k)
  private module LD (k : ℕ) = Lemmas (D k)
  private module RK (k : ℕ) = IsCommutativeRing (OrderedDomain.isCommutativeRing (D k))

  infixl 6 _⊕_
  infixl 7 _⊗_
  module P = Bin (λ k → R._+_ k) (λ s u v → OHom.f-+ (liftH s) u v)
  module M = Bin (λ k → R._*_ k) (λ s u v → OHom.f-* (liftH s) u v)
  module N = Un (λ k → R.-_ k) (λ s u → hom-neg (liftH s) u)
  module Z = Const (λ k → R.0# k) (λ s → OHom.f-0 (liftH s))
  module O = Const (λ k → R.1# k) (λ s → OHom.f-1 (liftH s))
  module I (q : ℚ) = Const (λ k → Embedding.ι (E k) q) (λ s → ↑-ι s q)

  _⊕_ _⊗_ : Lim → Lim → Lim
  _⊕_ = P.op
  _⊗_ = M.op
  ⊖_ : Lim → Lim
  ⊖_ = N.op
  0L 1L : Lim
  0L = Z.elt
  1L = O.elt
  ιL : ℚ → Lim
  ιL = I.elt

  ------------------------------------------------------------------
  -- Ring laws: choose a common stage and apply the law there

  open P using () renaming (rep-op to rep⊕)
  open M using () renaming (rep-op to rep⊗)
  open N using () renaming (rep-op to rep⊖)
  open Z using () renaming (rep-elt to rep0)
  open O using () renaming (rep-elt to rep1)

  self : ∀ r → Rep (lvl r) r (val r)
  self r = rep r ≤‴-refl

  ⊕-assoc : ∀ r s t → (r ⊕ s) ⊕ t ≡ r ⊕ (s ⊕ t)
  ⊕-assoc r s t = rep-≡′ (rep⊕ (rep⊕ Ru Rv) Rw) (rep⊕ Ru (rep⊕ Rv Rw)) (RK.+-assoc k u v w)
    where open Common3 (common3 r s t)

  ⊕-comm : ∀ r s → r ⊕ s ≡ s ⊕ r
  ⊕-comm r s = rep-≡′ (rep⊕ Ru Rv) (rep⊕ Rv Ru) (RK.+-comm k u v)
    where open Common2 (common2 r s)

  ⊕-identityˡ : ∀ r → 0L ⊕ r ≡ r
  ⊕-identityˡ r = rep-≡′ (rep⊕ (rep0 (lvl r)) (self r)) (self r) (RK.+-identityˡ (lvl r) (val r))

  ⊖-inverseˡ : ∀ r → ⊖ r ⊕ r ≡ 0L
  ⊖-inverseˡ r = rep-≡′ (rep⊕ (rep⊖ (self r)) (self r)) (rep0 (lvl r)) (RK.-‿inverseˡ (lvl r) (val r))

  ⊖-inverseʳ : ∀ r → r ⊕ ⊖ r ≡ 0L
  ⊖-inverseʳ r = rep-≡′ (rep⊕ (self r) (rep⊖ (self r))) (rep0 (lvl r)) (RK.-‿inverseʳ (lvl r) (val r))

  ⊗-assoc : ∀ r s t → (r ⊗ s) ⊗ t ≡ r ⊗ (s ⊗ t)
  ⊗-assoc r s t = rep-≡′ (rep⊗ (rep⊗ Ru Rv) Rw) (rep⊗ Ru (rep⊗ Rv Rw)) (RK.*-assoc k u v w)
    where open Common3 (common3 r s t)

  ⊗-comm : ∀ r s → r ⊗ s ≡ s ⊗ r
  ⊗-comm r s = rep-≡′ (rep⊗ Ru Rv) (rep⊗ Rv Ru) (RK.*-comm k u v)
    where open Common2 (common2 r s)

  ⊗-identityˡ : ∀ r → 1L ⊗ r ≡ r
  ⊗-identityˡ r = rep-≡′ (rep⊗ (rep1 (lvl r)) (self r)) (self r) (RK.*-identityˡ (lvl r) (val r))

  distribˡ : ∀ r s t → r ⊗ (s ⊕ t) ≡ (r ⊗ s) ⊕ (r ⊗ t)
  distribˡ r s t = rep-≡′ (rep⊗ Ru (rep⊕ Rv Rw)) (rep⊕ (rep⊗ Ru Rv) (rep⊗ Ru Rw)) (RK.distribˡ k u v w)
    where open Common3 (common3 r s t)

  distribʳ : ∀ r s t → (s ⊕ t) ⊗ r ≡ (s ⊗ r) ⊕ (t ⊗ r)
  distribʳ r s t = rep-≡′ (rep⊗ (rep⊕ Rv Rw) Ru) (rep⊕ (rep⊗ Rv Ru) (rep⊗ Rw Ru)) (RK.distribʳ k u v w)
    where open Common3 (common3 r s t)

  isCommutativeRingL : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 0L 1L
  isCommutativeRingL = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = PE.isEquivalence ; ∙-cong = cong₂ _⊕_ }
              ; assoc = ⊕-assoc }
            ; identity = ⊕-identityˡ , (λ r → trans (⊕-comm r 0L) (⊕-identityˡ r)) }
          ; inverse = ⊖-inverseˡ , ⊖-inverseʳ
          ; ⁻¹-cong = cong ⊖_ }
        ; comm = ⊕-comm }
      ; *-cong = cong₂ _⊗_
      ; *-assoc = ⊗-assoc
      ; *-identity = ⊗-identityˡ , (λ r → trans (⊗-comm r 1L) (⊗-identityˡ r))
      ; distrib = distribˡ , (λ r s t → distribʳ r s t) }
    ; *-comm = ⊗-comm }

  ------------------------------------------------------------------
  -- Order

  infix 4 _≤L_
  _≤L_ : Lim → Lim → Set
  r ≤L s = R._≤_ (lvl r ⊔ lvl s) (↑ (lo (lvl r) (lvl s)) (val r)) (↑ (hi (lvl r) (lvl s)) (val s))

  module OrdAt {k r s u v} (Ru : Rep k r u) (Rv : Rep k s v) where
    private
      t = lub (lev Ru) (lev Rv)
      U = ↑ (lo (lvl r) (lvl s)) (val r)
      V = ↑ (hi (lvl r) (lvl s)) (val s)
      a : ↑ t U ≡ u
      a = trans (↑-comp (lo (lvl r) (lvl s)) t (val r)) (trans (↑-coh (trans‴ (lo (lvl r) (lvl s)) t) (lev Ru) (val r)) (eq Ru))
      b : ↑ t V ≡ v
      b = trans (↑-comp (hi (lvl r) (lvl s)) t (val s)) (trans (↑-coh (trans‴ (hi (lvl r) (lvl s)) t) (lev Rv) (val s)) (eq Rv))

    ≤-fwd : r ≤L s → R._≤_ k u v
    ≤-fwd h = subst₂ (R._≤_ k) a b (OHom.f-≤ (liftH t) h)

    ≤-bwd : R._≤_ k u v → r ≤L s
    ≤-bwd h = reflects (D (lvl r ⊔ lvl s)) (D k) (liftH t) (↑-inj t) {U} {V}
      (subst₂ (R._≤_ k) (sym a) (sym b) h)

  ≤L-refl : ∀ r → r ≤L r
  ≤L-refl r = OrdAt.≤-bwd (self r) (self r) (LD.≤-refl (lvl r))

  ≤L-trans : ∀ {r s t} → r ≤L s → s ≤L t → r ≤L t
  ≤L-trans {r} {s} {t} h h′ = OrdAt.≤-bwd Ru Rw
    (LD.≤-trans k (OrdAt.≤-fwd Ru Rv h) (OrdAt.≤-fwd Rv Rw h′))
    where open Common3 (common3 r s t)

  ≤L-antisym : ∀ {r s} → r ≤L s → s ≤L r → r ≡ s
  ≤L-antisym {r} {s} h h′ = rep-≡′ Ru Rv
    (LD.≤-antisym k (OrdAt.≤-fwd Ru Rv h) (OrdAt.≤-fwd Rv Ru h′))
    where open Common2 (common2 r s)

  ≤L-total : ∀ r s → r ≤L s ⊎ s ≤L r
  ≤L-total r s = go (LD.≤-total k u v)
    where
    open Common2 (common2 r s)
    go : R._≤_ k u v ⊎ R._≤_ k v u → r ≤L s ⊎ s ≤L r
    go (inj₁ h) = inj₁ (OrdAt.≤-bwd Ru Rv h)
    go (inj₂ h) = inj₂ (OrdAt.≤-bwd Rv Ru h)

  _≤L?_ : ∀ r s → Dec (r ≤L s)
  r ≤L? s = LD._≤?_ (lvl r ⊔ lvl s) _ _

  _≟L_ : ∀ r s → Dec (r ≡ s)
  r ≟L s = go (LD._≟_ k u v)
    where
    open Common2 (common2 r s)
    go : Dec (u ≡ v) → Dec (r ≡ s)
    go (yes e) = yes (rep-≡′ Ru Rv e)
    go (no ne) = no (λ e → ne (rep-unique Ru (subst (λ x → Rep k x v) (sym e) Rv)))

  isDecTotalOrderL : IsDecTotalOrder _≡_ _≤L_
  isDecTotalOrderL = record
    { isTotalOrder = record
      { isPartialOrder = record
        { isPreorder = record { isEquivalence = PE.isEquivalence ; reflexive = λ { {r} refl → ≤L-refl r } ; trans = λ {r} {s} {t} → ≤L-trans {r} {s} {t} }
        ; antisym = λ {r} {s} → ≤L-antisym {r} {s} }
      ; total = ≤L-total }
    ; _≟_ = _≟L_ ; _≤?_ = _≤L?_ }

  ⊕-mono : ∀ {x y u v} → x ≤L y → u ≤L v → (x ⊕ u) ≤L (y ⊕ v)
  ⊕-mono {x} {y} {u} {v} h h′ = OrdAt.≤-bwd (rep⊕ Ru Rw) (rep⊕ Rv Rz)
    (OrderedDomain.+-mono-≤ (D k) (OrdAt.≤-fwd Ru Rv h) (OrdAt.≤-fwd Rw Rz h′))
    where open Common4 (common4 x y u v)

  ⊗-nonneg : ∀ {a b} → 0L ≤L a → 0L ≤L b → 0L ≤L (a ⊗ b)
  ⊗-nonneg {a} {b} h h′ = OrdAt.≤-bwd Ru (rep⊗ Rv Rw)
    (subst (λ x → R._≤_ k x (R._*_ k v w)) (sym u≡0) (OrderedDomain.mul⁺ (D k) 0≤v 0≤w))
    where
    open Common3 (common3 0L a b)
    u≡0 : u ≡ R.0# k
    u≡0 = rep-unique Ru (rep0 k)
    0≤v : R._≤_ k (R.0# k) v
    0≤v = subst (λ x → R._≤_ k x v) u≡0 (OrdAt.≤-fwd Ru Rv h)
    0≤w : R._≤_ k (R.0# k) w
    0≤w = subst (λ x → R._≤_ k x w) u≡0 (OrdAt.≤-fwd Ru Rw h′)

  ⊗-no-zero : ∀ {a b} → a ⊗ b ≡ 0L → a ≡ 0L ⊎ b ≡ 0L
  ⊗-no-zero {a} {b} h = go (OrderedDomain.no-zero-divisors (D k) uv≡0)
    where
    open Common2 (common2 a b)
    uv≡0 : R._*_ k u v ≡ R.0# k
    uv≡0 = rep-unique (subst (λ x → Rep k x (R._*_ k u v)) h (rep⊗ Ru Rv)) (rep0 k)
    go : u ≡ R.0# k ⊎ v ≡ R.0# k → a ≡ 0L ⊎ b ≡ 0L
    go (inj₁ e) = inj₁ (rep-≡′ Ru (rep0 k) e)
    go (inj₂ e) = inj₂ (rep-≡′ Rv (rep0 k) e)

  ------------------------------------------------------------------
  -- The limit

  Lim-domain : OrderedDomain
  Lim-domain = record
    { Carrier = Lim ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = 0L ; 1# = 1L ; _≤_ = _≤L_
    ; isCommutativeRing = isCommutativeRingL ; isDecTotalOrder = isDecTotalOrderL
    ; +-mono-≤ = λ {x} {y} {u} {v} → ⊕-mono {x} {y} {u} {v}
    ; mul⁺ = λ {a} {b} → ⊗-nonneg {a} {b} ; no-zero-divisors = λ {a} {b} → ⊗-no-zero {a} {b} }

  open I using () renaming (rep-elt to rep-ι)

  Lim-embedding : Embedding Lim-domain
  Lim-embedding = record
    { ι = ιL
    ; ι-0 = rep-≡′ (rep-ι 0ℚ zero) (rep0 zero) (Embedding.ι-0 (E zero))
    ; ι-1 = rep-≡′ (rep-ι ℚ.1ℚ zero) (rep1 zero) (Embedding.ι-1 (E zero))
    ; ι-+ = λ x y → rep-≡′ (rep-ι (x ℚ.+ y) zero) (rep⊕ (rep-ι x zero) (rep-ι y zero)) (Embedding.ι-+ (E zero) x y)
    ; ι-* = λ x y → rep-≡′ (rep-ι (x ℚ.* y) zero) (rep⊗ (rep-ι x zero) (rep-ι y zero)) (Embedding.ι-* (E zero) x y)
    ; ι-≤ = λ {x} {y} h → OrdAt.≤-bwd (rep-ι x zero) (rep-ι y zero) (Embedding.ι-≤ (E zero) h)
    ; ι-inj0 = λ {x} h → Embedding.ι-inj0 (E zero) (rep-unique (rep-ι x zero) (subst (λ z → Rep zero z (R.0# zero)) (sym h) (rep0 zero)) ) }

  -- Each stage maps into the limit by an injective monotone homomorphism over ℚ.
  incl : ∀ n → OHom (D n) Lim-domain
  incl n = record
    { f = norm n
    ; f-0 = rep-≡′ (norm-rep n (R.0# n)) (rep0 n) refl
    ; f-1 = rep-≡′ (norm-rep n (R.1# n)) (rep1 n) refl
    ; f-+ = λ x y → rep-≡′ (norm-rep n (R._+_ n x y)) (rep⊕ (norm-rep n x) (norm-rep n y)) refl
    ; f-* = λ x y → rep-≡′ (norm-rep n (R._*_ n x y)) (rep⊗ (norm-rep n x) (norm-rep n y)) refl
    ; f-≤ = λ {x} {y} h → OrdAt.≤-bwd (norm-rep n x) (norm-rep n y) h }

  incl-inj : ∀ n → Injective (D n) Lim-domain (norm n)
  incl-inj n x y h = rep-unique (norm-rep n x) (subst (λ z → Rep n z y) (sym h) (norm-rep n y))

  incl-ι : ∀ n q → norm n (Embedding.ι (E n) q) ≡ ιL q
  incl-ι n q = rep-≡′ (norm-rep n (Embedding.ι (E n) q)) (rep-ι q n) refl

  -- The order of the limit is the order of any stage that contains both elements.
  ≤L-at : ∀ {k r s u v} → Rep k r u → Rep k s v → (r ≤L s → R._≤_ k u v) × (R._≤_ k u v → r ≤L s)
  ≤L-at Ru Rv = OrdAt.≤-fwd Ru Rv , OrdAt.≤-bwd Ru Rv
