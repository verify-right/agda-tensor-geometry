{-# OPTIONS --safe --without-K #-}
-- The rank of a polynomial matrix at t = 0 from its profile.
--
-- Let A be a matrix over K[t] with Smith form D (`Algebra.SpecializationProfile`). Write `z0` for the number of
-- pivots of t-order 0, that is #{i < R | σ i = 0}. Evaluation at t = 0 is a ring homomorphism K[t] → K, so each minor of
-- A(0) is the value at 0 of the same minor of A (`Matrix.MinorLifting`). The main result `rank0-is` says that
-- the determinantal rank of A(0) over K is z0:
--   * every (z0+1)-minor of A(0) is zero, because t divides the product of the first z0 + 1 pivots, which divides
--     every (z0+1)-minor of A (`t-divides-prefix`);
--   * some z0-minor of A(0) is nonzero: otherwise t divides every z0-minor of A, so t divides the product of the
--     first z0 pivots, but this product is nonzero at 0 (`prefix-at-zero`).
-- The pivots of order 0 come first because the orders are nondecreasing (`z0-tail`).
-- "Some minor is nonzero" is stated as "not every minor vanishes", as in `Algebra.SpecializationProfile`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7; lower semicontinuity of rank under specialization:
--   `Matrix.MinorLifting`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Evaluation {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Algebra.Polynomial.Base isField
  using (Poly; polyRing; Ring; hd; eval; eval-cong; eval-+; eval-*; eval-neg; eval-const; _≈ₚ_)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (dvd⇒hd; hd⇒dvd; hd-*)
open import Algebra.UniformizerValuation polyRing using (valuation; πpow; valuation-dvd; divides⇒≤; ≤⇒divides; Dvd)
open import Algebra.SmithLocalExponents polyRing using (factor-chain; product-nz)
open import Algebra.SmithDivisors polyRing using (factor; prefix; product; Divides; module Divisors)
import Algebra.SmithShape polyRing as S
open S using (_∥_; Smith; Result)
import LinearAlgebra.FieldIntegral
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

private
  module K = CommutativeRing Ring
  module Pl = CommutativeRing polyRing

------------------------------------------------------------------------
-- Evaluation at t = 0 as a ring homomorphism.

ev : Poly → A
ev p = eval p 𝟘

ev-hd : ∀ p → ev p ≡ hd p
ev-hd [] = P.refl
ev-hd (a ∷ p) = P.trans (P.cong (a ⊕_) (K.zeroˡ (eval p 𝟘))) (K.+-identityʳ a)

ev-hom : IsRingHomomorphism (CommutativeRing.rawRing polyRing) (CommutativeRing.rawRing Ring) ev
ev-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ {p} {q} e → eval-cong 𝟘 e }
          ; homo = λ p q → eval-+ p q 𝟘 }
        ; ε-homo = P.refl }
      ; *-homo = λ p q → eval-* p q 𝟘 }
    ; 1#-homo = eval-const 𝟙 𝟘 }
  ; -‿homo = λ p → eval-neg p 𝟘 }

open import Matrix.MinorLifting polyRing Ring ev ev-hom using (minorR; minorS; minor-hom)

------------------------------------------------------------------------
-- Counting pivots of order 0.

ind : ℕ → ℕ
ind zero = 1
ind (suc _) = 0

-- The number of pivots of t-order 0.
z0 : ∀ {m n} {B : Matrix m n} → Smith B → ℕ
z0 (S.pivot d _ nz _ _ s) = ind (valuation T d nz) + z0 s
z0 (S.no-rows _) = 0
z0 (S.no-cols _) = 0
z0 (S.zeros _ _) = 0

z0≤rk : ∀ {m n} {B : Matrix m n} (s : Smith B) → z0 s ≤ rk s
z0≤rk (S.pivot d _ nz _ _ s) = go (valuation T d nz) (z0≤rk s)
  where
  go : ∀ v → z0 s ≤ rk s → ind v + z0 s ≤ suc (rk s)
  go zero le = s≤s le
  go (suc v) le = ℕP.≤-step le
z0≤rk (S.no-rows _) = z≤n
z0≤rk (S.no-cols _) = z≤n
z0≤rk (S.zeros _ _) = z≤n

ind-pos : ∀ {v} → 0 < v → ind v P.≡ 0
ind-pos (s≤s _) = P.refl

-- Orders are nondecreasing, so once a pivot has positive order no later pivot has order 0.
z0-tail : ∀ {m n} {D : Matrix m n} {d} (nz : ¬ (d Pl.≈ Pl.0#)) (s : Smith D) →
  0 < valuation T d nz → d ∥ factor s 0 → z0 s P.≡ 0
z0-tail nz s@(S.pivot d′ D′ nz′ e′ dv′ s′) pos dd =
  P.cong₂ _+_ (ind-pos pos′) (z0-tail nz′ s′ pos′ (factor-chain s zero))
  where
  pos′ = ℕP.<-≤-trans pos (valuation-dvd T _ _ nz nz′ dd)
z0-tail _ (S.no-rows _) _ _ = P.refl
z0-tail _ (S.no-cols _) _ _ = P.refl
z0-tail _ (S.zeros _ _) _ _ = P.refl

-- X divides a pivot of positive order, and does not divide a pivot of order 0.
X : Poly
X = Uniformizer.π T
  where open import Algebra.UniformizerValuation polyRing using (Uniformizer)

pos⇒X∥ : ∀ {d} (nz : ¬ (d Pl.≈ Pl.0#)) → 0 < valuation T d nz → X ∥ d
pos⇒X∥ {d} nz pos with ≤⇒divides T d nz 1 pos
... | y , e = y , Pl.trans e (Pl.*-congʳ (Pl.*-identityʳ X))

X∥⇒pos : ∀ {d} (nz : ¬ (d Pl.≈ Pl.0#)) → X ∥ d → 0 < valuation T d nz
X∥⇒pos {d} nz (y , e) = divides⇒≤ T d nz 1 (y , Pl.trans e (Pl.*-congʳ (Pl.sym (Pl.*-identityʳ X))))

-- t divides the product of the first z0 + 1 pivots.
t-divides-prefix : ∀ {m n} {B : Matrix m n} (s : Smith B) → X ∥ prefix s (suc (z0 s))
t-divides-prefix (S.pivot d D nz e dv s) = go (valuation T d nz) P.refl
  where
  go : ∀ v → v P.≡ valuation T d nz → X ∥ d Pl.* prefix s (ind v + z0 s)
  go zero _ = S.∥-mulˡ {X} {prefix s (suc (z0 s))} d (t-divides-prefix s)
  go (suc v) eq = S.∥-mulʳ {X} {d} (prefix s (ind (suc v) + z0 s)) (pos⇒X∥ nz (P.subst (0 <_) eq (s≤s z≤n)))
t-divides-prefix (S.no-rows _) = S.∥-cong {X} {Pl.0#} {Pl.0# Pl.* Pl.1#} (Pl.sym (Pl.zeroˡ Pl.1#)) (S.∥-zero {X})
t-divides-prefix (S.no-cols _) = S.∥-cong {X} {Pl.0#} {Pl.0# Pl.* Pl.1#} (Pl.sym (Pl.zeroˡ Pl.1#)) (S.∥-zero {X})
t-divides-prefix (S.zeros _ _) = S.∥-cong {X} {Pl.0#} {Pl.0# Pl.* Pl.1#} (Pl.sym (Pl.zeroˡ Pl.1#)) (S.∥-zero {X})

-- The product of the first z0 pivots does not vanish at 0.
prefix-at-zero : ∀ {m n} {B : Matrix m n} (s : Smith B) → ¬ (ev (prefix s (z0 s)) ≡ 𝟘)
prefix-at-zero (S.pivot d D nz e dv s) = go (valuation T d nz) P.refl
  where
  one : ∀ k → k P.≡ 0 → ¬ (ev (prefix (S.pivot d D nz e dv s) k) ≡ 𝟘)
  one .0 P.refl h = 1≢0 (P.trans (P.sym (eval-const 𝟙 𝟘)) h)
  go : ∀ v → v P.≡ valuation T d nz → ¬ (ev (prefix (S.pivot d D nz e dv s) (ind v + z0 s)) ≡ 𝟘)
  go zero eq h = LinearAlgebra.FieldIntegral.integral isField inverse evd≢0 (prefix-at-zero s)
    (P.trans (P.sym (eval-* d (prefix s (z0 s)) 𝟘)) h)
    where
    evd≢0 : ev d ≢ 𝟘
    evd≢0 z = ℕP.1+n≰n (P.subst (1 ≤_) (P.sym eq) (X∥⇒pos nz (hd⇒dvd (P.trans (P.sym (ev-hd d)) z))))
  go (suc v) eq = one (ind (suc v) + z0 s) (z0-tail nz s (P.subst (0 <_) eq (s≤s z≤n)) (factor-chain (S.pivot d D nz e dv s) zero))
prefix-at-zero (S.no-rows _) h = 1≢0 (P.trans (P.sym (eval-const 𝟙 𝟘)) h)
prefix-at-zero (S.no-cols _) h = 1≢0 (P.trans (P.sym (eval-const 𝟙 𝟘)) h)
prefix-at-zero (S.zeros _ _) h = 1≢0 (P.trans (P.sym (eval-const 𝟙 𝟘)) h)

------------------------------------------------------------------------
-- The rank of A(0).

-- All k-minors of the specialization A(0) vanish.
Vanishes₀ : ∀ {m n} → Matrix m n → ℕ → Set
Vanishes₀ {m} {n} M k = ∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → minorS M i j ≡ 𝟘

RankIs₀ : ∀ {m n} → Matrix m n → ℕ → Set
RankIs₀ M r = ¬ Vanishes₀ M r × Vanishes₀ M (suc r)

module _ {m n} {M : Matrix m n} (r : Result M) where
  private
    nrm = Result.normal r

  -- The number of pivots of order 0.
  rank0 : ℕ
  rank0 = z0 nrm

  -- Every (z0+1)-minor of A(0) vanishes.
  rank0-vanish : Vanishes₀ M (suc rank0)
  rank0-vanish i j = P.trans (P.sym (minor-hom M i j))
    (P.trans (ev-hd (minorR M i j)) (dvd⇒hd {minorR M i j} (S.∥-trans {prefix nrm (suc rank0)} {minorR M i j} {X}
      (t-divides-prefix nrm) (Divisors.divides r (suc rank0) i j))))

  -- Some z0-minor of A(0) is nonzero.
  rank0-not-vanish : ¬ Vanishes₀ M rank0
  rank0-not-vanish h = prefix-at-zero nrm (P.trans (ev-hd (prefix nrm rank0)) (dvd⇒hd {prefix nrm rank0} (Divisors.greatest r
    (ℕP.≤-trans (z0≤rk nrm) (rk≤rows nrm)) (ℕP.≤-trans (z0≤rk nrm) (rk≤cols nrm)) X
    (λ i j → hd⇒dvd {minorR M i j} (P.trans (P.sym (ev-hd (minorR M i j))) (P.trans (minor-hom M i j) (h i j)))))))

  -- The determinantal rank of A(0) over K is the number of pivots of t-order 0.
  rank0-is : RankIs₀ M rank0
  rank0-is = rank0-not-vanish , rank0-vanish
