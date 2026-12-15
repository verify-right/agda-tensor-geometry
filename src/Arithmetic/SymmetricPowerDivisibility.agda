{-# OPTIONS --safe --without-K #-}
-- Divisibility of the entries of Symⁿ A.
--
-- Let ξ be an element of a commutative ring and A = [a b; c d]. The entry in row i, column j of Symⁿ A is
-- the coefficient of tⁱ in ℓxⁿ⁻ʲ ℓyʲ, ℓx = a + c t, ℓy = b + d t.
--   ξ ∣ b  ⟹  ξ^(j ∸ i) ∣ entry(i, j)     (`entry-div-b`),
--   ξ ∣ c  ⟹  ξ^(i ∸ j) ∣ entry(i, j)     (`entry-div-c`),
-- where m ∸ k = max(m − k, 0). Reason: of the j factors of ℓy, at most i contribute t, so at least j − i
-- contribute b; of the n − j factors of ℓx, the i − j or more t's beyond the j factors of ℓy contribute c.
-- The proof multiplies the factors one at a time and tracks one exponent bound per coefficient:
--   Hi k F : ξ^(k ∸ i) ∣ coeff F i      (kept by ℓx; raised from k to k+1 by ℓy when ξ ∣ b),
--   Lo k F : ξ^(i ∸ k) ∣ coeff F i      (kept by ℓx when ξ ∣ c; raised from k to k+1 by ℓy).
-- Zero entries and the boundary cases i = 0, j = 0, i > n are included.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
module Arithmetic.SymmetricPowerDivisibility {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

import Relation.Binary.PropositionalEquality as Eq
open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.ListRing.Propositional isRing
open import Arithmetic.HomogeneousSubstitution isRing using (pw)
open import Arithmetic.PolynomialBounds isRing using (_^_)
open import Arithmetic.SymmetricPower isRing renaming (sym to Sym)
open import Arithmetic.SymmetricPowerTriangular isRing using (^-+)
open import Arithmetic.HomogeneousSubstitution isRing using (const-cong)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix)
import Ring.IntegerSolver Ring as S
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _∸_ to _∸ₙ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (∃; _,_)
open import Data.List.Base using (_∷_; [])
open import Data.Integer.Base using (+_)
open CommutativeRing Ring using (+-identityʳ; +-identityˡ; zeroʳ; zeroˡ) renaming (*-comm to *ᴿ-comm; *-identityˡ to *ᴿ-idˡ)

------------------------------------------------------------------------
-- Divisibility by a power of ξ.

-- ξ ∣ y.
record Divides (ξ y : A) : Set where
  constructor divides
  field quotient : A
        equation : y ≡ quotient * ξ

-- ξ^m ∣ x.
record Dv (ξ : A) (m : ℕ) (x : A) : Set where
  constructor dv
  field quotient : A
        equation : x ≡ quotient * ξ ^ m

module _ {ξ : A} where

  Dv-≡ : ∀ {m x y} → x ≡ y → Dv ξ m x → Dv ξ m y
  Dv-≡ refl d = d

  Dv0 : ∀ x → Dv ξ 0 x
  Dv0 x = dv x (sym (*-identityʳ′ x))
    where *-identityʳ′ = λ y → S.solve 1 (λ y → y S.:* S.con (+ 1) S.:= y) refl y

  Dv0∸ : ∀ i x → Dv ξ (0 ∸ₙ i) x
  Dv0∸ zero x = Dv0 x
  Dv0∸ (suc i) x = Dv0 x

  Dv-zero : ∀ m → Dv ξ m 0#
  Dv-zero m = dv 0# (sym (zeroˡ _))

  Dv-+ : ∀ {m x y} → Dv ξ m x → Dv ξ m y → Dv ξ m (x + y)
  Dv-+ {m} (dv p ex) (dv q ey) = dv (p + q) (trans (cong₂ _+_ ex ey)
    (S.solve 3 (λ p q w → p S.:* w S.:+ q S.:* w S.:= (p S.:+ q) S.:* w) refl p q (ξ ^ m)))

  Dv-scale : ∀ {m x} y → Dv ξ m x → Dv ξ m (y * x)
  Dv-scale {m} y (dv q ex) = dv (y * q) (trans (cong (y *_) ex)
    (S.solve 3 (λ y q w → y S.:* (q S.:* w) S.:= y S.:* q S.:* w) refl y q (ξ ^ m)))

  -- Lowering the exponent.
  Dv-mono : ∀ {m m′ x} → m ≤ m′ → Dv ξ m′ x → Dv ξ m x
  Dv-mono {m} {m′} {x} le (dv q ex) with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , refl = dv (q * ξ ^ o) (trans ex
    (trans (cong (q *_) (^-+ ξ m o))
      (S.solve 3 (λ q u v → q S.:* (u S.:* v) S.:= q S.:* v S.:* u) refl q (ξ ^ m) (ξ ^ o))))

  -- ξ ∣ y and ξ^m ∣ x give ξ^(m+1) ∣ y·x.
  Dv-step : ∀ {m x y} → Divides ξ y → Dv ξ m x → Dv ξ (suc m) (y * x)
  Dv-step {m} (divides r ey) (dv q ex) = dv (r * q) (trans (cong₂ _*_ ey ex)
    (S.solve 4 (λ r ξ q w → (r S.:* ξ) S.:* (q S.:* w) S.:= r S.:* q S.:* (ξ S.:* w)) refl r ξ q (ξ ^ m)))

------------------------------------------------------------------------
-- Coefficients of a product with a linear polynomial.

coeff-zero′ : ∀ i → coeff (0# ∷ []) i ≡ 0#
coeff-zero′ zero = refl
coeff-zero′ (suc i) = refl

lin*-0 : ∀ p q F → coeff (lin p q *ₚ F) 0 ≡ p * coeff F 0
lin*-0 p q F = trans (coeff-*-cons p (q ∷ []) F 0) (trans (+-identityʳ _) refl)

lin*-suc : ∀ p q F i → coeff (lin p q *ₚ F) (suc i) ≡ p * coeff F (suc i) + q * coeff F i
lin*-suc p q F i = trans (coeff-*-cons p (q ∷ []) F (suc i)) (cong (λ x → p * coeff F (suc i) + x)
  (trans (coeff-*-cons q [] F i) (trans (cong (λ x → q * coeff F i + x) (coeff-zero′ i)) (+-identityʳ _))))

------------------------------------------------------------------------
-- Exponent arithmetic.

m2 : ∀ k i → k ∸ₙ i ≤ suc (k ∸ₙ suc i)
m2 zero zero = z≤n
m2 zero (suc i) = z≤n
m2 (suc k) zero = NP.≤-refl
m2 (suc k) (suc i) = m2 k i

m3 : ∀ i k → suc i ∸ₙ k ≤ suc (i ∸ₙ k)
m3 i zero = NP.≤-refl
m3 i (suc k) = m2 i k

------------------------------------------------------------------------
-- Two bounds on the coefficients of a polynomial, and how the factors ℓx, ℓy change them.

Hi : A → ℕ → Poly → Set
Hi ξ k F = ∀ i → Dv ξ (k ∸ₙ i) (coeff F i)

Lo : A → ℕ → Poly → Set
Lo ξ k F = ∀ i → Dv ξ (i ∸ₙ k) (coeff F i)

Hi-cong : ∀ {ξ k F G} → F ≈ₚ G → Hi ξ k F → Hi ξ k G
Hi-cong e h i = Dv-≡ (at e i) (h i)

Lo-cong : ∀ {ξ k F G} → F ≈ₚ G → Lo ξ k F → Lo ξ k G
Lo-cong e h i = Dv-≡ (at e i) (h i)

-- ℓx = a + c t keeps Hi.
Hi-x : ∀ {ξ k} a c F → Hi ξ k F → Hi ξ k (lin a c *ₚ F)
Hi-x a c F h zero = Dv-≡ (sym (lin*-0 a c F)) (Dv-scale a (h 0))
Hi-x {ξ} {k} a c F h (suc i) = Dv-≡ (sym (lin*-suc a c F i))
  (Dv-+ (Dv-scale a (h (suc i))) (Dv-scale c (Dv-mono (NP.∸-monoʳ-≤ k (NP.n≤1+n i)) (h i))))

-- ℓy = b + d t with ξ ∣ b raises Hi.
Hi-y : ∀ {ξ k} b d F → Divides ξ b → Hi ξ k F → Hi ξ (suc k) (lin b d *ₚ F)
Hi-y b d F hb h zero = Dv-≡ (sym (lin*-0 b d F)) (Dv-step hb (h 0))
Hi-y {ξ} {k} b d F hb h (suc i) = Dv-≡ (sym (lin*-suc b d F i))
  (Dv-+ (Dv-mono (m2 k i) (Dv-step hb (h (suc i)))) (Dv-scale d (h i)))

-- ℓx = a + c t with ξ ∣ c keeps Lo.
Lo-x : ∀ {ξ k} a c F → Divides ξ c → Lo ξ k F → Lo ξ k (lin a c *ₚ F)
Lo-x a c F hc h zero = Dv-≡ (sym (lin*-0 a c F)) (Dv-scale a (h 0))
Lo-x {ξ} {k} a c F hc h (suc i) = Dv-≡ (sym (lin*-suc a c F i))
  (Dv-+ (Dv-scale a (h (suc i))) (Dv-mono (m3 i k) (Dv-step hc (h i))))

-- ℓy = b + d t raises Lo.
Lo-y : ∀ {ξ k} b d F → Lo ξ k F → Lo ξ (suc k) (lin b d *ₚ F)
Lo-y b d F h zero = Dv-≡ (sym (lin*-0 b d F)) (Dv0 _)
Lo-y {ξ} {k} b d F h (suc i) = Dv-≡ (sym (lin*-suc b d F i))
  (Dv-+ (Dv-mono (NP.∸-monoˡ-≤ k (NP.n≤1+n i)) (Dv-scale b (h (suc i)))) (Dv-scale d (h i)))

------------------------------------------------------------------------
-- Powers.

Hi-pw-y : ∀ {ξ} b d → Divides ξ b → ∀ j → Hi ξ j (pw (lin b d) j)
Hi-pw-y b d hb zero i = Dv0∸ i _
Hi-pw-y b d hb (suc j) = Hi-y {k = j} b d (pw (lin b d) j) hb (Hi-pw-y b d hb j)

Hi-pw-x : ∀ {ξ m} a c k F → Hi ξ m F → Hi ξ m (pw (lin a c) k *ₚ F)
Hi-pw-x {m = m} a c zero F h = Hi-cong {k = m} (≈-sym (*-identityˡ F)) h
Hi-pw-x {m = m} a c (suc k) F h = Hi-cong {k = m} (≈-sym (*-assoc (lin a c) (pw (lin a c) k) F)) (Hi-x {k = m} a c (pw (lin a c) k *ₚ F) (Hi-pw-x {m = m} a c k F h))

Lo-const : ∀ {ξ} → Lo ξ 0 (const 1#)
Lo-const zero = Dv0 _
Lo-const (suc i) = Dv-zero (suc i)

Lo-pw-y : ∀ {ξ} b d j → Lo ξ j (pw (lin b d) j)
Lo-pw-y b d zero = Lo-const
Lo-pw-y b d (suc j) = Lo-y {k = j} b d (pw (lin b d) j) (Lo-pw-y b d j)

Lo-pw-x : ∀ {ξ m} a c → Divides ξ c → ∀ k F → Lo ξ m F → Lo ξ m (pw (lin a c) k *ₚ F)
Lo-pw-x {m = m} a c hc zero F h = Lo-cong {k = m} (≈-sym (*-identityˡ F)) h
Lo-pw-x {m = m} a c hc (suc k) F h = Lo-cong {k = m} (≈-sym (*-assoc (lin a c) (pw (lin a c) k) F)) (Lo-x {k = m} a c (pw (lin a c) k *ₚ F) hc (Lo-pw-x {m = m} a c hc k F h))

------------------------------------------------------------------------
-- Entries of Symⁿ A.

-- ξ ∣ b  ⟹  ξ^(j ∸ i) ∣ (Symⁿ A)ᵢⱼ.
entry-div-b : ∀ {ξ} n (M : Matrix 2 2) → Divides ξ (M fz (fs fz)) → ∀ (i j : Fin (suc n)) →
  Dv ξ (toℕ j ∸ₙ toℕ i) (Sym n M i j)
entry-div-b n M hb i j = Hi-pw-x {m = toℕ j} (M fz fz) (M (fs fz) fz) (n ∸ₙ toℕ j) (pw (ℓy M) (toℕ j))
  (Hi-pw-y (M fz (fs fz)) (M (fs fz) (fs fz)) hb (toℕ j)) (toℕ i)

-- ξ ∣ c  ⟹  ξ^(i ∸ j) ∣ (Symⁿ A)ᵢⱼ.
entry-div-c : ∀ {ξ} n (M : Matrix 2 2) → Divides ξ (M (fs fz) fz) → ∀ (i j : Fin (suc n)) →
  Dv ξ (toℕ i ∸ₙ toℕ j) (Sym n M i j)
entry-div-c n M hc i j = Lo-pw-x {m = toℕ j} (M fz fz) (M (fs fz) fz) hc (n ∸ₙ toℕ j) (pw (ℓy M) (toℕ j))
  (Lo-pw-y (M fz (fs fz)) (M (fs fz) (fs fz)) (toℕ j)) (toℕ i)
