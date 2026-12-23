{-# OPTIONS --safe --without-K #-}
-- The block Toeplitz matrix of a polynomial matrix: A mod t^L as a K-linear map.
--
-- For an m × n matrix A over K[t] let T_L(A) be the (m·L) × (n·L) matrix over K with entry
--     T_L(A) (i,a) (j,b) = coeff_{a−b} (A i j)   if b ≤ a < L,    0 otherwise,
-- the matrix of A acting on (K[t]/(t^L))ⁿ → (K[t]/(t^L))ᵐ in the monomial bases (`Matrix.SeriesExpansion.expand`).
--   * `T-cong`:  A ≈ A′ entrywise modulo t^L  ⇒  T_L A ≋ T_L A′   (T_L is a function of A mod t^L);
--   * `T-mul`:   T_L (A · B) ≋ T_L A · T_L B;
--   * `T-I`:     T_L I ≋ I;
--   * `T-invertible`:  U invertible over K[t]  ⇒  T_L U invertible over K.
-- The first two lift `expand-mul` from the ring K[t]/(t^L) to K[t] along the quotient map; no field structure is used.
-- Reference: M. Fliess, "Matrices de Hankel", J. Math. Pures Appl. 53 (1974), for the Toeplitz/Hankel encoding of
--   truncated series; K-linear structure: S. Lang, Algebra, rev. 3rd ed., Ch. III §7.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.JetToeplitz {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.Base isRing as PB
open import Algebra.Polynomial.Base isRing using (Poly; polyRing; Ring)
import Polynomial.ListRing Ring as LR
open import Polynomial.ListTruncated Ring using (_≈[_]_; agree; low; truncated; lift)
open import Matrix.SeriesExpansion Ring using (expand; expand-mul; expand-I; tm-cong)
open import Polynomial.ListTruncated Ring using (+-cong′; trans′)
import Matrix.Base (CommutativeRing.semiring polyRing) as MP
import Matrix.Base (CommutativeRing.semiring Ring) as MK
import Matrix.Base
import Matrix.Equivalence Ring as EK
import Matrix.Equivalence polyRing as EP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Base using (toℕ; remQuot; combine)
open import Data.Fin.Properties using (toℕ<n)
import Data.Fin.Base as Fin
open Fin using (Fin)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)

private
  variable m n k : ℕ


-- Entrywise equality modulo t^L.
_≋[_]_ : MP.Matrix m n → ℕ → MP.Matrix m n → Set
A ≋[ L ] B = ∀ i j → A i j ≈[ L ] B i j

-- T_L(A) = the matrix of multiplication by A on (K[t]/(t^L))ⁿ.
T : ∀ L → MP.Matrix m n → MK.Matrix (m ℕ.* L) (n ℕ.* L)
T L A = expand L A

-- T_L only depends on A modulo t^L.
T-cong : ∀ L {A B : MP.Matrix m n} → A ≋[ L ] B → T L A MK.≋ T L B
T-cong {m} {n} L {A} {B} e p q =
  tm-cong L (A (proj₁ (remQuot {m} L p)) (proj₁ (remQuot {n} L q))) (B (proj₁ (remQuot {m} L p)) (proj₁ (remQuot {n} L q)))
    (toℕ (proj₂ (remQuot {m} L p))) (toℕ (proj₂ (remQuot {n} L q))) (toℕ<n (proj₂ (remQuot {m} L p))) (e _ _)

-- Operations of K[t] and K[t]/(t^L) agree on representatives.
+-same : ∀ p q → p PB.+ₚ q ≡ p LR.+ₚ q
+-same [] q = refl
+-same (a ∷ p) [] = refl
+-same (a ∷ p) (b ∷ q) = cong (_ ∷_) (+-same p q)

*-same : ∀ p q → p PB.*ₚ q ≡ p LR.*ₚ q
*-same [] q = refl
*-same (a ∷ p) q = trans (cong (a PB.· q PB.+ₚ_) (cong (_ ∷_) (*-same p q))) (+-same (a PB.· q) _)

coeff-same : ∀ p n → PB.coeff p n ≡ LR.coeff p n
coeff-same [] n = refl
coeff-same (a ∷ p) zero = refl
coeff-same (a ∷ p) (suc n) = coeff-same p n

≈⇒≈ : ∀ {p q} → p PB.≈ₚ q → p LR.≈ₚ q
≈⇒≈ {p} {q} e = LR.coeffs λ n → trans (sym (coeff-same p n)) (trans (PB.at e n) (coeff-same q n))

≡⇒≈ : ∀ {p q} → p ≡ q → p LR.≈ₚ q
≡⇒≈ refl = LR.≈-refl

module _ (L : ℕ) where
  private module MT = Matrix.Base (CommutativeRing.semiring (truncated L))

  -- Sums over K[t] and over K[t]/(t^L) agree modulo t^L.
  sum-same : ∀ k (f g : Fin k → Poly) → (∀ l → f l ≈[ L ] g l) → MP.sum f ≈[ L ] MT.sum g
  sum-same zero f g e = lift LR.≈-refl
  sum-same (suc k) f g e = trans′ (lift (≡⇒≈ (+-same (f Fin.zero) (MP.sum (λ l → f (Fin.suc l)))))) (+-cong′ (e Fin.zero) (sum-same k (λ l → f (Fin.suc l)) (λ l → g (Fin.suc l)) (λ l → e (Fin.suc l))))

  mul-same : ∀ (A : MP.Matrix m k) (B : MP.Matrix k n) → (A MP.· B) ≋[ L ] (A MT.· B)
  mul-same {k = k} A B i j = sum-same k _ _ (λ l → lift (≡⇒≈ (*-same (A i l) (B l j))))

  T-mul : (A : MP.Matrix m k) (B : MP.Matrix k n) → T L (A MP.· B) MK.≋ (T L A MK.· T L B)
  T-mul A B p q = P.trans (T-cong L (mul-same A B) p q) (expand-mul L A B p q)

  -- Equality of matrices over K[t] gives equality modulo t^L.
  lift-matrix : ∀ {A B : MP.Matrix m n} → A MP.≋ B → A ≋[ L ] B
  lift-matrix e i j = lift (≈⇒≈ (e i j))

  I-same : ∀ {n} → MP.I {n} ≋[ L ] MT.I {n}
  I-same Fin.zero Fin.zero = lift LR.≈-refl
  I-same Fin.zero (Fin.suc j) = lift LR.≈-refl
  I-same (Fin.suc i) Fin.zero = lift LR.≈-refl
  I-same (Fin.suc i) (Fin.suc j) = I-same i j

  T-I : ∀ {n} → T L (MP.I {n}) MK.≋ MK.I {n ℕ.* L}
  T-I {n} p q = P.trans (T-cong {n} {n} L I-same p q) (expand-I L {n} p q)

  T-invertible : ∀ {n} {U : MP.Matrix n n} → EP.Invertible U → EK.Invertible (T L U)
  T-invertible {n} {U} u = record
    { inverse = T L (EP.inverse u)
    ; left = λ p q → P.trans (P.sym (T-mul {n} {n} {n} (EP.inverse u) U p q)) (P.trans (T-cong {n} {n} L (lift-matrix (EP.left u)) p q) (T-I {n} p q))
    ; right = λ p q → P.trans (P.sym (T-mul {n} {n} {n} U (EP.inverse u) p q)) (P.trans (T-cong {n} {n} L (lift-matrix (EP.right u)) p q) (T-I {n} p q))
    }

  -- T_L carries equivalence over K[t] to equivalence over K.
  T-equivalent : ∀ {m n} {A B : MP.Matrix m n} → EP.Equivalent A B → EK.Equivalent (T L A) (T L B)
  T-equivalent {m} {n} {A} {B} e = record
    { left-factor = T L (EP.left-factor e)
    ; right-factor = T L (EP.right-factor e)
    ; left-invertible = T-invertible (EP.left-invertible e)
    ; right-invertible = T-invertible (EP.right-invertible e)
    ; certificate = λ p q → P.trans (P.sym (MK.·-cong (T-mul {m} {m} {n} U A) (MK.≋-refl {A = T L V}) p q))
        (P.trans (P.sym (T-mul {m} {n} {n} (U MP.· A) V p q)) (T-cong {m} {n} L (lift-matrix (EP.certificate e)) p q))
    }
    where
    U = EP.left-factor e
    V = EP.right-factor e
