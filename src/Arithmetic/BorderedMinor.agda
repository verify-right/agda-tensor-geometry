{-# OPTIONS --safe --without-K #-}
-- Schur-complement identity for a bordered integer matrix.
--
-- Let X be k × k with Δ = det X ≠ 0, ρ a row and y a column of length k, η an entry, and
--     M = [ η  ρ ]        (rows: the new row first, columns: the new column first).
--         [ y  X ]
-- With the Cramer coefficients a_b = Σ_l adj(X)_{b l} y_l of `Arithmetic.CramerCoefficients`,
--     det M = Δ·η − Σ_b ρ_b a_b                                                    (`det-bordered`).
-- Proof: for T′ = [[Δ, −aᵀ],[0, I]] and N = Mᵀ the product T′·N has first row (r, 0, …, 0) with
-- r = Δ·η − Σ ρ_b a_b (the zeros are `cramer-coefficients`) and lower block Xᵀ. So
-- Δ·det N = det(T′N) = r·det X by `det-mul` and first-row expansion; cancel Δ and use det Mᵀ = det M.
-- Use: if the (k+1)-minor M vanishes, then Δ·η = Σ_b ρ_b a_b, the span identity for the new row.
module Arithmetic.BorderedMinor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (Matrix; _·_; I; delta-left; sum; sum-cong-≋; sum-zero)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj)
open import Matrix.LaplaceFirstRow ZP.+-*-commutativeRing using (det-first-row; minor; ep)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.RankDeficientDeterminant using (sum≡wsum; det-zero-row)
open import Arithmetic.CramerCoefficients using (cramer-coefficients)

sum-suc : ∀ {k} (f : Fin (suc k) → ℤ) → sum f ≡ f fz ℤ.+ sum (λ q → f (fs q))
sum-suc f = trans (sum≡wsum f) (cong (λ t → f fz ℤ.+ t) (sym (sum≡wsum (λ q → f (fs q)))))

wsum-neg : ∀ {k} (f : Fin k → ℤ) → wsum (λ b → ℤ.- f b) ≡ ℤ.- wsum f
wsum-neg {zero} f = refl
wsum-neg {suc k} f = trans (cong (λ t → ℤ.- f fz ℤ.+ t) (wsum-neg (λ q → f (fs q)))) (neg-+ (f fz) (wsum (λ q → f (fs q))))
  where neg-+ : ∀ a b → ℤ.- a ℤ.+ ℤ.- b ≡ ℤ.- (a ℤ.+ b)
        neg-+ = solve-∀

wsum-cong : ∀ {k} {f g : Fin k → ℤ} → (∀ b → f b ≡ g b) → wsum f ≡ wsum g
wsum-cong {zero} _ = refl
wsum-cong {suc k} e = cong₂ ℤ._+_ (e fz) (wsum-cong (λ b → e (fs b)))

neg-sum : ∀ {k} (f g : Fin k → ℤ) → sum (λ q → ℤ.- g q ℤ.* f q) ≡ ℤ.- wsum (λ q → f q ℤ.* g q)
neg-sum {k} f g = trans (sum≡wsum {k} (λ q → ℤ.- g q ℤ.* f q))
  (trans (wsum-cong {k} {λ q → ℤ.- g q ℤ.* f q} {λ q → ℤ.- (f q ℤ.* g q)} (λ q → pw (g q) (f q)))
         (wsum-neg {k} (λ q → f q ℤ.* g q)))
  where pw : ∀ u w → ℤ.- u ℤ.* w ≡ ℤ.- (w ℤ.* u)
        pw = solve-∀

-- Determinant of a matrix whose first row is (h, 0, …, 0).
det-head : ∀ {n} (X : Matrix (suc n) (suc n)) → (∀ q → X fz (fs q) ≡ + 0) →
  det X ≡ X fz fz ℤ.* det (minor fz X)
det-head {n} X z = trans (det-first-row X) (trans (sum-suc {n} (λ a → ep (toℕ a) ℤ.* (X fz a ℤ.* det (minor a X))))
  (trans (cong₂ ℤ._+_ (hd (det (minor fz X))) (tl)) (ZP.+-identityʳ _)))
  where
    hd : ∀ d → ep 0 ℤ.* (X fz fz ℤ.* d) ≡ X fz fz ℤ.* d
    hd d = ZP.*-identityˡ _
    zr : ∀ e d → e ℤ.* (+ 0 ℤ.* d) ≡ + 0
    zr = solve-∀
    tl : sum (λ q → ep (toℕ (fs q)) ℤ.* (X fz (fs q) ℤ.* det (minor (fs q) X))) ≡ + 0
    tl = trans (sum-cong-≋ {n} (λ q → trans (cong (λ t → ep (toℕ (fs q)) ℤ.* (t ℤ.* det (minor (fs q) X))) (z q)) (zr (ep (toℕ (fs q))) (det (minor (fs q) X))))) (sum-zero n)

cancel-left : ∀ {Δ u v : ℤ} → Δ ≢ + 0 → Δ ℤ.* u ≡ Δ ℤ.* v → u ≡ v
cancel-left {Δ} {u} {v} nz e = ZP.*-cancelˡ-≡ Δ u v {{ℤ.≢-nonZero nz}} e

module _ {k : ℕ} (X : Matrix k k) (ρ y : Fin k → ℤ) (η : ℤ) where

  Δ : ℤ
  Δ = det X

  a : Fin k → ℤ
  a b = sum (λ l → adj X b l ℤ.* y l)

  r : ℤ
  r = Δ ℤ.* η ℤ.- wsum (λ b → ρ b ℤ.* a b)

  bordered : Matrix (suc k) (suc k)
  bordered fz fz = η
  bordered fz (fs q) = ρ q
  bordered (fs p) fz = y p
  bordered (fs p) (fs q) = X p q

  N : Matrix (suc k) (suc k)
  N i j = bordered j i

  T′ : Matrix (suc k) (suc k)
  T′ fz fz = Δ
  T′ fz (fs q) = ℤ.- a q
  T′ (fs p) fz = + 0
  T′ (fs p) (fs q) = I p q

  R : Matrix (suc k) (suc k)
  R fz fz = r
  R fz (fs q) = + 0
  R (fs p) fz = ρ p
  R (fs p) (fs q) = X q p

  T′N≡R : ∀ i j → (T′ · N) i j ≡ R i j
  T′N≡R fz fz = trans (sum-suc (λ l → T′ fz l ℤ.* N l fz)) (cong (λ t → Δ ℤ.* η ℤ.+ t) (neg-sum ρ a))
  T′N≡R fz (fs p) = trans (sum-suc (λ l → T′ fz l ℤ.* N l (fs p)))
    (trans (cong (λ t → Δ ℤ.* y p ℤ.+ t) (neg-sum (X p) a))
      (trans (cong (λ t → t ℤ.+ ℤ.- wsum (λ q → X p q ℤ.* a q)) (cramer-coefficients X y p)) (ZP.+-inverseʳ (wsum (λ q → X p q ℤ.* a q)))))
  T′N≡R (fs q) fz = trans (sum-suc (λ l → T′ (fs q) l ℤ.* N l fz))
    (trans (cong (λ t → + 0 ℤ.* η ℤ.+ t) (delta-left q ρ)) (ZP.+-identityˡ (ρ q)))
  T′N≡R (fs q) (fs p) = trans (sum-suc (λ l → T′ (fs q) l ℤ.* N l (fs p)))
    (trans (cong (λ t → + 0 ℤ.* y p ℤ.+ t) (delta-left q (λ l → X p l))) (ZP.+-identityˡ (X p q)))

  det-R : det R ≡ r ℤ.* Δ
  det-R = trans (det-head R (λ q → refl)) (cong (r ℤ.*_) (det-transpose X))

  det-T′ : det T′ ≡ Δ
  det-T′ = trans (sym (det-transpose T′))
    (trans (det-head (λ i j → T′ j i) (λ q → refl))
      (trans (cong (Δ ℤ.*_) (trans (det-transpose (I {k})) (det-identity k))) (ZP.*-identityʳ Δ)))

  -- det M = Δ·η − Σ ρ_b a_b, provided Δ ≠ 0.
  det-bordered : Δ ≢ + 0 → det bordered ≡ r
  det-bordered nz = trans (sym (det-transpose bordered)) (cancel-left nz eq)
    where
      eq : Δ ℤ.* det N ≡ Δ ℤ.* r
      eq = trans (cong (ℤ._* det N) (sym det-T′))
             (trans (sym (det-mul T′ N))
               (trans (det-cong {M = T′ · N} {N = R} T′N≡R) (trans det-R (ZP.*-comm r Δ))))
