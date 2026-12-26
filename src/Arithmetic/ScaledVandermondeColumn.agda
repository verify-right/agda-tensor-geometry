{-# OPTIONS --safe --without-K #-}
-- A polynomial of degree < d supported at one grid node determines
-- a scaled column of the inverse, even when its value is not a unit.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.ScaledVandermondeColumn {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; semiring; trans; sym; refl; *-cong; *-assoc; *-comm)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; toℕ)
open import Polynomial.ListRing R using (Poly; eval; coeff; eval-cong)
open import Polynomial.UnitNodeVanishing R using (Lt; Sep)
open import Arithmetic.VandermondeInverse R using (V; N; VN; V-inj; node; V-eval; tabulate-coeff)
open import Matrix.Base semiring using (I; sum; sum-cong-≋; *-distribˡ-sum)

module _ (as : List Carrier) (sep : Sep as) where
  private
    d = length as

  scaled-column : (j : Fin d) (P : Poly) (a : Carrier) → Lt d P →
    (∀ i → eval P (node as sep i) ≈ a * I i j) →
    ∀ k → coeff P (toℕ k) ≈ a * N as sep k j
  scaled-column j P a lt fit = V-inj as sep (λ k → coeff P (toℕ k)) (λ k → a * N as sep k j) same
    where
    same : ∀ i → sum (λ k → V as sep i k * coeff P (toℕ k)) ≈ sum (λ k → V as sep i k * (a * N as sep k j))
    same i = trans (V-eval as sep (λ k → coeff P (toℕ k)) i)
      (trans (eval-cong (node as sep i) (tabulate-coeff d P lt))
      (trans (fit i)
      (trans (*-cong refl (sym (VN as sep i j)))
      (trans (*-distribˡ-sum {d} a (λ k → V as sep i k * N as sep k j))
        (sum-cong-≋ {d} (λ k → swap (V as sep i k) (N as sep k j)))))))
      where
      swap : ∀ x y → a * (x * y) ≈ x * (a * y)
      swap x y = trans (sym (*-assoc a x y)) (trans (*-cong (*-comm a x) refl) (*-assoc x a y))
