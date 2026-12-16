{-# OPTIONS --safe --without-K #-}
-- Theorem 5.6 of Camps Moreno et al., "Duals of multiplicity codes" (Des. Codes Cryptogr. 94:81 (2026),
-- https://doi.org/10.1007/s10623-026-01812-2), box jets in n variables with the same node set in every variable.
-- Setting: s = |as| unit-separated nodes, multiplicity r = r′ + 1, d = s·r = m + 1, ρ = (node a, order i) ∈ Fin d via `combine`.
-- Λ is the top-coefficient functional of one variable (weights = row m of the Hermite inverse N, `Arithmetic.HermiteTop`),
-- M the block-diagonal matrix of Leibniz weights  M (a,i) (a′,i′) = δ_{aa′} λ̄ a (i + i′).
--   * `box-orthogonality` (⊆):  f of total degree < k and g of total degree ≤ n·m − k have  Σ jet f · M^⊗n · jet g = 0.
--   * `box-dual` (⊇):  every functional c on the jets of box polynomials vanishing on all monomials of total degree < k equals
--     M^⊗n · jet(u) for a coefficient array u supported on total degree ≤ n·m − k.
-- Constructive: the equality is proved by solving, not by comparing dimensions (cf. Theorem 4.9 of the paper).
-- Differences from the paper: one node set S in every variable (the paper allows S₁ × … × S_m), nodes in a ring with
-- unit differences (the paper works over a field), and the polynomial is a coefficient array on exponents < d in every variable
-- (the second description of the dual in the paper's Theorem 5.6).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.MultiplicityBoxDuality {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing using (Ring; Poly; coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; _∷_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
import Arithmetic.HermiteMatrix isRing as HM
import Arithmetic.HermiteTop isRing as HT
import Arithmetic.MultiplicityOrthogonality Ring as MO
import Arithmetic.MultiplicityPairing Ring as MP
import Arithmetic.HankelAntiTriangular Ring as HAT
import Polynomial.JetVanishing Ring as JV
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.ListRing Ring using (X)
open import Polynomial.MonomialExpansion Ring using (coeff-pow-X; kron-refl; kron-off)
open import Data.List.Base using (map)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; sum; _·_; I; _≋_)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Ring) using (power)
open import LinearAlgebra.LevelTriangularPower Ring using (powerLevel)
import LinearAlgebra.TensorPairing Ring as TF
open import LinearAlgebra.PowerFootprint Ring using (mulVec)
import LinearAlgebra.TensorDuality Ring as TD
open CommutativeRing Ring using (_≈_; _*_; 0#; 1#; trans; sym)

module _ (a₀ : A) (as′ : List A) (r′ : ℕ) (sep : JV.SepM (map (λ a → a , suc r′) (a₀ ∷ as′))) where

  as = a₀ ∷ as′
  r = suc r′
  s = length as
  d = s ℕ.* r
  -- d = m + 1 reduces definitionally since both s and r are successors.
  m = r′ ℕ.+ length as′ ℕ.* suc r′

  node = HM.node as r sep
  κ : Fin d
  κ = fromℕ m
  λ′ = HT.weights as r sep κ

  top : MO.Top s r node λ′
  top P lt = ≡.trans (≡.cong (coeff P) (≡.sym κ≡)) (HT.top-functional as r sep κ P lt)
    where κ≡ : toℕ κ ≡.≡ d ∸ 1
          κ≡ = FP.toℕ-fromℕ m

  -- μ n = Λ X^n.
  μ : ℕ → A
  μ n = MP.Λ s r node λ′ (pow X n)

  μ0 : ∀ n → n < m → μ n ≈ 0#
  μ0 n lt = MP.Λ-low s r node λ′ top n lt

  μ1 : μ m ≈ 1#
  μ1 = trans (sym (top (pow X m) (λ i d≤i → trans (coeff-pow-X m i) (kron-off′ i d≤i)))) (trans (coeff-pow-X m m) (kron-refl m))
    where kron-off′ = λ i d≤i → kron-off m i (NP.<-≤-trans (NP.n<1+n m) d≤i)

  HKH = HAT.H m μ μ0 μ1
  HKK = HAT.K m μ μ0 μ1
  HKG = HAT.G m μ μ0 μ1
  HKR = HAT.Rv m μ μ0 μ1

  J1 : Matrix d d
  J1 = HM.J as r sep

  M = MP.Mm s r node λ′

  fac : TF.Factor J1 M HKH
  fac = MP.pairing-factor s r node λ′ d

  -- Theorem 5.6, equality half, any number n of variables.
  box-dual : ∀ n k → k ≤ n ℕ.* m → ∀ (c : Fin (d ^ n) → A) →
    (∀ e → powerLevel toℕ n e < k → sum (λ ρ → c ρ * power n J1 ρ e) ≈ 0#) →
    Σ (Fin (d ^ n) → A) λ u → (∀ e → n ℕ.* m ∸ k < powerLevel toℕ n e → u e ≈ 0#) ×
      ∀ ρ → c ρ ≈ mulVec (power n M) (mulVec (power n J1) u) ρ
  box-dual n k k≤ c ann = TD.power-dual J1 (HM.N as r sep) M HKH HKK HKG HKR toℕ m fac (HM.JN as r sep)
    (HAT.K≋HR m μ μ0 μ1) (HAT.KG m μ μ0 μ1) (HAT.K-triangular m μ μ0 μ1) (HAT.K-diagonal m μ μ0 μ1) (HAT.R-sparse m μ μ0 μ1) n k k≤ c ann

  -- Theorem 5.6, inclusion half (`MultiplicityPairing.box-orthogonality`).
  box-orthogonality = MP.box-orthogonality s r node λ′ top
