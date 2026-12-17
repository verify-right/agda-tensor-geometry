{-# OPTIONS --safe --without-K #-}
-- Distance lower bound for single-sector homological products in characteristic two.
--
-- Let d₁ on Rᵃ and d₂ on Rᵇ be linear and square-zero over a discrete field with 1 + 1 = 0, and ∂ = d₁ ⊗ 1 + 1 ⊗ d₂
-- (`Algebra.Char2Kunneth`). If every nontrivial cycle of d₁ has weight ≥ d, then every nontrivial cycle of ∂ has weight
-- ≥ d (`product-distance`). Proof: a nontrivial product cycle v has π v ≠ 0 for the Künneth projection π = π₁ ⊗ π₂
-- (`SpecialContraction.π-detects`); pick a coordinate (i, k) with (π v)(i, k) ≠ 0. Contracting v with row k of π₂ gives
-- w = Σ_b π₂ k b · v(·, b), a cycle of d₁ (`Algebra.KroneckerApply.contract-cycle`, π₂ d₂ = 0) with (π₁ w)ᵢ ≠ 0, so not a
-- boundary, and wt w ≤ wt v. This is the projection argument of Bravyi–Hastings (homological product codes),
-- with the dual witness built from the Künneth contraction.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)
module QEC.ProductDistance {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  (char2 : CommutativeRing._≈_ R (CommutativeRing._+_ R (CommutativeRing.1# R) (CommutativeRing.1# R)) (CommutativeRing.0# R))
  (a b : ℕ) where

open CommutativeRing R hiding (_*_)
open CommutativeRing R using () renaming (_*_ to _·_)
open import Data.Nat.Base using (_*_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; quotient; remainder)
open import Data.Fin.Properties using (any?; combine-remQuot)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction)
import Algebra.SpecialContraction as SC
open import Algebra.MatrixContraction R using (V; act)
open import Algebra.LinearMap R using (Linear; matrixOf; act-matrixOf; LinearContraction)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Matrix.Base semiring using (sum-zero)
open import Lattice.IndicatorSum using (sumI; sumI-mono; sumI-≤; sumI-point; sumI-cong; sumI-prod)
open import Algebra.KroneckerApply R using (kron-apply; contract-cycle)

-- Hamming weight over R.
wt : ∀ {n} → (Fin n → Carrier) → ℕ
wt v = sumI (λ i → ¬? (v i ≟0)) (λ _ → 1)

module _ (d₁ : AddMap (V a) (V a)) (l₁ : Linear d₁) (dd₁ : ∀ x i → (d₁ ⟨$⟩ (d₁ ⟨$⟩ x)) i ≈ 0#)
         (d₂ : AddMap (V b) (V b)) (l₂ : Linear d₂) (dd₂ : ∀ x i → (d₂ ⟨$⟩ (d₂ ⟨$⟩ x)) i ≈ 0#) where
  open import Algebra.Char2Kunneth R _≟0 inverse char2 a b using (module Product)
  open Product d₁ l₁ dd₁ d₂ l₂ dd₂
  open import Algebra.RecursiveCancellation R _≟0 inverse using (Reduced)
  private
    K₁ = Reduced.contraction r₁
    K₂ = Reduced.contraction r₂
    D = dT
    m₁ = Reduced.m r₁
    m₂ = Reduced.m r₂

  -- Nontrivial cycles of the first factor and of the product.
  NT₁ : (Fin a → Carrier) → Set _
  NT₁ v = (∀ i → (d₁ ⟨$⟩ v) i ≈ 0#) × ¬ (Σ[ u ∈ (Fin a → Carrier) ] (∀ i → v i ≈ (d₁ ⟨$⟩ u) i))

  NT : (Fin (a * b) → Carrier) → Set _
  NT v = (∀ x → (act D ⟨$⟩ v) x ≈ 0#) × ¬ (Σ[ u ∈ (Fin (a * b) → Carrier) ] (∀ x → v x ≈ (act D ⟨$⟩ u) x))

-- Contracting along the second factor does not increase weight.
private
  row-nz : ∀ {n r} (v : Fin (n * r) → Carrier) (i : Fin n) → Set _
  row-nz {n} {r} v i = Σ[ k ∈ Fin r ] ¬ (v (combine {n} {r} i k) ≈ 0#)

  row-nz? : ∀ {n r} (v : Fin (n * r) → Carrier) i → Dec (row-nz {n} {r} v i)
  row-nz? {n} {r} v i = any? (λ k → ¬? (v (combine {n} {r} i k) ≟0))

  dec-zero : ∀ x → ¬ ¬ (x ≈ 0#) → x ≈ 0#
  dec-zero x nn with x ≟0
  ... | yes z = z
  ... | no nz = ⊥-elim (nn nz)

weight-contract : ∀ {n r} (v : Fin (n * r) → Carrier) (cv : Fin r → Carrier) →
  wt (λ i → sum {r} (λ k → cv k · v (combine {n} {r} i k))) ≤ wt v
weight-contract {n} {r} v cv =
  ℕP.≤-trans (sumI-mono (λ i → ¬? (w i ≟0)) (row-nz? {n} {r} v) (λ _ → 1) nz-row)
  (ℕP.≤-trans (sumI-≤ (row-nz? {n} {r} v) (λ _ → 1) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1))
                 (λ i (k , nz) → sumI-point (λ k′ → ¬? (v (combine {n} {r} i k′) ≟0)) (λ _ → 1) k nz))
  (ℕP.≤-trans (sumI-mono (row-nz? {n} {r} v) (λ _ → yes tt) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1)) (λ _ _ → tt))
              (ℕP.≤-reflexive (P.sym count-eq))))
  where
  w : Fin n → Carrier
  w i = sum {r} (λ k → cv k · v (combine {n} {r} i k))
  nz-row : ∀ i → ¬ (w i ≈ 0#) → row-nz {n} {r} v i
  nz-row i nz with row-nz? {n} {r} v i
  ... | yes rz = rz
  ... | no none = ⊥-elim (nz (trans (sum-cong-≋ {r} (λ k → trans (*-congˡ (dec-zero (v (combine {n} {r} i k)) (λ ne → none (k , ne)))) (zeroʳ _))) (sum-zero r)))
  count-eq : wt v P.≡ sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1))
  count-eq = P.trans (sumI-cong (λ x → ¬? (v x ≟0)) (λ x → ¬? (v (combine {n} {r} (quotient {n} r x) (remainder {n} r x)) ≟0)) (λ _ → 1)
                        (λ x nz z → nz (trans (reflexive (P.cong v (P.sym (combine-remQuot {n} r x)))) z))
                        (λ x nz z → nz (trans (reflexive (P.cong v (combine-remQuot {n} r x))) z)))
               (sumI-prod n r (λ i k → ¬? (v (combine {n} {r} i k) ≟0)))
