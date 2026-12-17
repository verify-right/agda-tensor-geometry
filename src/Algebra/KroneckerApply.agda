{-# OPTIONS --safe --without-K #-}
-- The action of a Kronecker product on a vector, coordinatewise.
--
-- For A : m × n, B : p × r and v on Fin (n · r), indexed by pairs (a, b) via `combine`:
--   ((A ⊗ B) v)(i, k) = Σₐ A i a · Σ_b B k b · v(a, b)   (`kron-apply`).
-- With A = π₁, B = π₂ this reads ((π₁ ⊗ π₂) v)(i, k) = (π₁ (ψ h̄))ᵢ for the matrix ψ(a, b) = v(a, b) and h̄ = row k of π₂.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.KroneckerApply {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ℕ_)
open import Data.Fin.Base using (Fin; combine)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; sum-combine)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.MatrixContraction R using (act)
open import Algebra.SpecialContraction using (_⟨$⟩_)

kron-apply : ∀ {m n p r} (A : Matrix m n) (B : Matrix p r) (v : Fin (n ×ℕ r) → Carrier) (i : Fin m) (k : Fin p) →
  (act (A ⊗ B) ⟨$⟩ v) (combine i k) ≈ sum {n} (λ a → A i a * sum {r} (λ b → B k b * v (combine a b)))
kron-apply {m} {n} {p} {r} A B v i k =
  trans (sum-combine n (λ x → (A ⊗ B) (combine i k) x * v x))
    (sum-cong-≋ {n} (λ a → trans (sum-cong-≋ {r} (λ b → trans (*-congʳ (reflexive (entry A B i a k b))) (*-assoc _ _ _)))
                                  (sym (*-distribˡ-sum (A i a) (λ b → B k b * v (combine a b))))))

-- Contracting a cycle of d₁ ⊗ 1 + 1 ⊗ d₂ with a covector K (rows k) satisfying K d₂ = 0 gives a cycle of d₁:
-- if ((D₁ ⊗ I) ⊞ (I ⊗ D₂)) v = 0 and K · D₂ = 0 then Σₐ D₁ a′ a · Σ_b K k b · v(a, b) = 0 (`contract-cycle`).
open import Matrix.Base semiring using (I; _·_; _≋_; delta-left; delta-right)
open import Matrix.KroneckerRing R using (_⊞_)
open import Algebra.MatrixContraction R using (act-⊞)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
open import Matrix.Base semiring using (sum-zero)

-- ((D₁ ⊗ I) v)(a′, b) = Σₐ D₁ a′ a v(a, b) and ((I ⊗ D₂) v)(a′, b) = Σ_b′ D₂ b b′ v(a′, b′).
module _ where
  left-act : ∀ {n r} (D₁ : Matrix n n) (v : Fin (n ×ℕ r) → Carrier) a′ b →
    (act (D₁ ⊗ I {r}) ⟨$⟩ v) (combine a′ b) ≈ sum {n} (λ a → D₁ a′ a * v (combine a b))
  left-act {n} {r} D₁ v a′ b = trans (kron-apply D₁ (I {r}) v a′ b) (sum-cong-≋ {n} (λ a → *-congˡ (delta-left b (λ b′ → v (combine a b′)))))

  right-act : ∀ {n r} (D₂ : Matrix r r) (v : Fin (n ×ℕ r) → Carrier) a′ b →
    (act (I {n} ⊗ D₂) ⟨$⟩ v) (combine a′ b) ≈ sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))
  right-act {n} {r} D₂ v a′ b = trans (kron-apply (I {n}) D₂ v a′ b) (delta-left a′ (λ a → sum {r} (λ b′ → D₂ b b′ * v (combine a b′))))

contract-cycle : ∀ {n r p} (D₁ : Matrix n n) (D₂ : Matrix r r) (K : Matrix p r) (v : Fin (n ×ℕ r) → Carrier) →
  (K · D₂) ≋ (λ _ _ → 0#) → (∀ x → (act ((D₁ ⊗ I {r}) ⊞ (I {n} ⊗ D₂)) ⟨$⟩ v) x ≈ 0#) →
  ∀ k a′ → sum {n} (λ a → D₁ a′ a * sum {r} (λ b → K k b * v (combine a b))) ≈ 0#
contract-cycle {n} {r} {p} D₁ D₂ K v KD cyc k a′ = begin
  sum {n} (λ a → D₁ a′ a * sum {r} (λ b → K k b * v (combine a b)))
    ≈⟨ sum-cong-≋ {n} (λ a → trans (*-distribˡ-sum (D₁ a′ a) (λ b → K k b * v (combine a b))) (sum-cong-≋ {r} (λ b → x∘yz≈y∘xz (D₁ a′ a) (K k b) (v (combine a b))))) ⟩
  sum {n} (λ a → sum {r} (λ b → K k b * (D₁ a′ a * v (combine a b))))
    ≈⟨ ∑-comm {n} {r} (λ a b → K k b * (D₁ a′ a * v (combine a b))) ⟩
  sum {r} (λ b → sum {n} (λ a → K k b * (D₁ a′ a * v (combine a b))))
    ≈⟨ sum-cong-≋ {r} (λ b → sym (*-distribˡ-sum (K k b) (λ a → D₁ a′ a * v (combine a b)))) ⟩
  sum {r} (λ b → K k b * sum {n} (λ a → D₁ a′ a * v (combine a b)))
    ≈⟨ sum-cong-≋ {r} (λ b → *-congˡ (row-eq b)) ⟩
  sum {r} (λ b → K k b * (- sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))))
    ≈⟨ sum-cong-≋ {r} (λ b → sym (-‿distribʳ-* (K k b) (sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))))) ⟩
  sum {r} (λ b → - (K k b * sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))))
    ≈⟨ sum-neg {r} (λ b → K k b * sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))) ⟩
  - sum {r} (λ b → K k b * sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′)))
    ≈⟨ -‿cong second ⟩
  - 0#
    ≈⟨ -0#≈0# ⟩
  0# ∎
  where
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Algebra.Properties.Ring ring using (-‿distribʳ-*; -0#≈0#; +-inverseˡ-unique)
  open import Data.Nat.Base using () renaming (zero to nz; suc to ns)
  open import Algebra.Properties.AbelianGroup +-abelianGroup using () renaming (⁻¹-∙-comm to neg-+)
  x∘yz≈y∘xz : ∀ x y z → x * (y * z) ≈ y * (x * z)
  x∘yz≈y∘xz x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))
  sum-neg : ∀ {t} (f : Fin t → Carrier) → sum {t} (λ j → - f j) ≈ - sum {t} f
  sum-neg {nz} f = sym -0#≈0#
  sum-neg {ns t} f = trans (+-congˡ (sum-neg {t} (λ j → f (Data.Fin.Base.suc j)))) (neg-+ (f Data.Fin.Base.zero) (sum {t} (λ j → f (Data.Fin.Base.suc j))))
    where import Data.Fin.Base
  -- Row (a′, b) of the cycle equation.
  row-eq : ∀ b → sum {n} (λ a → D₁ a′ a * v (combine a b)) ≈ - sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))
  row-eq b = +-inverseˡ-unique _ _ (trans (sym (+-cong (left-act D₁ v a′ b) (right-act D₂ v a′ b)))
    (trans (sym (act-⊞ (D₁ ⊗ I {r}) (I {n} ⊗ D₂) v (combine a′ b))) (cyc (combine a′ b))))
  -- Σ_b K k b Σ_b′ D₂ b b′ v(a′, b′) = Σ_b′ (K D₂) k b′ v(a′, b′) = 0.
  second : sum {r} (λ b → K k b * sum {r} (λ b′ → D₂ b b′ * v (combine a′ b′))) ≈ 0#
  second = trans (sum-cong-≋ {r} (λ b → trans (*-distribˡ-sum (K k b) (λ b′ → D₂ b b′ * v (combine a′ b′))) (sum-cong-≋ {r} (λ b′ → sym (*-assoc (K k b) (D₂ b b′) (v (combine a′ b′)))))))
    (trans (∑-comm {r} {r} (λ b b′ → (K k b * D₂ b b′) * v (combine a′ b′)))
    (trans (sum-cong-≋ {r} (λ b′ → trans (sym (*-distribʳ-sum (v (combine a′ b′)) (λ b → K k b * D₂ b b′))) (trans (*-congʳ (KD k b′)) (zeroˡ _))))
    (sum-zero r)))
