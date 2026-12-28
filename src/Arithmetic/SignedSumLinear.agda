{-# OPTIONS --safe --without-K #-}

-- Linearity of signed sums in the vector, and interchange of the two sums in the Garnir
-- argument.
--
-- For a list P of signed endomorphisms, v ↦ Σ_{p∈P} sgn p · p v is additive and commutes
-- with the sign action.  Hence for e = Σ_{c∈C} sgn c · c v₀,
--     N e = Σ_{c∈C} sgn c · N (c v₀),
-- the quantity shown to vanish by Arithmetic.GarnirAssemblySetoid.N-vanishes-generalₛ.
-- Reference: James, LNM 682, §7 (the sum over S_{A∪B} applied to the polytabloid e_t).

module Arithmetic.SignedSumLinear where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumPermutation using (column-sum)
import Algebra.Properties.Group as GroupProps

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Relation.Binary.Reasoning.Setoid setoid

  sg-comm : ∀ a b x → sg a (sg b x) ≈ sg b (sg a x)
  sg-comm false b x = refl
  sg-comm true false x = refl
  sg-comm true true x = refl

  medial : ∀ a b c d → (a ∙ b) ∙ (c ∙ d) ≈ (a ∙ c) ∙ (b ∙ d)
  medial a b c d = begin
    (a ∙ b) ∙ (c ∙ d)  ≈⟨ assoc a b _ ⟩
    a ∙ (b ∙ (c ∙ d))  ≈⟨ ∙-cong refl (sym (assoc b c d)) ⟩
    a ∙ ((b ∙ c) ∙ d)  ≈⟨ ∙-cong refl (∙-cong (comm b c) refl) ⟩
    a ∙ ((c ∙ b) ∙ d)  ≈⟨ ∙-cong refl (assoc c b d) ⟩
    a ∙ (c ∙ (b ∙ d)) ≈⟨ sym (assoc a c _) ⟩
    (a ∙ c) ∙ (b ∙ d)  ∎

  term-∙ : ∀ p x y → term p (x ∙ y) ≈ term p x ∙ term p y
  term-∙ p x y = trans (sg-cong (sgn p) (fun-∙ p x y)) (sg-∙ (sgn p) _ _)

  term-ε : ∀ p → term p ε ≈ ε
  term-ε p = trans (sg-cong (sgn p) (fun-ε p)) (sg-ε (sgn p))

  term-sg : ∀ p b x → term p (sg b x) ≈ sg b (term p x)
  term-sg p b x = trans (sg-cong (sgn p) (fun-sg p b x)) (sg-comm (sgn p) b _)

  sum-∙ : ∀ P x y → signed-sum P (x ∙ y) ≈ signed-sum P x ∙ signed-sum P y
  sum-∙ []      x y = sym (identityˡ ε)
  sum-∙ (p ∷ P) x y = trans (∙-cong (term-∙ p x y) (sum-∙ P x y))
                            (medial (term p x) (term p y) _ _)

  sum-ε : ∀ P → signed-sum P ε ≈ ε
  sum-ε []      = refl
  sum-ε (p ∷ P) = trans (∙-cong (term-ε p) (sum-ε P)) (identityˡ ε)

  sum-sg : ∀ P b x → signed-sum P (sg b x) ≈ sg b (signed-sum P x)
  sum-sg []      b x = sym (sg-ε b)
  sum-sg (p ∷ P) b x = trans (∙-cong (term-sg p b x) (sum-sg P b x)) (sym (sg-∙ b _ _))

  -- N e = Σ_c sgn c · N (c v₀)
  sum-column : ∀ P C v₀ → signed-sum P (signed-sum C v₀) ≈ column-sum V C P v₀
  sum-column P []      v₀ = sum-ε P
  sum-column P (k ∷ C) v₀ =
    trans (sum-∙ P (term k v₀) (signed-sum C v₀))
          (∙-cong (sum-sg P (sgn k) (fun k v₀)) (sum-column P C v₀))
