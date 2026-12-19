{-# OPTIONS --safe --without-K #-}
-- Three subgroups: the arrangement complex is exact in the middle when one of them contains the other two.
--
-- `Algebra.MayerVietoris` proves exactness for two subgroups. For three it can fail: the three lines ⟨(1,0)⟩,
-- ⟨(0,1)⟩, ⟨(1,1)⟩ in 𝔽₂² give (1,0) + (0,1) + (1,1) = 0, a degree −1 cycle, while all pairwise intersections vanish,
-- so C⁻² = 0 and nothing bounds it (computed in `checks/check_arrangement_exactness.py`: dim H⁻¹ = 1).
--
-- What rescues exactness is a containment. If A₁ ⊆ A₃ and A₂ ⊆ A₃ then every cycle bounds, with explicit witnesses:
-- for a₁ ∈ A₁, a₂ ∈ A₂, a₃ ∈ A₃ with a₁ ∙ a₂ ∙ a₃ ≈ ε, the chain
--     g = cell₁₃ (a₁⁻¹) ∙ cell₂₃ (a₂⁻¹)
-- lies in the arrangement — a₁⁻¹ ∈ A₁ ∩ A₃ and a₂⁻¹ ∈ A₂ ∩ A₃ by the containments — and its singleton values are
-- a₁, a₂ and a₃, the last because a₁⁻¹ ∙ a₂⁻¹ ≈ (a₁ ∙ a₂)⁻¹ ≈ a₃ (`middle`). A chain A₁ ⊆ A₂ ⊆ A₃ is the special
-- case, and the subgroup A₃ plays the role of the ambient cover.
--
-- The cell boundaries are computed once (`cell₁₃-values`, `cell₂₃-values`) from the recursion of
-- `Algebra.DeletionComplex.∂`; the combination uses `∂-add`, so no sign bookkeeping is repeated.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.NestedArrangement {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε; x∙y⁻¹≈ε⇒x≈y)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.DeletionComplex G using (Chain; ∂; ∂-add; Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp; Within)

-- The three singleton subsets of a three-element set.
s₁ s₂ s₃ : Vec Bool 3
s₁ = true ∷ false ∷ false ∷ []
s₂ = false ∷ true ∷ false ∷ []
s₃ = false ∷ false ∷ true ∷ []

-- Chains concentrated at {0,2} and at {1,2}.
cell₁₃ : A → Chain 3
cell₁₃ x (true ∷ false ∷ true ∷ []) = x
cell₁₃ x (true ∷ false ∷ false ∷ []) = ε
cell₁₃ x (true ∷ true ∷ c ∷ []) = ε
cell₁₃ x (false ∷ b ∷ c ∷ []) = ε

cell₂₃ : A → Chain 3
cell₂₃ x (false ∷ true ∷ true ∷ []) = x
cell₂₃ x (false ∷ true ∷ false ∷ []) = ε
cell₂₃ x (false ∷ false ∷ c ∷ []) = ε
cell₂₃ x (true ∷ b ∷ c ∷ []) = ε

private
  εε : (ε ∙ ε) ≈ ε
  εε = identityʳ ε

cell₁₃-values : ∀ x → (∂ (cell₁₃ x) s₁ ≈ (x ⁻¹)) × (∂ (cell₁₃ x) s₂ ≈ ε) × (∂ (cell₁₃ x) s₃ ≈ x)
cell₁₃-values x = left , mid , right
  where
  left : ∂ (cell₁₃ x) s₁ ≈ (x ⁻¹)
  left = ⁻¹-cong (trans (identityˡ _) (identityʳ x))
  mid : ∂ (cell₁₃ x) s₂ ≈ ε
  mid = trans (∙-congˡ (trans (⁻¹-cong εε) ε⁻¹≈ε)) εε
  right : ∂ (cell₁₃ x) s₃ ≈ x
  right = trans (∙-congˡ (trans (∙-congˡ ε⁻¹≈ε) εε)) (identityʳ x)

cell₂₃-values : ∀ x → (∂ (cell₂₃ x) s₁ ≈ ε) × (∂ (cell₂₃ x) s₂ ≈ (x ⁻¹)) × (∂ (cell₂₃ x) s₃ ≈ x)
cell₂₃-values x = left , mid , right
  where
  left : ∂ (cell₂₃ x) s₁ ≈ ε
  left = trans (⁻¹-cong (trans (identityˡ _) εε)) ε⁻¹≈ε
  mid : ∂ (cell₂₃ x) s₂ ≈ (x ⁻¹)
  mid = trans (identityˡ _) (⁻¹-cong (identityʳ x))
  right : ∂ (cell₂₃ x) s₃ ≈ x
  right = trans (identityˡ _) (trans (∙-congˡ ε⁻¹≈ε) (identityʳ x))

module _ {p} (As : Fin 3 → Subgroup p)
  (A₁⊆A₃ : ∀ {x} → member (As zero) x → member (As (suc (suc zero))) x)
  (A₂⊆A₃ : ∀ {x} → member (As (suc zero)) x → member (As (suc (suc zero))) x) where

  -- Every degree −1 cycle bounds.
  middle : ∀ {a₁ a₂ a₃} → member (As zero) a₁ → member (As (suc zero)) a₂ → member (As (suc (suc zero))) a₃ →
    (a₁ ∙ (a₂ ∙ a₃)) ≈ ε →
    Σ (Chain 3) λ g → (∀ U → Within As U (g U))
                    × ((∂ g s₁ ≈ a₁) × (∂ g s₂ ≈ a₂) × (∂ g s₃ ≈ a₃))
  middle {a₁} {a₂} {a₃} m₁ m₂ m₃ cyc = g , supported , boundary₁ , boundary₂ , boundary₃
    where
    g : Chain 3
    g V = cell₁₃ (a₁ ⁻¹) V ∙ cell₂₃ (a₂ ⁻¹) V

    supported : ∀ U → Within As U (g U)
    supported (true ∷ false ∷ true ∷ []) zero _ = resp (As zero) (sym (identityʳ _)) (⁻¹-closed (As zero) m₁)
    supported (true ∷ false ∷ true ∷ []) (suc (suc zero)) _ =
      resp (As (suc (suc zero))) (sym (identityʳ _)) (A₁⊆A₃ (⁻¹-closed (As zero) m₁))
    supported (false ∷ true ∷ true ∷ []) (suc zero) _ =
      resp (As (suc zero)) (sym (identityˡ _)) (⁻¹-closed (As (suc zero)) m₂)
    supported (false ∷ true ∷ true ∷ []) (suc (suc zero)) _ =
      resp (As (suc (suc zero))) (sym (identityˡ _)) (A₂⊆A₃ (⁻¹-closed (As (suc zero)) m₂))
    supported (true ∷ true ∷ true ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))
    supported (true ∷ true ∷ false ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))
    supported (true ∷ false ∷ false ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))
    supported (false ∷ true ∷ false ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))
    supported (false ∷ false ∷ true ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))
    supported (false ∷ false ∷ false ∷ []) i _ = resp (As i) (sym εε) (ε-closed (As i))

    split : ∀ V → ∂ g V ≈ (∂ (cell₁₃ (a₁ ⁻¹)) V ∙ ∂ (cell₂₃ (a₂ ⁻¹)) V)
    split = ∂-add (cell₁₃ (a₁ ⁻¹)) (cell₂₃ (a₂ ⁻¹))

    boundary₁ : ∂ g s₁ ≈ a₁
    boundary₁ = trans (split s₁)
      (trans (∙-cong (let (l , _ , _) = cell₁₃-values (a₁ ⁻¹) in l) (let (l , _ , _) = cell₂₃-values (a₂ ⁻¹) in l))
      (trans (identityʳ _) (⁻¹-involutive a₁)))

    boundary₂ : ∂ g s₂ ≈ a₂
    boundary₂ = trans (split s₂)
      (trans (∙-cong (let (_ , m , _) = cell₁₃-values (a₁ ⁻¹) in m) (let (_ , m , _) = cell₂₃-values (a₂ ⁻¹) in m))
      (trans (identityˡ _) (⁻¹-involutive a₂)))

    boundary₃ : ∂ g s₃ ≈ a₃
    boundary₃ = trans (split s₃)
      (trans (∙-cong (let (_ , _ , r) = cell₁₃-values (a₁ ⁻¹) in r) (let (_ , _ , r) = cell₂₃-values (a₂ ⁻¹) in r))
      (trans (⁻¹-∙-comm a₁ a₂) (trans (⁻¹-cong (sym recover)) (⁻¹-involutive a₃))))
      where
      -- a₁ ∙ a₂ ≈ a₃⁻¹ from the cycle condition
      recover : (a₃ ⁻¹) ≈ (a₁ ∙ a₂)
      recover = sym (x∙y⁻¹≈ε⇒x≈y (a₁ ∙ a₂) (a₃ ⁻¹)
        (trans (∙-congˡ (⁻¹-involutive a₃)) (trans (assoc a₁ a₂ a₃) cyc)))
