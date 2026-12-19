{-# OPTIONS --safe --without-K #-}
-- Mayer–Vietoris for two subgroups, as exactness of the two-element arrangement complex.
--
-- For subgroups A₁, A₂ of an abelian group the deletion complex of `Algebra.DeletionComplex` on a two-element
-- arrangement is
--     A₁ ∩ A₂ —→ A₁ ⊕ A₂ —→ A₁ + A₂ → 0,
-- the degree −2, −1 and 0 pieces being the values of a chain at {0,1}, at the two singletons, and at ∅.
-- `Algebra.DeletionComplex.bottom`, `hit` and `singletons-within` already identify the image in degree 0 as the
-- sum A₁ + A₂. This module supplies the other two spots, with `cell x` the chain concentrated at {0,1}:
--     `cell-left`, `cell-right`   its singleton values are x⁻¹ and x;
--     `composite-zero`            those two values multiply to ε, so the composite of the two maps is zero;
--     `middle`                    conversely, a pair (a₁ ∈ A₁, a₂ ∈ A₂) with a₁ ∙ a₂ ≈ ε comes from an element of
--                                 A₁ ∩ A₂, namely a₂ itself, which lies in A₁ because a₂ ≈ a₁⁻¹;
--     `injective`                 if both singleton values of `cell x` vanish then x ≈ ε.
-- So the sequence is exact at every spot, and the only group-theoretic content is that an element of A₂ that is the
-- inverse of an element of A₁ lies in both. Equivalently: (A₁ + A₂)/A₂ ≅ A₁/(A₁ ∩ A₂), the second isomorphism
-- theorem (Weibel, *An Introduction to Homological Algebra*, §1.3 for the Mayer–Vietoris form).
--
-- No finiteness, no dimension count and no choice: the statement is about elements and their witnesses. The
-- dimension form dim(A₁ + A₂) + dim(A₁ ∩ A₂) = dim A₁ + dim A₂ is `LinearAlgebra.RankSubmodular` in
-- agda-linear-algebra, over a finite field; it is a different statement about the same sequence.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.MayerVietoris {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Algebra.DeletionComplex G using (Chain; ∂; Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp)

-- The chain concentrated at {0,1}.
cell : A → Chain 2
cell x (true ∷ true ∷ []) = x
cell x _ = ε

-- Its two singleton values.
cell-left : ∀ x → ∂ (cell x) (true ∷ false ∷ []) ≈ (x ⁻¹)
cell-left x = ⁻¹-cong (identityʳ x)

cell-right : ∀ x → ∂ (cell x) (false ∷ true ∷ []) ≈ x
cell-right x = trans (∙-congˡ (⁻¹-cong (refl {ε}))) (trans (∙-congˡ ε⁻¹≈ε) (identityʳ x))
  where
  open import Algebra.Properties.Group group using (ε⁻¹≈ε)

-- The composite A₁ ∩ A₂ → A₁ ⊕ A₂ → A₁ + A₂ is zero.
composite-zero : ∀ x → (∂ (cell x) (true ∷ false ∷ []) ∙ ∂ (cell x) (false ∷ true ∷ [])) ≈ ε
composite-zero x = trans (∙-cong (cell-left x) (cell-right x)) (inverseˡ x)

-- The first map is injective: a cell with vanishing singleton values is zero.
injective : ∀ x → ∂ (cell x) (false ∷ true ∷ []) ≈ ε → x ≈ ε
injective x e = trans (sym (cell-right x)) e

module _ {p} (A₁ A₂ : Subgroup p) where

  -- Exactness in the middle: a pair that dies in the sum comes from the intersection.
  middle : ∀ {a₁ a₂} → member A₁ a₁ → member A₂ a₂ → (a₁ ∙ a₂) ≈ ε →
    Σ A λ x → (member A₁ x × member A₂ x)
            × ((∂ (cell x) (true ∷ false ∷ []) ≈ a₁) × (∂ (cell x) (false ∷ true ∷ []) ≈ a₂))
  middle {a₁} {a₂} m₁ m₂ e = a₂ , (in₁ , m₂) , left , cell-right a₂
    where
    a₂≈a₁⁻¹ : a₂ ≈ (a₁ ⁻¹)
    a₂≈a₁⁻¹ = trans (sym (identityˡ a₂)) (trans (∙-congʳ (sym (inverseˡ a₁)))
      (trans (assoc (a₁ ⁻¹) a₁ a₂) (trans (∙-congˡ e) (identityʳ (a₁ ⁻¹)))))
    in₁ : member A₁ a₂
    in₁ = resp A₁ (sym a₂≈a₁⁻¹) (⁻¹-closed A₁ m₁)
    left : ∂ (cell a₂) (true ∷ false ∷ []) ≈ a₁
    left = trans (cell-left a₂) (trans (⁻¹-cong a₂≈a₁⁻¹) (⁻¹-involutive a₁))
