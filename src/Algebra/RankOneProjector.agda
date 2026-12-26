{-# OPTIONS --safe --without-K #-}

-- Rank-one maps κ_v(x) = ⟨v,x⟩ v attached to a symmetric bilinear form.
--
-- Setting: M is a module over a commutative ring R, and ⟨_,_⟩ : M → M → R
-- is symmetric and R-bilinear.  The rank-one map of a vector v is
--
--     κ_v(x) = ⟨v,x⟩ · v.
--
-- Results (all integral, no division):
--   * κ_v is additive and R-homogeneous;
--   * κ_v(x) lies in the span of v;
--   * κ_v ∘ κ_u = ⟨v,u⟩ ⟨u,·⟩ v, i.e. κ_v(κ_u x) = (⟨v,u⟩⟨u,x⟩) v;
--   * κ_v ∘ κ_v = ⟨v,v⟩ κ_v; if ⟨v,v⟩ = c then κ_v² = c κ_v;
--   * if c has an inverse s then s·κ_v is idempotent (a projector onto span v).
--
-- Application: for column antisymmetrizers κ_t on Specht-type modules with
-- ⟨v_t,v_t⟩ = (a!)^k, κ_t² = (a!)^k κ_t.  See Chen–Yuan, arXiv:2611.28474v2,
-- rectangular submodule argument (the form and the vectors v_t are supplied
-- by the client).

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (Module)

module Algebra.RankOneProjector
  {r ℓr m ℓm} {R : CommutativeRing r ℓr} (M : Module R m ℓm) where

open import Level using (_⊔_)
open import Data.Product.Base using (∃; _,_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open CommutativeRing R renaming (Carrier to S)
open Module M renaming (Carrierᴹ to V)

-- Symmetric R-bilinear form on M; only linearity in the second argument is
-- stored, the first follows from symmetry.
record SymmetricForm : Set (r ⊔ ℓr ⊔ m ⊔ ℓm) where
  field
    ⟨_,_⟩      : V → V → S
    cong₂      : ∀ {x y y'} → y ≈ᴹ y' → ⟨ x , y ⟩ ≈ ⟨ x , y' ⟩
    symmetric  : ∀ x y → ⟨ x , y ⟩ ≈ ⟨ y , x ⟩
    add₂       : ∀ x y z → ⟨ x , y +ᴹ z ⟩ ≈ ⟨ x , y ⟩ + ⟨ x , z ⟩
    scale₂     : ∀ x s y → ⟨ x , s *ₗ y ⟩ ≈ s * ⟨ x , y ⟩

module _ (B : SymmetricForm) where
  open SymmetricForm B
  open SetoidReasoning ≈ᴹ-setoid


  -- κ_v(x) = ⟨v,x⟩ v
  κ : V → V → V
  κ v x = ⟨ v , x ⟩ *ₗ v

  κ-cong : ∀ v {x y} → x ≈ᴹ y → κ v x ≈ᴹ κ v y
  κ-cong v x≈y = *ₗ-congʳ (cong₂ x≈y)

  κ-add : ∀ v x y → κ v (x +ᴹ y) ≈ᴹ κ v x +ᴹ κ v y
  κ-add v x y = begin
    ⟨ v , x +ᴹ y ⟩ *ₗ v                 ≈⟨ *ₗ-congʳ (add₂ v x y) ⟩
    (⟨ v , x ⟩ + ⟨ v , y ⟩) *ₗ v        ≈⟨ *ₗ-distribʳ v _ _ ⟩
    ⟨ v , x ⟩ *ₗ v +ᴹ ⟨ v , y ⟩ *ₗ v    ∎

  κ-scale : ∀ v s x → κ v (s *ₗ x) ≈ᴹ s *ₗ κ v x
  κ-scale v s x = begin
    ⟨ v , s *ₗ x ⟩ *ₗ v      ≈⟨ *ₗ-congʳ (scale₂ v s x) ⟩
    (s * ⟨ v , x ⟩) *ₗ v     ≈⟨ *ₗ-assoc s _ v ⟩
    s *ₗ (⟨ v , x ⟩ *ₗ v)    ∎

  -- the image of κ_v lies in the span of v
  κ-span : ∀ v x → ∃ λ s → κ v x ≈ᴹ s *ₗ v
  κ-span v x = ⟨ v , x ⟩ , ≈ᴹ-refl

  -- composition law κ_v ∘ κ_u = ⟨v,u⟩ ⟨u,·⟩ v
  κ-compose : ∀ v u x → κ v (κ u x) ≈ᴹ (⟨ v , u ⟩ * ⟨ u , x ⟩) *ₗ v
  κ-compose v u x = begin
    ⟨ v , ⟨ u , x ⟩ *ₗ u ⟩ *ₗ v          ≈⟨ *ₗ-congʳ (scale₂ v _ u) ⟩
    (⟨ u , x ⟩ * ⟨ v , u ⟩) *ₗ v          ≈⟨ *ₗ-congʳ (*-comm _ _) ⟩
    (⟨ v , u ⟩ * ⟨ u , x ⟩) *ₗ v          ∎

  -- κ_v ∘ κ_v = ⟨v,v⟩ κ_v
  κ-square : ∀ v x → κ v (κ v x) ≈ᴹ ⟨ v , v ⟩ *ₗ κ v x
  κ-square v x = begin
    κ v (κ v x)                      ≈⟨ κ-compose v v x ⟩
    (⟨ v , v ⟩ * ⟨ v , x ⟩) *ₗ v     ≈⟨ *ₗ-assoc _ _ v ⟩
    ⟨ v , v ⟩ *ₗ κ v x               ∎

  -- Specialization: ⟨v,v⟩ = c gives κ_v² = c κ_v.
  κ-square-norm : ∀ {v c} → ⟨ v , v ⟩ ≈ c → ∀ x → κ v (κ v x) ≈ᴹ c *ₗ κ v x
  κ-square-norm {v} eq x = begin
    κ v (κ v x)       ≈⟨ κ-square v x ⟩
    ⟨ v , v ⟩ *ₗ κ v x ≈⟨ *ₗ-congʳ eq ⟩
    _ *ₗ κ v x        ∎

  -- Normalized projector s·κ_v, where s·c = 1.
  π : S → V → V → V
  π s v x = s *ₗ κ v x

  π-idempotent : ∀ {v c s} → ⟨ v , v ⟩ ≈ c → s * c ≈ 1# →
                 ∀ x → π s v (π s v x) ≈ᴹ π s v x
  π-idempotent {v} {c} {s} eq inv x = begin
    s *ₗ κ v (s *ₗ κ v x)      ≈⟨ *ₗ-congˡ (κ-scale v s _) ⟩
    s *ₗ (s *ₗ κ v (κ v x))    ≈⟨ *ₗ-congˡ (*ₗ-congˡ (κ-square-norm eq x)) ⟩
    s *ₗ (s *ₗ (c *ₗ κ v x))   ≈⟨ *ₗ-congˡ (≈ᴹ-sym (*ₗ-assoc s c _)) ⟩
    s *ₗ ((s * c) *ₗ κ v x)    ≈⟨ *ₗ-congˡ (*ₗ-congʳ inv) ⟩
    s *ₗ (1# *ₗ κ v x)         ≈⟨ *ₗ-congˡ (*ₗ-identityˡ _) ⟩
    s *ₗ κ v x                 ∎
