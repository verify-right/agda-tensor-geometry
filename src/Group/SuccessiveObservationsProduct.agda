{-# OPTIONS --safe --without-K #-}
-- Successive observations with a product codomain. For homomorphisms f : G → H and g : G → K of finite groups, the
-- pairing ⟨f,g⟩ : G → H × K into the direct product has image of size
--     |im ⟨f,g⟩| = |im f| · |g (ker f)|.
-- Iterating this with F = ⟨g₁,…,g_{i−1}⟩ : G → H₁ × … × H_{i−1} and g = g_i gives |im ⟨g₁,…,g_n⟩| = Π_i |g_i (ker ⟨g₁,…,g_{i−1}⟩)|,
-- where ker ⟨g₁,…,g_{i−1}⟩ is the intersection of the kernels g_j⁻¹(ε), j < i.
-- Both sides are sums over the finite product setoid (`Group.FiniteProduct`); the proof reduces them to the iterated sums
-- of `Group.SuccessiveObservations.Observe.successive`.
module Group.SuccessiveObservationsProduct where

open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Bool.Base using (Bool; if_then_else_; _∧_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Product.Relation.Binary.Pointwise.NonDependent using (×-setoid)
import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Probability.Finite using (Finite)
import Algebra.Construct.DirectProduct as DirectProduct
open import Group.FiniteProduct using (_⊗_; sum-⊗)
open import Group.SuccessiveObservations using (module Observe; module Exists)

module Pairing {ℓG ℓH ℓK}
  (G : Group 0ℓ ℓG) (H : Group 0ℓ ℓH) (K : Group 0ℓ ℓK)
  (FG : Finite (Group.setoid G)) (FH : Finite (Group.setoid H)) (FK : Finite (Group.setoid K))
  (f : Group.Carrier G → Group.Carrier H)
  (f-cong : ∀ {x y} → Group._≈_ G x y → Group._≈_ H (f x) (f y))
  (f-hom : ∀ x y → Group._≈_ H (f (Group._∙_ G x y)) (Group._∙_ H (f x) (f y)))
  (g : Group.Carrier G → Group.Carrier K)
  (g-cong : ∀ {x y} → Group._≈_ G x y → Group._≈_ K (g x) (g y))
  (g-hom : ∀ x y → Group._≈_ K (g (Group._∙_ G x y)) (Group._∙_ K (g x) (g y))) where

  open Observe G H K FG FH FK f f-cong f-hom g g-cong g-hom using (|im-f|; |g-ker-f|; |im-fg|; successive) public
  open Exists (Group.setoid G) FG using (ex)

  private
    FHK = FH ⊗ FK
    module FHK = Finite FHK
    ind : Bool → ℕ
    ind b = if b then 1 else 0

  -- The size of the image of ⟨f,g⟩ : G → H × K, counted over the product setoid.
  |im-⟨f,g⟩| : ℕ
  |im-⟨f,g⟩| = FHK.sum (λ hk → ind (ex (λ x → Relation.Nullary.Decidable.does (FHK._≟_ (f x , g x) hk))))

  pairing-successive : |im-⟨f,g⟩| ≡ |im-f| * |g-ker-f|
  pairing-successive = trans (sum-⊗ FH FK _) successive

  -- ⟨f,g⟩ is a homomorphism into the direct product, so the theorem can be applied again with ⟨f,g⟩ in place of f.
  private module HK = Group (DirectProduct.group H K)

  pair-cong : ∀ {x y} → Group._≈_ G x y → (f x , g x) HK.≈ (f y , g y)
  pair-cong e = f-cong e , g-cong e

  pair-hom : ∀ x y → (f (Group._∙_ G x y) , g (Group._∙_ G x y)) HK.≈ ((f x , g x) HK.∙ (f y , g y))
  pair-hom x y = f-hom x y , g-hom x y
