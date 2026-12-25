{-# OPTIONS --safe --without-K #-}
-- Wires an abstract preflat into `Arithmetic.TrianglePrice.Prices` (Eto v4, Lemma A.5).
-- The bridge `emb` sends concrete tensors over a semiring R into the abstract tensor world.
-- Hypotheses (all stated, none derived here): `dec` (zero is decidable), `emb-restr`, `label-⟨⟩`,
-- `group` (Grouping L, needs the multi-site diagonal identity) and `Arch` (carrier fact).
-- Output: δ ∙ δ ≤ L 1 with δ = F⟨2⟩ and L w = F(emb (triangle (w+1))). No preflat existence is claimed.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Arithmetic.Preflat

module Arithmetic.PreflatTriangleWiring
  (M : CommutativeMonoid _ _) (let open CommutativeMonoid M)
  (_≤v_ : Carrier → Carrier → Set)
  (isPO : IsPartialOrder _≈_ _≤v_)
  (∙-mono : ∀ {x y u v} → x ≤v y → u ≤v v → (x ∙ u) ≤v (y ∙ v))
  (cancelˡ : ∀ {x y z} → x ∙ y ≈ x ∙ z → y ≈ z)
  (W : TensorWorld) (let open TensorWorld W)
  (Place Hom Pt : Set)
  (_∘ʰ_ : Place → Hom → Place) (push∗ : Hom → T → T)
  (wirePlace : Pt → Pt → Place) (wireT : Pt → Pt → T)
  (len : Pt → Pt → Carrier)
  (P : Over.Preflat M _≤v_ isPO ∙-mono cancelˡ W Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len)
  (y : Place)
  {r s} (R : CommutativeSemiring r s)
  where

open IsPartialOrder isPO renaming (refl to ≤-refl; trans to ≤-trans; reflexive to ≤-reflexive)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.TriangleSelection R using (triangle; label; three)
import Arithmetic.LinearOverhead M _≤v_ ≤-reflexive ≤-trans ∙-mono as LO
import Arithmetic.TrianglePrice M _≤v_ ≤-reflexive ≤-trans ∙-mono as TP
import Arithmetic.PreflatAdapters M _≤v_ isPO ∙-mono cancelˡ W Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len P y as A
open Over.Preflat P using (F)

module Triangle
  (dec : ∀ t → IsZero t ⊎ ¬ IsZero t)
  (emb : ∀ {m} → Tensor (three m) → T)
  (emb-restr : ∀ {m n} {X : Tensor (three m)} {U : Tensor (three n)} → Restricts X U → emb U ≲ emb X)
  (label-⟨⟩ : ∀ m → ⟨ m ⟩ ≲ emb (label m))
  (Arch : LO.Archimedean)
  (group : LO.Grouping (λ w → F y (emb (triangle (suc w))))) where

  L : ℕ → Carrier
  L w = F y (emb (triangle (suc w)))

  δ : Carrier
  δ = F y ⟨ 2 ⟩

  triangle-bound : (δ ∙ δ) ≤v L 1
  triangle-bound = TP.Prices.triangle-bound R Arch δ L group (A.nonneg-all dec _)
    (λ X → F y (emb X)) (λ r → A.restriction dec (emb-restr r))
    (A.Shared.shared (λ m → emb (label m)) label-⟨⟩) (λ w → ≤-refl)
