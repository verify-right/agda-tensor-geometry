{-# OPTIONS --safe --without-K #-}
-- Regressions for Arithmetic.EuclideanSlope.
--   * H = diag(1,4): the sublattice ℤe₁ (D = 1, rank 1) violates 1² ≥ 4¹, so the lattice is unstable.
--   * H = [[2,1],[1,2]] (det 3): the listed saturated sublattices are the zero lattice, ℤ(1,0), ℤ(0,1), ℤ(1,-1),
--     ℤ(1,1) (D = vᵀHv = 2, 2, 2, 6) and ℤ². The list is not the full family (rank-1 saturated sublattices are
--     infinite in number); semistability is checked over this finite family only, by `semistable-dec`.
--     The full statement D(ℤv)² ≥ 3 for every primitive v holds since vᵀHv ≥ 2 for v ≠ 0, which is not formalised.
module Arithmetic.EuclideanSlopeExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Integer.Base using (+_)
open import Relation.Nullary.Decidable using (Dec; yes; no; ⌊_⌋)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EuclideanSlope

------------------------------------------------------------------------
-- diag(1,4): unstable

data Axis : Set where e₁ e₂ : Axis

axis-D : Axis → ℕ
axis-D e₁ = 1
axis-D e₂ = 4

axis-rank : Axis → ℕ
axis-rank _ = 1

-- 4¹ ≤ 1² fails.
e₁-destabilises : Semistability.Semistable 2 4 axis-rank axis-D → ⊥
e₁-destabilises ss with ss e₁
... | s≤s ()

------------------------------------------------------------------------
-- [[2,1],[1,2]]: semistable over the listed sublattices

data Sub : Set where
  zero′ v₁₀ v₀₁ v₁₋₁ v₁₁ full : Sub

rk : Sub → ℕ
rk zero′ = 0
rk full = 2
rk _ = 1

cv : Sub → ℕ
cv zero′ = 1
cv v₁₁ = 6
cv full = 3
cv _ = 2

enum : List Sub
enum = zero′ ∷ v₁₀ ∷ v₀₁ ∷ v₁₋₁ ∷ v₁₁ ∷ full ∷ []

complete : ∀ F → F ∈ enum
complete zero′ = here refl
complete v₁₀ = there (here refl)
complete v₀₁ = there (there (here refl))
complete v₁₋₁ = there (there (there (here refl)))
complete v₁₁ = there (there (there (there (here refl))))
complete full = there (there (there (there (there (here refl)))))

decided : ⌊ Semistability.semistable-dec 2 3 rk cv enum complete ⌋ ≡ true
decided = refl

------------------------------------------------------------------------
-- Total preorder and seesaw on concrete slopes

-- (1, 2) and (2, 3): 3¹ ≤ 2² so (1,2) ≤ₛ (2,3).
s₁ s₂ : Slope
s₁ = slope 1 2 (s≤s z≤n) (s≤s z≤n)
s₂ = slope 2 3 (s≤s z≤n) (s≤s z≤n)

s₁≤s₂ : s₁ ≤ₛ s₂
s₁≤s₂ = s≤s (s≤s (s≤s z≤n))

between : (s₁ ≤ₛ (s₁ ⊕ s₂)) × ((s₁ ⊕ s₂) ≤ₛ s₂)
between = seesaw-left {s₁} {s₂} s₁≤s₂ , seesaw-right {s₁} {s₂} s₁≤s₂

------------------------------------------------------------------------
-- Tensor degree: [2] ⊗ [3] has covolume² 2¹ · 3¹ = 6

G₂ G₃ : GramData 1
G₂ = record { H = λ _ _ → + 2 ; covol² = 2 ; covol²-pos = s≤s z≤n ; det-eq = refl }
G₃ = record { H = λ _ _ → + 3 ; covol² = 3 ; covol²-pos = s≤s z≤n ; det-eq = refl }

tensor-covol : GramData.covol² (tensor G₂ G₃) ≡ 6
tensor-covol = refl
