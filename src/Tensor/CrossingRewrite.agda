{-# OPTIONS --safe --without-K #-}
-- Rewriting a crossing in a network of wires: linearity of the partition function in a local tensor.
--
-- Four chords meet at a crossing square with corners 0,1,2,3 in cyclic order. The tensor of the crossing is a
-- function X on the four labels (x₀,x₁,x₂,x₃), and the rest of the network contributes a function W of the same
-- four labels, so that the partition function is `Z₄ X W = Σ_x X x · W x` (`Tensor.NetworkPartition.Z` with the
-- four boundary chords). Wires through the square are identity matrices on each chord:
--   crossing   δ(x₀,x₂)·δ(x₁,x₃)   (the diagonals 02 and 13),
--   smoothing  δ(x₀,x₁)·δ(x₂,x₃)   (sides 01 and 23),
--   smoothing′ δ(x₀,x₃)·δ(x₁,x₂)   (sides 03 and 12).
-- `crossing-rewrite`: if a vertex model satisfies X = α·S + β·S′ at the square, then, for every rest W,
--   Z(X, W) = α·Z(S, W) + β·Z(S′, W).
-- This is the exchange law of `Tensor.NetworkPartition` for tensors that agree after a linear combination, i.e. the
-- partition function is linear in the replaced group. Which vertex models satisfy the hypothesis is not treated:
-- the asymptotic statement for the Boolean crossing (abc-lean `PlaneNet.eventually_exists_thinCycles`) concerns
-- approximation by many thin cycles, not an exact identity.
-- The hypothesis is not automatic: for q ≥ 2 the tensors `crossing`, `smoothing` and `smoothing′` are linearly
-- independent (the labellings (0,1,0,1), (0,0,1,1), (0,1,1,0) separate them), so the identity-wire crossing is
-- not a combination of its smoothings.
-- Source: abc-lean `New/Seed/Uncrossing/{Network,ThinCycles}.lean`.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc)
module Tensor.CrossingRewrite {c ℓ} (R : CommutativeSemiring c ℓ) (q : ℕ) where

open import Data.Fin.Base using (Fin)
import Data.Fin.Base
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Nullary using (yes; no)
open CommutativeSemiring R renaming (Carrier to A)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.NetworkPartition R q
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)

-- Additivity of the sum over labellings.
sumA-+ : ∀ m (f g : Assign m → A) → sumA m (λ v → f v + g v) ≈ sumA m f + sumA m g
sumA-+ zero f g = refl
sumA-+ (suc m) f g = trans (sumF (λ d → sumA m (λ v → f (d ∷ v) + g (d ∷ v)))
  (λ d → sumA m (λ v → f (d ∷ v)) + sumA m (λ v → g (d ∷ v))) (λ d → sumA-+ m (λ v → f (d ∷ v)) (λ v → g (d ∷ v))))
  (sum-+ (λ d → sumA m (λ v → f (d ∷ v))) (λ d → sumA m (λ v → g (d ∷ v))))
  where
  sumF : ∀ (a b : Fin q → A) → (∀ d → a d ≈ b d) → sum a ≈ sum b
  sumF a b e = sum-cong-≋ e
  solveSwap : ∀ x y s t → (x + y) + (s + t) ≈ (x + s) + (y + t)
  solveSwap = interchange
  sum-+ : ∀ {n} (a b : Fin n → A) → sum (λ d → a d + b d) ≈ sum a + sum b
  sum-+ {zero} a b = sym (+-identityˡ 0#)
  sum-+ {suc n} a b = trans (+-cong refl (sum-+ (λ d → a (Data.Fin.Base.suc d)) (λ d → b (Data.Fin.Base.suc d))))
    (solveSwap (a Data.Fin.Base.zero) (b Data.Fin.Base.zero) _ _)

------------------------------------------------------------------------
-- The square

-- Labels on the four corners.
Corners : Set
Corners = Assign 4

-- Partition function with a local tensor X at the square and the rest of the network W.
Z₄ : (Corners → A) → (Corners → A) → A
Z₄ X W = sumA 4 (λ x → X x * W x)

private
  δ : Fin q → Fin q → A
  δ a b with a ≟ b
  ... | yes _ = 1#
  ... | no _ = 0#

-- Wires through the square: diagonals 02 and 13, sides 01 and 23, sides 03 and 12.
crossing smoothing smoothing′ : Corners → A
crossing (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) = δ x₀ x₂ * δ x₁ x₃
smoothing (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) = δ x₀ x₁ * δ x₂ x₃
smoothing′ (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) = δ x₀ x₃ * δ x₁ x₂

-- Z₄ is linear in the local tensor.
Z₄-+ : ∀ X Y W → Z₄ (λ x → X x + Y x) W ≈ Z₄ X W + Z₄ Y W
Z₄-+ X Y W = trans (sumA-cong 4 (λ x → distribʳ (W x) (X x) (Y x))) (sumA-+ 4 (λ x → X x * W x) (λ x → Y x * W x))

Z₄-scale : ∀ α X W → Z₄ (λ x → α * X x) W ≈ α * Z₄ X W
Z₄-scale α X W = trans (sumA-cong 4 (λ x → *-assoc α (X x) (W x))) (sumA-scale 4 α (λ x → X x * W x))

-- Crossing rewrite law: if the vertex tensor at the square is a combination of two smoothings, so is the partition
-- function, whatever the rest of the network is.
crossing-rewrite : ∀ (X S S′ : Corners → A) α β W → (∀ x → X x ≈ α * S x + β * S′ x) →
  Z₄ X W ≈ α * Z₄ S W + β * Z₄ S′ W
crossing-rewrite X S S′ α β W e =
  trans (sumA-cong 4 {λ x → X x * W x} {λ x → (α * S x + β * S′ x) * W x} (λ x → *-congʳ (e x)))
  (trans (Z₄-+ (λ x → α * S x) (λ x → β * S′ x) W) (+-cong (Z₄-scale α S W) (Z₄-scale β S′ W)))
