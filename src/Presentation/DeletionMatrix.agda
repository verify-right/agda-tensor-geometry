{-# OPTIONS --safe --without-K #-}
-- The deletion boundary as a signed incidence matrix on subsets.
--
-- Index set: subsets U ⊆ {0,…,m−1} as indicator vectors. `D` is defined by the block recursion that splits off the
-- first index (sets without it, sets with it):
--   D₀ = (0),    D_{m+1} = [[ D_m , I ], [ 0 , −D_m ]].
-- `apply D c` is the matrix–vector product over all subsets (`sumV`). `apply-∂`: it equals the boundary
-- `Algebra.DeletionComplex.∂` of the additive group of R, so ∂ has this explicit matrix; `apply-apply`: D·D acts as 0.
-- Coefficients R are any commutative ring; for chains with values in Rⁿ apply D coordinatewise.
open import Algebra.Bundles using (CommutativeRing)
module Presentation.DeletionMatrix {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -0#≈0#)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Algebra.WordSum using (IsWordSum; module PairLaws)
import Algebra.DeletionComplex +-abelianGroup as DC
open import Relation.Binary.Reasoning.Setoid setoid

Subset : ℕ → Set
Subset m = Vec Bool m

-- Sum over all subsets.
sumV : ∀ {m} → (Subset m → Carrier) → Carrier
sumV {zero} g = g []
sumV {suc m} g = sumV (λ W → g (false ∷ W)) + sumV (λ W → g (true ∷ W))

-- The laws of `sumV`, from `Algebra.WordSum` with the letters false and true.
sumV-isWordSum : IsWordSum setoid [] _∷_ (λ _ f → f false + f true) (λ m → sumV {m})
sumV-isWordSum = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

module SumV = PairLaws +-commutativeMonoid (λ _ → false) (λ _ → true) sumV-isWordSum

sumV-cong : ∀ {m} {g h : Subset m → Carrier} → (∀ W → g W ≈ h W) → sumV g ≈ sumV h
sumV-cong {m} = SumV.cong m

sumV-0 : ∀ {m} → sumV {m} (λ _ → 0#) ≈ 0#
sumV-0 {m} = SumV.vanishes m (λ _ → refl)

sumV-neg : ∀ {m} (g : Subset m → Carrier) → sumV (λ W → - g W) ≈ - sumV g
sumV-neg {m} g = sym (SumV.linear -_ -‿cong (λ a b → sym (-‿+-comm a b)) m g)
  where open import Algebra.Properties.AbelianGroup +-abelianGroup using () renaming (⁻¹-∙-comm to -‿+-comm)

-- Identity and the incidence matrix.
δ : ∀ {m} → Subset m → Subset m → Carrier
δ [] [] = 1#
δ (false ∷ V) (false ∷ W) = δ V W
δ (false ∷ V) (true ∷ W) = 0#
δ (true ∷ V) (false ∷ W) = 0#
δ (true ∷ V) (true ∷ W) = δ V W

D : ∀ {m} → Subset m → Subset m → Carrier
D [] [] = 0#
D (false ∷ V) (false ∷ W) = D V W
D (false ∷ V) (true ∷ W) = δ V W
D (true ∷ V) (false ∷ W) = 0#
D (true ∷ V) (true ∷ W) = - D V W

apply : ∀ {m} → (Subset m → Subset m → Carrier) → (Subset m → Carrier) → Subset m → Carrier
apply M c V = sumV (λ W → M V W * c W)

private
  sum-0· : ∀ {m} (c : Subset m → Carrier) → sumV (λ W → 0# * c W) ≈ 0#
  sum-0· {m} c = trans (sumV-cong {m} (λ W → zeroˡ (c W))) (sumV-0 {m})

δ-apply : ∀ {m} (c : Subset m → Carrier) V → apply δ c V ≈ c V
δ-apply c [] = *-identityˡ (c [])
δ-apply {suc m} c (false ∷ V) = trans (+-cong (δ-apply (λ W → c (false ∷ W)) V) (sum-0· {m} (λ W → c (true ∷ W)))) (+-identityʳ _)
δ-apply {suc m} c (true ∷ V) = trans (+-cong (sum-0· {m} (λ W → c (false ∷ W))) (δ-apply (λ W → c (true ∷ W)) V)) (+-identityˡ _)

apply-∂ : ∀ {m} (c : Subset m → Carrier) V → apply D c V ≈ DC.∂ c V
apply-∂ c [] = zeroˡ (c [])
apply-∂ c (false ∷ V) = trans (+-comm _ _)
  (+-cong (δ-apply (λ W → c (true ∷ W)) V) (apply-∂ (λ W → c (false ∷ W)) V))
apply-∂ {suc m} c (true ∷ V) = trans (+-cong (sum-0· {m} (λ W → c (false ∷ W))) (trans (sumV-cong {m} (λ W → sym (-‿distribˡ-* (D V W) (c (true ∷ W))))) (sumV-neg {m} (λ W → D V W * c (true ∷ W)))))
  (trans (+-identityˡ _) (-‿cong (apply-∂ (λ W → c (true ∷ W)) V)))

apply-apply : ∀ {m} (c : Subset m → Carrier) V → apply D (apply D c) V ≈ 0#
apply-apply {m} c V = trans (sumV-cong {m} (λ W → *-congˡ (apply-∂ c W))) (trans (apply-∂ (DC.∂ c) V) (DC.square-zero c V))

-- Right multiplication by the identity, and D·D = 0 entrywise.
δ-applyʳ : ∀ {m} (g : Subset m → Carrier) W → sumV (λ X → g X * δ X W) ≈ g W
δ-applyʳ g [] = *-identityʳ (g [])
δ-applyʳ {suc m} g (false ∷ W) = trans (+-cong (δ-applyʳ (λ X → g (false ∷ X)) W) (trans (sumV-cong {m} (λ X → zeroʳ (g (true ∷ X)))) (sumV-0 {m}))) (+-identityʳ _)
δ-applyʳ {suc m} g (true ∷ W) = trans (+-cong (trans (sumV-cong {m} (λ X → zeroʳ (g (false ∷ X)))) (sumV-0 {m})) (δ-applyʳ (λ X → g (true ∷ X)) W)) (+-identityˡ _)

DD : ∀ {m} (U W : Subset m) → sumV (λ V → D U V * D V W) ≈ 0#
DD {m} U W = trans (sumV-cong {m} (λ V → *-congˡ (sym (δ-applyʳ (D V) W)))) (apply-apply (λ X → δ X W) U)

-- Support: δ W V = 0 and D W V = 0 when i ∈ W, i ∉ V.
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (lookup)
import Relation.Binary.PropositionalEquality as P

δ-sup : ∀ {m} (W V : Subset m) i → lookup W i P.≡ true → lookup V i P.≡ false → δ W V ≈ 0#
δ-sup (true ∷ W) (false ∷ V) fz _ _ = refl
δ-sup (false ∷ W) (false ∷ V) (fs i) a b = δ-sup W V i a b
δ-sup (false ∷ W) (true ∷ V) (fs i) a b = refl
δ-sup (true ∷ W) (false ∷ V) (fs i) a b = refl
δ-sup (true ∷ W) (true ∷ V) (fs i) a b = δ-sup W V i a b

D-sup : ∀ {m} (W V : Subset m) i → lookup W i P.≡ true → lookup V i P.≡ false → D W V ≈ 0#
D-sup (true ∷ W) (false ∷ V) fz _ _ = refl
D-sup (false ∷ W) (false ∷ V) (fs i) a b = D-sup W V i a b
D-sup (false ∷ W) (true ∷ V) (fs i) a b = δ-sup W V i a b
D-sup (true ∷ W) (false ∷ V) (fs i) a b = refl
D-sup (true ∷ W) (true ∷ V) (fs i) a b = trans (-‿cong (D-sup W V i a b)) -0#≈0#
