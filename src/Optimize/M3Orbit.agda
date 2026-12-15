{-# OPTIONS --safe --without-K #-}
-- Orbit objective on M₃ (the three lines of F₂²).
-- Φ(x) = dist A x + dist B x + dist C x is submodular (a sum of the submodular functions
-- `dist a`) and invariant under permutations of the lines. Φ 0 = Φ T = 3 and Φ ℓ = 0 + 2 + 2 = 4
-- on each line, so the minimizers are exactly 0 and the plane T. The canonical extremal
-- minimizers are T (greatest) and 0 (least); both are invariant under the line permutations.
module Optimize.M3Orbit where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Lattice.M3Example
open import Lattice.Valued L using (dist)
open import Lattice.Submodular L using (Submod; Submod-+; dist-submod)
open import Optimize.Extremal L

Φ : M3 → ℕ
Φ x = (dist dimension A x + dist dimension B x) + dist dimension C x

Φ-sub : Submod Φ
Φ-sub = Submod-+ {λ x → dist dimension A x + dist dimension B x} {dist dimension C}
          (Submod-+ {dist dimension A} {dist dimension B} (dist-submod dimension A) (dist-submod dimension B))
          (dist-submod dimension C)

Φ-values : (Φ O ≡ 3) × (Φ A ≡ 4) × (Φ T ≡ 3)
Φ-values = refl , refl , refl

cover : ∀ y → y ∈ (O ∷ A ∷ B ∷ C ∷ T ∷ [])
cover O = here refl
cover A = there (here refl)
cover B = there (there (here refl))
cover C = there (there (there (here refl)))
cover T = there (there (there (there (here refl))))

result : Extremal Φ (cong Φ) Φ-sub
result = extremal Φ (cong Φ) Φ-sub O (A ∷ B ∷ C ∷ T ∷ []) cover

greatest-is-T : Extremal.greatest result ≡ T
greatest-is-T = refl

least-is-O : Extremal.least result ≡ O
least-is-O = refl

minimum-is-3 : Extremal.minimum result ≡ 3
minimum-is-3 = refl
