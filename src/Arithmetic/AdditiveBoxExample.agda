{-# OPTIONS --safe --without-K #-}
-- Words of length 2 over Fin 3: the sum over all 9 words of the indicator of σ₀ = [1,2] is 1
-- (by evaluation, and by `box-single` since the indicator vanishes off σ₀), and the additive map
-- x ↦ x + x commutes with the word sum (`box-add`).
module Arithmetic.AdditiveBoxExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
import Data.Integer.Base
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing; neg-distrib-+)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Vec.Properties using (≡-dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Matrix.Determinant +-*-commutativeRing using (box)
open import Arithmetic.AdditiveBox +-*-commutativeRing

σ₀ : Vec (Fin 3) 2
σ₀ = suc zero ∷ suc (suc zero) ∷ []

val : ∀ {A : Set} → Dec A → ℤ
val (yes _) = + 1
val (no _) = + 0

val-no : ∀ {A : Set} (d : Dec A) → ¬ A → val d ≡ + 0
val-no (yes a) na = Data.Empty.⊥-elim (na a)
  where import Data.Empty
val-no (no _) _ = refl

ind : Vec (Fin 3) 2 → ℤ
ind σ = val (≡-dec _≟_ σ σ₀)

total : box {m = 3} {d = 2} ind ≡ + 1
total = refl

total′ : box {m = 3} {d = 2} ind ≡ ind σ₀
total′ = refl

single : box {m = 3} {d = 2} ind ≡ ind σ₀
single = box-single {m = 3} {d = 2} ind σ₀ (λ σ ne → val-no (≡-dec _≟_ σ σ₀) ne)

-- Negation is additive: -(Σ_σ ind σ) = Σ_σ -(ind σ).
open Additive +-*-commutativeRing (λ x → Data.Integer.Base.- x) refl neg-distrib-+ using (box-add)

negated : Data.Integer.Base.- (box {m = 3} {d = 2} ind) ≡ box {m = 3} {d = 2} (λ σ → Data.Integer.Base.- (ind σ))
negated = box-add {m = 3} {d = 2} ind
