{-# OPTIONS --safe --without-K #-}
-- Contracting homotopy for chains supported on the subsets of a nonempty index set S (report Thm 3.6, one
-- coordinate): this is the arrangement Aᵢ = G for i ∈ S and Aᵢ = 0 otherwise, seen through its chains.
--   `Supp S g`: g(U) = 0 whenever U contains an index outside S (recursive form);
--   `hS S g`: insert the first index of S: for S = true ∷ S′ it is `TopMemberContraction.h`, for S = false ∷ S′ it
--   recurses on the tail (the leading index is not in S, so chains vanish on sets containing it).
--   `homotopy`: for nonempty S and supported g, ∂(hS g) ∙ hS(∂ g) = g. The inserted index is the least element of S,
--   so no sign appears.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.BooleanContraction {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Data.Empty using (⊥)
import Data.Unit as U
import Algebra.TopMemberContraction G as T

Supp : ∀ {n} → Vec Bool n → Chain n → Set ℓ
Supp [] g = ⊤
Supp (true ∷ S) g = Supp S (λ W → g (false ∷ W)) × Supp S (λ W → g (true ∷ W))
Supp (false ∷ S) g = (∀ V → g (true ∷ V) ≈ ε) × Supp S (λ W → g (false ∷ W))

Nonempty : ∀ {n} → Vec Bool n → Set
Nonempty [] = ⊥
Nonempty (true ∷ S) = U.⊤
Nonempty (false ∷ S) = Nonempty S

hS : ∀ {n} → Vec Bool n → Chain n → Chain n
hS [] g = g
hS (true ∷ S) g = T.h g
hS (false ∷ S) g (true ∷ V) = ε
hS (false ∷ S) g (false ∷ V) = hS S (λ W → g (false ∷ W)) V

hS-cong : ∀ {n} (S : Vec Bool n) {f g : Chain n} → f ≋ g → hS S f ≋ hS S g
hS-cong [] e = e
hS-cong (true ∷ S) e (true ∷ V) = e (false ∷ V)
hS-cong (true ∷ S) e (false ∷ V) = refl
hS-cong (false ∷ S) e (true ∷ V) = refl
hS-cong (false ∷ S) e (false ∷ V) = hS-cong S (λ W → e (false ∷ W)) V

homotopy : ∀ {n} (S : Vec Bool n) → Nonempty S → ∀ g → Supp S g → ∀ U → ∂ (hS S g) U ∙ hS S (∂ g) U ≈ g U
homotopy (true ∷ S) _ g _ U = T.homotopy g U
homotopy (false ∷ S) ne g (g-t , g-f) (true ∷ V) =
  trans (∙-congʳ (trans (⁻¹-cong (∂-zero V)) ε⁻¹≈ε)) (trans (identityˡ ε) (sym (g-t V)))
homotopy (false ∷ S) ne g (g-t , g-f) (false ∷ V) =
  trans (∙-cong (identityˡ _) (hS-cong S (λ W → trans (∙-congʳ (g-t W)) (identityˡ _)) V))
        (homotopy S ne (λ W → g (false ∷ W)) g-f V)
