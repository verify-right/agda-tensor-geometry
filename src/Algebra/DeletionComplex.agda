{-# OPTIONS --safe --without-K #-}
-- The signed deletion complex on subsets of an n-element set, with coefficients in an
-- abelian group G, and its square-zero law.
--
-- A chain assigns an element of G to each subset U ⊆ {0,…,n−1}, encoded by its indicator
-- vector. The boundary sends U to ∑_{i∈U} (−1)^{#{j∈U : j<i}} (U ∖ {i}); dually
--   (∂c)(V) = ∑_{i∉V} (−1)^{#{j∈V : j<i}} c(V ∪ {i}).
-- Splitting off the first coordinate gives the recursion used as the definition:
--   (∂c)(false ∷ V) = c(true ∷ V) + ∂(c(false ∷ −))(V)      (delete the first element, sign +1)
--   (∂c)(true ∷ V)  = −∂(c(true ∷ −))(V)                    (the first element precedes the rest)
-- `square-zero`: ∂∂c = 0, by induction: on true ∷ V it is ∂∂ of a smaller chain; on false ∷ V the
-- two copies of ∂(c(true ∷ −)) cancel. This is the cone (Koszul) form of the simplicial identity
-- d² = 0 (Weibel, *An Introduction to Homological Algebra*, §1.1 and §4.5). For an arrangement
-- A₁,…,A_n ⊆ X, the subspace complex C^{−s} = ⊕_{|U|=s} ∩_{i∈U} A_i uses the same signs.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.DeletionComplex {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.Reasoning.Setoid setoid

Chain : ℕ → Set c
Chain n = Vec Bool n → A

_≋_ : ∀ {n} → Chain n → Chain n → Set ℓ
f ≋ g = ∀ V → f V ≈ g V

∂ : ∀ {n} → Chain n → Chain n
∂ {zero} f [] = ε
∂ {suc n} f (false ∷ V) = f (true ∷ V) ∙ ∂ (λ W → f (false ∷ W)) V
∂ {suc n} f (true ∷ V) = ∂ (λ W → f (true ∷ W)) V ⁻¹

-- ∂ is a homomorphism of abelian groups and respects pointwise equality.
∂-cong : ∀ {n} {f g : Chain n} → f ≋ g → ∂ f ≋ ∂ g
∂-cong {zero} e [] = refl
∂-cong {suc n} e (false ∷ V) = ∙-cong (e (true ∷ V)) (∂-cong (λ W → e (false ∷ W)) V)
∂-cong {suc n} e (true ∷ V) = ⁻¹-cong (∂-cong (λ W → e (true ∷ W)) V)

∂-inverse : ∀ {n} (f : Chain n) → ∂ (λ V → f V ⁻¹) ≋ (λ V → ∂ f V ⁻¹)
∂-inverse {zero} f [] = sym ε⁻¹≈ε
∂-inverse {suc n} f (false ∷ V) = begin
  f (true ∷ V) ⁻¹ ∙ ∂ (λ W → f (false ∷ W) ⁻¹) V   ≈⟨ ∙-congˡ (∂-inverse (λ W → f (false ∷ W)) V) ⟩
  f (true ∷ V) ⁻¹ ∙ ∂ (λ W → f (false ∷ W)) V ⁻¹   ≈⟨ ⁻¹-∙-comm _ _ ⟩
  (f (true ∷ V) ∙ ∂ (λ W → f (false ∷ W)) V) ⁻¹    ∎
∂-inverse {suc n} f (true ∷ V) = ⁻¹-cong (∂-inverse (λ W → f (true ∷ W)) V)

∂-zero : ∀ {n} → ∂ {n} (λ _ → ε) ≋ (λ _ → ε)
∂-zero {zero} [] = refl
∂-zero {suc n} (false ∷ V) = trans (identityˡ _) (∂-zero V)
∂-zero {suc n} (true ∷ V) = trans (⁻¹-cong (∂-zero V)) ε⁻¹≈ε

∂-add : ∀ {n} (f g : Chain n) → ∂ (λ V → f V ∙ g V) ≋ (λ V → ∂ f V ∙ ∂ g V)
∂-add {zero} f g [] = sym (identityˡ ε)
∂-add {suc n} f g (false ∷ V) = begin
  (f (true ∷ V) ∙ g (true ∷ V)) ∙ ∂ (λ W → f (false ∷ W) ∙ g (false ∷ W)) V
    ≈⟨ ∙-congˡ (∂-add (λ W → f (false ∷ W)) (λ W → g (false ∷ W)) V) ⟩
  (f (true ∷ V) ∙ g (true ∷ V)) ∙ (∂ (λ W → f (false ∷ W)) V ∙ ∂ (λ W → g (false ∷ W)) V)
    ≈⟨ interchange _ _ _ _ ⟩
  (f (true ∷ V) ∙ ∂ (λ W → f (false ∷ W)) V) ∙ (g (true ∷ V) ∙ ∂ (λ W → g (false ∷ W)) V) ∎
  where
  interchange : ∀ a b x y → (a ∙ b) ∙ (x ∙ y) ≈ (a ∙ x) ∙ (b ∙ y)
  interchange a b x y = begin
    (a ∙ b) ∙ (x ∙ y) ≈⟨ assoc a b (x ∙ y) ⟩
    a ∙ (b ∙ (x ∙ y)) ≈⟨ ∙-congˡ (sym (assoc b x y)) ⟩
    a ∙ ((b ∙ x) ∙ y) ≈⟨ ∙-congˡ (∙-congʳ (comm b x)) ⟩
    a ∙ ((x ∙ b) ∙ y) ≈⟨ ∙-congˡ (assoc x b y) ⟩
    a ∙ (x ∙ (b ∙ y)) ≈⟨ sym (assoc a x (b ∙ y)) ⟩
    (a ∙ x) ∙ (b ∙ y) ∎
∂-add {suc n} f g (true ∷ V) = begin
  ∂ (λ W → f (true ∷ W) ∙ g (true ∷ W)) V ⁻¹
    ≈⟨ ⁻¹-cong (∂-add (λ W → f (true ∷ W)) (λ W → g (true ∷ W)) V) ⟩
  (∂ (λ W → f (true ∷ W)) V ∙ ∂ (λ W → g (true ∷ W)) V) ⁻¹
    ≈⟨ sym (⁻¹-∙-comm _ _) ⟩
  ∂ (λ W → f (true ∷ W)) V ⁻¹ ∙ ∂ (λ W → g (true ∷ W)) V ⁻¹ ∎

square-zero : ∀ {n} (f : Chain n) → ∂ (∂ f) ≋ (λ _ → ε)
square-zero {zero} f [] = refl
square-zero {suc n} f (true ∷ V) = begin
  ∂ (λ W → ∂ ft W ⁻¹) V ⁻¹   ≈⟨ ⁻¹-cong (∂-inverse (∂ ft) V) ⟩
  ∂ (∂ ft) V ⁻¹ ⁻¹           ≈⟨ ⁻¹-involutive _ ⟩
  ∂ (∂ ft) V                 ≈⟨ square-zero ft V ⟩
  ε                          ∎
  where ft = λ W → f (true ∷ W)
square-zero {suc n} f (false ∷ V) = begin
  ∂ ft V ⁻¹ ∙ ∂ (λ W → f (true ∷ W) ∙ ∂ ff W) V
    ≈⟨ ∙-congˡ (∂-add ft (∂ ff) V) ⟩
  ∂ ft V ⁻¹ ∙ (∂ ft V ∙ ∂ (∂ ff) V)
    ≈⟨ sym (assoc _ _ _) ⟩
  (∂ ft V ⁻¹ ∙ ∂ ft V) ∙ ∂ (∂ ff) V
    ≈⟨ ∙-cong (inverseˡ _) (square-zero ff V) ⟩
  ε ∙ ε
    ≈⟨ identityˡ ε ⟩
  ε ∎
  where
  ft = λ W → f (true ∷ W)
  ff = λ W → f (false ∷ W)
