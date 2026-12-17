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
-- A₁,…,A_n ⊆ X, the subspace complex C^{−s} = ⊕_{|U|=s} ∩_{i∈U} A_i uses the same signs
-- (`supported`). In degree 0, `bottom` and `hit` show that the image of C^{−1} → C⁰ is
-- exactly ∑ A_i (with `singletons-within`), so H⁰ = X / ∑ A_i.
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

-- Arrangement complexes: chains whose value at U lies in ∩_{i∈U} A_i for subgroups A_i.
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Level using (_⊔_) renaming (suc to lsuc)

record Subgroup p : Set (c ⊔ ℓ ⊔ lsuc p) where
  field
    member : A → Set p
    ε-closed : member ε
    ∙-closed : ∀ {x y} → member x → member y → member (x ∙ y)
    ⁻¹-closed : ∀ {x} → member x → member (x ⁻¹)
    resp : ∀ {x y} → x ≈ y → member x → member y
open Subgroup public

-- ∂ maps S-valued chains to S-valued chains.
closed : ∀ {p n} (S : Subgroup p) (f : Chain n) → (∀ U → member S (f U)) → ∀ V → member S (∂ f V)
closed {n = zero} S f m [] = ε-closed S
closed {n = suc n} S f m (false ∷ V) = ∙-closed S (m (true ∷ V)) (closed S (λ W → f (false ∷ W)) (λ W → m (false ∷ W)) V)
closed {n = suc n} S f m (true ∷ V) = ⁻¹-closed S (closed S (λ W → f (true ∷ W)) (λ W → m (true ∷ W)) V)

-- x lies in ∩_{i∈U} A_i.
Within : ∀ {p n} → (Fin n → Subgroup p) → Vec Bool n → A → Set p
Within {n = n} As U x = ∀ i → lookup U i ≡ true → member (As i) x

-- The boundary of an arrangement chain is an arrangement chain: C^{−s} → C^{−(s−1)}.
supported : ∀ {p n} (As : Fin n → Subgroup p) (f : Chain n) → (∀ U → Within As U (f U)) →
  ∀ V → Within As V (∂ f V)
supported {n = zero} As f m [] ()
supported {n = suc n} As f m (false ∷ V) zero ()
supported {n = suc n} As f m (false ∷ V) (suc i) e =
  ∙-closed (As (suc i)) (m (true ∷ V) (suc i) e)
    (supported (λ j → As (suc j)) (λ W → f (false ∷ W)) (λ W j → m (false ∷ W) (suc j)) V i e)
supported {n = suc n} As f m (true ∷ V) zero _ =
  ⁻¹-closed (As zero) (closed (As zero) (λ W → f (true ∷ W)) (λ W → m (true ∷ W) zero _≡_.refl) V)
supported {n = suc n} As f m (true ∷ V) (suc i) e =
  ⁻¹-closed (As (suc i)) (supported (λ j → As (suc j)) (λ W → f (true ∷ W)) (λ W j → m (true ∷ W) (suc j)) V i e)

-- Degree 0. The boundary C^{−1} → C⁰ evaluated at the empty set is the plain sum of the
-- singleton values, so its image is ∑ A_i and H⁰ = X / ∑ A_i.
open import Data.Vec.Base using (replicate)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)

none : ∀ {n} → Vec Bool n
none = replicate _ false

single : ∀ {n} → Fin n → Vec Bool n
single zero = true ∷ none
single (suc i) = false ∷ single i

Σ : ∀ {n} → (Fin n → A) → A
Σ {zero} a = ε
Σ {suc n} a = a zero ∙ Σ (λ i → a (suc i))

bottom : ∀ {n} (f : Chain n) → ∂ f none ≈ Σ (λ i → f (single i))
bottom {zero} f = refl
bottom {suc n} f = ∙-congˡ (bottom (λ W → f (false ∷ W)))

-- Every element of ∑ A_i is a boundary at the empty set: place a i at {i} and ε elsewhere.
isNone : ∀ {n} → Vec Bool n → Bool
isNone [] = true
isNone (false ∷ V) = isNone V
isNone (true ∷ V) = false

isNone-none : ∀ n → isNone (none {n}) ≡ true
isNone-none zero = _≡_.refl
isNone-none (suc n) = isNone-none n

singletons : ∀ {n} → (Fin n → A) → Chain n
singletons {zero} a V = ε
singletons {suc n} a (true ∷ V) = if isNone V then a zero else ε
singletons {suc n} a (false ∷ V) = singletons (λ i → a (suc i)) V

private
  if-true : ∀ {b} {x y : A} → b ≡ true → (if b then x else y) ≈ x
  if-true _≡_.refl = refl

singletons-single : ∀ {n} (a : Fin n → A) i → singletons a (single i) ≈ a i
singletons-single {suc n} a zero = if-true (isNone-none n)
singletons-single {suc n} a (suc i) = singletons-single (λ j → a (suc j)) i

Σ-cong : ∀ {n} {x y : Fin n → A} → (∀ i → x i ≈ y i) → Σ x ≈ Σ y
Σ-cong {zero} e = refl
Σ-cong {suc n} e = ∙-cong (e zero) (Σ-cong (λ i → e (suc i)))

hit : ∀ {n} (a : Fin n → A) → ∂ (singletons a) none ≈ Σ a
hit a = trans (bottom (singletons a)) (Σ-cong (singletons-single a))

none-lookup : ∀ {n} (V : Vec Bool n) i → isNone V ≡ true → lookup V i ≡ true → ⊥
none-lookup (false ∷ V) zero _ ()
none-lookup (false ∷ V) (suc i) n e = none-lookup V i n e
none-lookup (true ∷ V) _ () _

-- With a i ∈ A_i, this chain is an arrangement chain.
singletons-within : ∀ {p n} (As : Fin n → Subgroup p) (a : Fin n → A) → (∀ i → member (As i) (a i)) →
  ∀ U → Within As U (singletons a U)
singletons-within {n = suc n} As a m (true ∷ V) zero _ with isNone V
... | true = m zero
... | false = ε-closed (As zero)
singletons-within {n = suc n} As a m (true ∷ V) (suc i) e with isNone V in eq
... | true = ⊥-elim (none-lookup V i eq e)
... | false = ε-closed (As (suc i))
singletons-within {n = suc n} As a m (false ∷ V) zero ()
singletons-within {n = suc n} As a m (false ∷ V) (suc i) e =
  singletons-within (λ j → As (suc j)) (λ j → a (suc j)) (λ j → m (suc j)) V i e
