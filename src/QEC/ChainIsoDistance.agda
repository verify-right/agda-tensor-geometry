{-# OPTIONS --safe --without-K #-}
-- Chain isomorphism does not preserve Hamming distance (atg_11 §5; Bravyi–Hastings single-sector codes).
--
-- On F₂⁴ the rank-one operator δ_c = E₀₁ and the all-ones matrix J are square-zero (`δc²`, `J²`) and conjugate:
-- J U = U δ_c with U invertible (`intertwine`, `Ui-U`, `U-Ui`; U found by search in experiments/qec/bh_counterexample.py).
-- Both single-sector codes (logical space ker δ / im δ) have n = 4 and k = 2 (computed, not formalized), but distance 1 for δ_c (e₂ is a
-- nontrivial cycle of weight 1: `δc-cycle`, `δc-not-boundary`) and distance 2 for J (no weight-one cycle:
-- `J-no-weight-one`; e₀ + e₁ is a nontrivial cycle: `J-cycle`, `J-not-boundary`).
module QEC.ChainIsoDistance where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as B
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; map′; _×-dec_; ¬?; from-yes)
open import Data.Product.Base using (_×_; _,_)

record V4 : Set where
  constructor ⟨_,_,_,_⟩
  field c0 c1 c2 c3 : Bool
open V4

zero4 : V4
zero4 = ⟨ false , false , false , false ⟩

δc : V4 → V4
δc ⟨ x0 , x1 , x2 , x3 ⟩ = ⟨ x1 , false , false , false ⟩

J : V4 → V4
J ⟨ x0 , x1 , x2 , x3 ⟩ = ⟨ x0 xor x1 xor x2 xor x3 , x0 xor x1 xor x2 xor x3 , x0 xor x1 xor x2 xor x3 , x0 xor x1 xor x2 xor x3 ⟩

U : V4 → V4
U ⟨ x0 , x1 , x2 , x3 ⟩ = ⟨ x0 , x0 xor x3 , x0 xor x2 , x0 xor x1 xor x2 xor x3 ⟩

Ui : V4 → V4
Ui ⟨ x0 , x1 , x2 , x3 ⟩ = ⟨ x0 , x0 xor x1 xor x2 xor x3 , x0 xor x2 , x0 xor x1 ⟩

-- An equation between maps on F₂⁴ holds if it holds at the sixteen vectors.
private
  _≟_ : DecidableEquality V4
  ⟨ a , b , c , d ⟩ ≟ ⟨ a′ , b′ , c′ , d′ ⟩ = map′
    (λ { (refl , refl , refl , refl) → refl }) (λ { refl → refl , refl , refl , refl })
    (a B.≟ a′ ×-dec b B.≟ b′ ×-dec c B.≟ c′ ×-dec d B.≟ d′)

  allBool? : {P : Bool → Set} → (∀ b → Dec (P b)) → Dec (∀ b → P b)
  allBool? P? = map′ (λ { (f , t) → λ { false → f ; true → t } }) (λ h → h false , h true) (P? false ×-dec P? true)

  all? : {P : V4 → Set} → (∀ x → Dec (P x)) → Dec (∀ x → P x)
  all? P? = map′ (λ h → λ { ⟨ a , b , c , d ⟩ → h a b c d }) (λ h a b c d → h ⟨ a , b , c , d ⟩)
    (allBool? λ a → allBool? λ b → allBool? λ c → allBool? λ d → P? ⟨ a , b , c , d ⟩)

δc² : ∀ x → δc (δc x) ≡ zero4
δc² = from-yes (all? λ x → δc (δc x) ≟ zero4)

J² : ∀ x → J (J x) ≡ zero4
J² = from-yes (all? λ x → J (J x) ≟ zero4)

intertwine : ∀ x → J (U x) ≡ U (δc x)
intertwine = from-yes (all? λ x → J (U x) ≟ U (δc x))

Ui-U : ∀ x → Ui (U x) ≡ x
Ui-U = from-yes (all? λ x → Ui (U x) ≟ x)

U-Ui : ∀ x → U (Ui x) ≡ x
U-Ui = from-yes (all? λ x → U (Ui x) ≟ x)

-- δ_c has a nontrivial cycle of weight one.
δc-cycle : δc ⟨ false , false , true , false ⟩ ≡ zero4
δc-cycle = refl

δc-not-boundary : ∀ y → ¬ (δc y ≡ ⟨ false , false , true , false ⟩)
δc-not-boundary ⟨ a , b , c , d ⟩ ()

-- J: weight-one vectors are not cycles, and e₀ + e₁ is a nontrivial cycle.
J-no-weight-one : ¬ (J ⟨ true , false , false , false ⟩ ≡ zero4) × ¬ (J ⟨ false , true , false , false ⟩ ≡ zero4)
                × ¬ (J ⟨ false , false , true , false ⟩ ≡ zero4) × ¬ (J ⟨ false , false , false , true ⟩ ≡ zero4)
J-no-weight-one = (λ ()) , (λ ()) , (λ ()) , (λ ())

J-cycle : J ⟨ true , true , false , false ⟩ ≡ zero4
J-cycle = refl

J-not-boundary : ∀ y → ¬ (J y ≡ ⟨ true , true , false , false ⟩)
J-not-boundary = from-yes (all? λ y → ¬? (J y ≟ ⟨ true , true , false , false ⟩))
