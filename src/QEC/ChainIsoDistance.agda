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
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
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

δc² : ∀ x → δc (δc x) ≡ zero4
δc² ⟨ false , false , false , false ⟩ = refl
δc² ⟨ false , false , false , true ⟩ = refl
δc² ⟨ false , false , true , false ⟩ = refl
δc² ⟨ false , false , true , true ⟩ = refl
δc² ⟨ false , true , false , false ⟩ = refl
δc² ⟨ false , true , false , true ⟩ = refl
δc² ⟨ false , true , true , false ⟩ = refl
δc² ⟨ false , true , true , true ⟩ = refl
δc² ⟨ true , false , false , false ⟩ = refl
δc² ⟨ true , false , false , true ⟩ = refl
δc² ⟨ true , false , true , false ⟩ = refl
δc² ⟨ true , false , true , true ⟩ = refl
δc² ⟨ true , true , false , false ⟩ = refl
δc² ⟨ true , true , false , true ⟩ = refl
δc² ⟨ true , true , true , false ⟩ = refl
δc² ⟨ true , true , true , true ⟩ = refl

J² : ∀ x → J (J x) ≡ zero4
J² ⟨ false , false , false , false ⟩ = refl
J² ⟨ false , false , false , true ⟩ = refl
J² ⟨ false , false , true , false ⟩ = refl
J² ⟨ false , false , true , true ⟩ = refl
J² ⟨ false , true , false , false ⟩ = refl
J² ⟨ false , true , false , true ⟩ = refl
J² ⟨ false , true , true , false ⟩ = refl
J² ⟨ false , true , true , true ⟩ = refl
J² ⟨ true , false , false , false ⟩ = refl
J² ⟨ true , false , false , true ⟩ = refl
J² ⟨ true , false , true , false ⟩ = refl
J² ⟨ true , false , true , true ⟩ = refl
J² ⟨ true , true , false , false ⟩ = refl
J² ⟨ true , true , false , true ⟩ = refl
J² ⟨ true , true , true , false ⟩ = refl
J² ⟨ true , true , true , true ⟩ = refl

intertwine : ∀ x → J (U x) ≡ U (δc x)
intertwine ⟨ false , false , false , false ⟩ = refl
intertwine ⟨ false , false , false , true ⟩ = refl
intertwine ⟨ false , false , true , false ⟩ = refl
intertwine ⟨ false , false , true , true ⟩ = refl
intertwine ⟨ false , true , false , false ⟩ = refl
intertwine ⟨ false , true , false , true ⟩ = refl
intertwine ⟨ false , true , true , false ⟩ = refl
intertwine ⟨ false , true , true , true ⟩ = refl
intertwine ⟨ true , false , false , false ⟩ = refl
intertwine ⟨ true , false , false , true ⟩ = refl
intertwine ⟨ true , false , true , false ⟩ = refl
intertwine ⟨ true , false , true , true ⟩ = refl
intertwine ⟨ true , true , false , false ⟩ = refl
intertwine ⟨ true , true , false , true ⟩ = refl
intertwine ⟨ true , true , true , false ⟩ = refl
intertwine ⟨ true , true , true , true ⟩ = refl

Ui-U : ∀ x → Ui (U x) ≡ x
Ui-U ⟨ false , false , false , false ⟩ = refl
Ui-U ⟨ false , false , false , true ⟩ = refl
Ui-U ⟨ false , false , true , false ⟩ = refl
Ui-U ⟨ false , false , true , true ⟩ = refl
Ui-U ⟨ false , true , false , false ⟩ = refl
Ui-U ⟨ false , true , false , true ⟩ = refl
Ui-U ⟨ false , true , true , false ⟩ = refl
Ui-U ⟨ false , true , true , true ⟩ = refl
Ui-U ⟨ true , false , false , false ⟩ = refl
Ui-U ⟨ true , false , false , true ⟩ = refl
Ui-U ⟨ true , false , true , false ⟩ = refl
Ui-U ⟨ true , false , true , true ⟩ = refl
Ui-U ⟨ true , true , false , false ⟩ = refl
Ui-U ⟨ true , true , false , true ⟩ = refl
Ui-U ⟨ true , true , true , false ⟩ = refl
Ui-U ⟨ true , true , true , true ⟩ = refl

U-Ui : ∀ x → U (Ui x) ≡ x
U-Ui ⟨ false , false , false , false ⟩ = refl
U-Ui ⟨ false , false , false , true ⟩ = refl
U-Ui ⟨ false , false , true , false ⟩ = refl
U-Ui ⟨ false , false , true , true ⟩ = refl
U-Ui ⟨ false , true , false , false ⟩ = refl
U-Ui ⟨ false , true , false , true ⟩ = refl
U-Ui ⟨ false , true , true , false ⟩ = refl
U-Ui ⟨ false , true , true , true ⟩ = refl
U-Ui ⟨ true , false , false , false ⟩ = refl
U-Ui ⟨ true , false , false , true ⟩ = refl
U-Ui ⟨ true , false , true , false ⟩ = refl
U-Ui ⟨ true , false , true , true ⟩ = refl
U-Ui ⟨ true , true , false , false ⟩ = refl
U-Ui ⟨ true , true , false , true ⟩ = refl
U-Ui ⟨ true , true , true , false ⟩ = refl
U-Ui ⟨ true , true , true , true ⟩ = refl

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
J-not-boundary ⟨ false , false , false , false ⟩ ()
J-not-boundary ⟨ false , false , false , true ⟩ ()
J-not-boundary ⟨ false , false , true , false ⟩ ()
J-not-boundary ⟨ false , false , true , true ⟩ ()
J-not-boundary ⟨ false , true , false , false ⟩ ()
J-not-boundary ⟨ false , true , false , true ⟩ ()
J-not-boundary ⟨ false , true , true , false ⟩ ()
J-not-boundary ⟨ false , true , true , true ⟩ ()
J-not-boundary ⟨ true , false , false , false ⟩ ()
J-not-boundary ⟨ true , false , false , true ⟩ ()
J-not-boundary ⟨ true , false , true , false ⟩ ()
J-not-boundary ⟨ true , false , true , true ⟩ ()
J-not-boundary ⟨ true , true , false , false ⟩ ()
J-not-boundary ⟨ true , true , false , true ⟩ ()
J-not-boundary ⟨ true , true , true , false ⟩ ()
J-not-boundary ⟨ true , true , true , true ⟩ ()
