{-# OPTIONS --safe --without-K #-}
-- Composition of affine maps x ↦ (a ⊗ x) ⊕ b, in any setting with two associative operations where ⊗
-- distributes over ⊕ from the left.
--
-- A pair (a, b) stands for the map x ↦ (a ⊗ x) ⊕ b. Running (a, b) first and (a′, b′) second gives
--     x ↦ (a′ ⊗ ((a ⊗ x) ⊕ b)) ⊕ b′ = ((a′ ⊗ a) ⊗ x) ⊕ ((a′ ⊗ b) ⊕ b′),
-- so the pairs compose by `(a , b) ∙ (a′ , b′) = (a′ ⊗ a , (a′ ⊗ b) ⊕ b′)` (`_∙_`), and `∙-assoc` holds using only
-- associativity of ⊗ and of ⊕ and left distributivity. No units, no commutativity, no inverses, no absorbing
-- element — which matters, because one of the two instances below has no unit for ⊕.
--
-- Two laws of `Algebra.ResourceComposition` are this one law:
--   * error and Lipschitz constant: ⊗ = _*_, ⊕ = _+_ on ℕ, pair (lip, err). Composition is
--     (lip g * lip f, lip g * err f + err g) — exactly the stated err and lip laws.
--   * retention and peak memory: ⊗ = _+_, ⊕ = _⊔_ on ℕ, pair (retain, peak), composed in the opposite order.
--     Composition is (retain f + retain g, peak f ⊔ (retain f + peak g)) — exactly the stated peak law. Here ⊕ = _⊔_
--     has unit 0 but ⊗ = _+_ does not absorb it, so this pair is a semigroup and not a monoid; associativity is all
--     that is available and all that is used.
-- The second is the max-plus (tropical) reading of peak memory: amplification becomes addition and accumulation
-- becomes maximum. Stating the shared law directly avoids building a tropical semiring and a matrix algebra over it
-- to recover one identity.
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
module Algebra.AffineComposition
  {a} {A : Set a} (_⊗_ _⊕_ : A → A → A)
  (⊗-assoc : ∀ x y z → ((x ⊗ y) ⊗ z) ≡ (x ⊗ (y ⊗ z)))
  (⊕-assoc : ∀ x y z → ((x ⊕ y) ⊕ z) ≡ (x ⊕ (y ⊕ z)))
  (⊗-distribˡ-⊕ : ∀ x y z → (x ⊗ (y ⊕ z)) ≡ ((x ⊗ y) ⊕ (x ⊗ z)))
  where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

Aff : Set a
Aff = A × A

-- Apply the affine map.
apply : Aff → A → A
apply (c , d) x = (c ⊗ x) ⊕ d

infixl 6 _∙_
_∙_ : Aff → Aff → Aff
(c , d) ∙ (c′ , d′) = (c′ ⊗ c) , ((c′ ⊗ d) ⊕ d′)

-- Composition of pairs is composition of the maps they denote.
apply-∙ : ∀ f g x → apply (f ∙ g) x ≡ apply g (apply f x)
apply-∙ (c , d) (c′ , d′) x =
  trans (cong (_⊕ ((c′ ⊗ d) ⊕ d′)) (⊗-assoc c′ c x))
    (trans (sym (⊕-assoc (c′ ⊗ (c ⊗ x)) (c′ ⊗ d) d′))
           (cong (_⊕ d′) (sym (⊗-distribˡ-⊕ c′ (c ⊗ x) d))))

∙-assoc : ∀ f g h → ((f ∙ g) ∙ h) ≡ (f ∙ (g ∙ h))
∙-assoc (c , d) (c′ , d′) (c″ , d″) = cong₂ _,_ first second
  where
  first : (c″ ⊗ (c′ ⊗ c)) ≡ ((c″ ⊗ c′) ⊗ c)
  first = sym (⊗-assoc c″ c′ c)
  second : ((c″ ⊗ ((c′ ⊗ d) ⊕ d′)) ⊕ d″) ≡ (((c″ ⊗ c′) ⊗ d) ⊕ ((c″ ⊗ d′) ⊕ d″))
  second = trans (cong (_⊕ d″) (⊗-distribˡ-⊕ c″ (c′ ⊗ d) d′))
             (trans (⊕-assoc (c″ ⊗ (c′ ⊗ d)) (c″ ⊗ d′) d″)
                    (cong (_⊕ ((c″ ⊗ d′) ⊕ d″)) (sym (⊗-assoc c″ c′ d))))
