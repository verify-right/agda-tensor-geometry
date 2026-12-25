{-# OPTIONS --safe --without-K #-}
-- Ordered abelian groups with a nonnegative cone, and the natural-number action.
--
-- An `OrderedAbGroup` is an abelian group (A, +, 0, −) up to an equivalence ≈ together with a
-- predicate P ("nonnegative") that respects ≈, contains 0, is closed under +, and satisfies
-- P x ∧ P (−x) ⇒ x ≈ 0.  No multiplication, order decidability or division is assumed.
-- The log-cone order (Arithmetic.PrimeVec) uses only the action k·c = c + … + c (k ∈ ℕ) of
-- this structure, so it applies to ℚ, to the radical fields K and to the fraction type
-- `Arithmetic.CroftonPrice.Frac K E` alike (see Arithmetic.FracOrderedGroup).
--
-- Derived here: the ℕ-action `nsc`, its additivity in both arguments, nonnegativity, and
-- the cancellation  P c ∧ (k+1)·c ≈ 0 ⇒ c ≈ 0  (a nonnegative element has no torsion).
module Arithmetic.OrderedAbGroup where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (0ℓ)
import Relation.Binary.PropositionalEquality as PE

record OrderedAbGroup : Set₁ where
  field
    abGroup : AbelianGroup 0ℓ 0ℓ
  open AbelianGroup abGroup public
  field
    P : Carrier → Set
    P-cong : ∀ {x y} → x ≈ y → P x → P y
    P-0 : P ε
    P-+ : ∀ {x y} → P x → P y → P (x ∙ y)
    P-antisym : ∀ {x} → P x → P (x ⁻¹) → x ≈ ε

module Laws (G : OrderedAbGroup) where
  open OrderedAbGroup G
  open import Algebra.Properties.AbelianGroup abGroup using (inverseʳ-unique; ε⁻¹≈ε)
  open import Algebra.Solver.CommutativeMonoid commutativeMonoid
  open import Relation.Binary.Reasoning.Setoid setoid

  infix 8 _·_
  -- k · c
  _·_ : ℕ → Carrier → Carrier
  zero · c = ε
  suc k · c = c ∙ (k · c)

  ·-ℕ-cong : ∀ {k l : ℕ} → k PE.≡ l → ∀ c → k · c ≈ l · c
  ·-ℕ-cong PE.refl c = refl

  ·-cong : ∀ k {a b} → a ≈ b → k · a ≈ k · b
  ·-cong zero h = refl
  ·-cong (suc k) h = ∙-cong h (·-cong k h)

  ·-ε : ∀ k → k · ε ≈ ε
  ·-ε zero = refl
  ·-ε (suc k) = trans (∙-cong refl (·-ε k)) (identityʳ ε)

  ·-+ : ∀ (k l : ℕ) c → (k +ℕ l) · c ≈ (k · c) ∙ (l · c)
  ·-+ zero l c = sym (identityˡ _)
  ·-+ (suc k) l c = trans (∙-cong refl (·-+ k l c)) (sym (assoc c (k · c) (l · c)))

  ·-∙ : ∀ (k : ℕ) a b → k · (a ∙ b) ≈ (k · a) ∙ (k · b)
  ·-∙ zero a b = sym (identityˡ ε)
  ·-∙ (suc k) a b = begin
    (a ∙ b) ∙ k · (a ∙ b)           ≈⟨ ∙-cong refl (·-∙ k a b) ⟩
    (a ∙ b) ∙ (k · a ∙ k · b)       ≈⟨ rearr a b (k · a) (k · b) ⟩
    (a ∙ k · a) ∙ (b ∙ k · b)       ∎
    where
    rearr : ∀ w x y z → (w ∙ x) ∙ (y ∙ z) ≈ (w ∙ y) ∙ (x ∙ z)
    rearr = solve 4 (λ w x y z → (w ⊕ x) ⊕ (y ⊕ z) ⊜ (w ⊕ y) ⊕ (x ⊕ z)) refl

  -- k · (l · c) = (k·l) · c
  ·-* : ∀ (k l : ℕ) c → k · (l · c) ≈ (k ℕ.* l) · c
  ·-* zero l c = refl
  ·-* (suc k) l c = trans (∙-cong refl (·-* k l c)) (sym (·-+ l (k ℕ.* l) c))

  -- (w x)(y z) = (w y)(x z)
  rearr : ∀ w x y z → (w ∙ x) ∙ (y ∙ z) ≈ (w ∙ y) ∙ (x ∙ z)
  rearr = solve 4 (λ w x y z → (w ⊕ x) ⊕ (y ⊕ z) ⊜ (w ⊕ y) ⊕ (x ⊕ z)) refl

  swap3 : ∀ x y z → (x ∙ y) ∙ z ≈ (x ∙ z) ∙ y
  swap3 = solve 3 (λ x y z → (x ⊕ y) ⊕ z ⊜ (x ⊕ z) ⊕ y) refl

  ·-P : ∀ k {c} → P c → P (k · c)
  ·-P zero pc = P-0
  ·-P (suc k) pc = P-+ pc (·-P k pc)

  -- two nonnegative elements with sum 0 vanish
  both-zero : ∀ {a b} → P a → P b → a ∙ b ≈ ε → a ≈ ε × b ≈ ε
  both-zero {a} {b} pa pb h = ha , trans b≈a⁻¹ (trans (⁻¹-cong ha) ε⁻¹≈ε)
    where
    b≈a⁻¹ : b ≈ a ⁻¹
    b≈a⁻¹ = inverseʳ-unique a b h
    ha : a ≈ ε
    ha = P-antisym pa (P-cong b≈a⁻¹ pb)

  -- a nonnegative element has no torsion
  ·-vanish : ∀ k {c} → P c → suc k · c ≈ ε → c ≈ ε
  ·-vanish k pc h = proj₁ (both-zero pc (·-P k pc) h)
