{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Definition 3.1 (add).
-- https://hexagonmath.org/pdf/2612.04265v1#page=9
-- At positive width, normalization turns the additive penalty for
-- a binary choice into a factor of two. This concerns entrywise sums.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.NormalizedSum {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where
open import Data.List.Base using (length; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Tensor.Finite K using (Tensor)
open import Tensor.Zero K using (test; IsZero)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
private module S = CommutativeSemiring K

module Binary {arity} (P : Normalized arity) where
  open Normalized P
  open Laws P anti

  Step : Set _
  Step = ∀ {d ds} → length (d ∷ ds) E.≡ arity → ∀ (A B : Tensor (d ∷ ds)) u →
    price A ≤ u → price B ≤ u → price (λ i → A i S.+ B i) ≤ (u + u)

  NonzeroStep : Set _
  NonzeroStep = ∀ {d ds} → length (d ∷ ds) E.≡ arity → ∀ (A B : Tensor (d ∷ ds)) u →
    ¬ IsZero A → ¬ IsZero B → ¬ IsZero (λ i → A i S.+ B i) →
    price A ≤ u → price B ≤ u → price (λ i → A i S.+ B i) ≤ (u + u)

  complete : (∀ a → Dec (a S.≈ S.0#)) → NonzeroStep → Step
  complete dec add h A B u a b = go (test dec A) (test dec B) (test dec C)
    where
    C : Tensor _
    C i = A i S.+ B i
    pos : 0# ≤ u
    pos = chain (nonnegative ref chain A h) a
    twice : u ≤ (u + u)
    twice = chain (ref (sym (+-identityʳ u))) (mono (ref refl) pos)
    go : Dec (IsZero A) → Dec (IsZero B) → Dec (IsZero C) → price C ≤ (u + u)
    go _ _ (yes z) = chain (ref (price-zero C h z)) (chain pos twice)
    go (yes z) _ (no _) = chain (ref (congruent {T = C} {B} h
      (λ i → S.trans (S.+-cong (z i) S.refl) (S.+-identityˡ _)))) (chain b twice)
    go (no _) (yes z) (no _) = chain (ref (congruent {T = C} {A} h
      (λ i → S.trans (S.+-cong S.refl (z i)) (S.+-identityʳ _)))) (chain a twice)
    go (no x) (no y) (no z) = add h A B u x y z a b
