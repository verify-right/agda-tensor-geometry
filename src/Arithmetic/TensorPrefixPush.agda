{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Definition 3.2 (push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=9
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorPrefixPush {c e} (R : CommutativeSemiring c e) where
open CommutativeSemiring R hiding (zero)
open import Arithmetic.UnitPrefix R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (length; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Nullary.Negation using (¬_)
import Relation.Binary.PropositionalEquality as E

-- Each fresh fibre has empty product 1, each old fibre has one leg.
-- In these coordinates the entry equation uniquely determines the push.
unique : ∀ k {ds} (T : Tensor ds) (U : Tensor (unitPrefix k ds)) →
  (∀ i → U (insert k i) ≈ T i) → U ≈ᵗ extend k T
unique k T U eq j = trans (reflexive (E.cong U (E.sym (insert-drop k j)))) (eq (drop k j))

-- Place the original legs by precomposing with the prefix injection.
pull : ∀ k ds {p} {P : Set p} → (Fin (length (unitPrefix k ds)) → P) → Fin (length ds) → P
pull zero ds y = y
pull (suc k) ds y = pull k ds (λ j → y (F.suc j))

module Prices {p a b} {P : Set p} {C : Set a} (_~_ : C → C → Set b)
  (ref : ∀ x → x ~ x) (chain : ∀ {x y z} → x ~ y → y ~ z → x ~ z)
  (price : ∀ {ds} → (Fin (length ds) → P) → Tensor ds → C)
  (push-one : ∀ {ds} (T : Tensor ds) i → ¬ (T i ≈ 0#) →
    (y : Fin (suc (length ds)) → P) → (U : Tensor (1 ∷ ds)) →
    (∀ j → U (F.zero , j) ≈ T j) → price y U ~ price (λ j → y (F.suc j)) T) where

  prefix-price : ∀ k {ds} (T : Tensor ds) i → ¬ (T i ≈ 0#) →
    (y : Fin (length (unitPrefix k ds)) → P) →
    price y (extend k T) ~ price (pull k ds y) T
  prefix-price zero T i nz y = ref _
  prefix-price (suc k) T i nz y = chain
    (push-one (extend k T) (insert k i) (extend-preserves-nonzero k T i nz)
      y (extend (suc k) T) (λ j → refl))
    (prefix-price k T i nz (λ j → y (F.suc j)))
