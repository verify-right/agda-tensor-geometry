{-# OPTIONS --safe --without-K #-}
-- Partition functions of networks: sums over chord labellings.
--
-- A network has m chords, each labelled by an element of Fin q, and parties whose tests read the labels.
-- Its tensor is the partition function Z = Σ_{c : Vec (Fin q) m} Π_v test_v c, over a commutative semiring
-- (0–1 weights count the labellings that pass all tests). Two laws are proved here, over any commutative
-- semiring:
--   * `glue`      the sum over m + n chords is the iterated sum over the first m and the last n chords;
--   * `exchange`  if a group of parties and its internal chords is replaced by another group with the same
--                 tensor on the shared (boundary) chords, the partition function does not change.
-- The second law is the finite core of the exchange of sub-networks; gluing along shared chords is
-- contraction of the shared indices. Plane embeddings, circuit encodings and crossing gadgets are not treated.
-- Source: abc-lean `New/Seed/Uncrossing/Network.lean` (head comment, `IsNetwork.exists_exchange`).
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
module Tensor.NetworkPartition {c ℓ} (R : CommutativeSemiring c ℓ) (q : ℕ) where

open import Data.Nat.Base using (zero; suc) renaming (_+_ to _⊕_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open CommutativeSemiring R renaming (Carrier to A)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Relation.Binary.Reasoning.Setoid setoid

Assign : ℕ → Set
Assign m = Vec (Fin q) m

-- Sum over all labellings of m chords.
sumA : ∀ m → (Assign m → A) → A
sumA zero f = f []
sumA (suc m) f = sum (λ d → sumA m (λ v → f (d ∷ v)))

sumA-cong : ∀ m {f g : Assign m → A} → (∀ v → f v ≈ g v) → sumA m f ≈ sumA m g
sumA-cong zero e = e []
sumA-cong (suc m) e = sum-cong-≋ (λ d → sumA-cong m (λ v → e (d ∷ v)))

-- Scalars come out of the sum.
sumA-scale : ∀ m x (f : Assign m → A) → sumA m (λ v → x * f v) ≈ x * sumA m f
sumA-scale zero x f = refl
sumA-scale (suc m) x f = trans (sum-cong-≋ (λ d → sumA-scale m x (λ v → f (d ∷ v)))) (sym (*-distribˡ-sum x (λ d → sumA m (λ v → f (d ∷ v)))))

-- Gluing: split the chords into the first m and the last n.
glue : ∀ m n (f : Assign (m ⊕ n) → A) → sumA (m ⊕ n) f ≈ sumA m (λ a → sumA n (λ b → f (a ++ b)))
glue zero n f = refl
glue (suc m) n f = sum-cong-≋ (λ d → glue m n (λ v → f (d ∷ v)))

-- Exchange. The chords are `a` (boundary, m of them) and `b` (internal to the replaced group, n of them).
-- The group contributes `t a b`, the remaining parties `u a`.
Z : ∀ m n → (Assign m → Assign n → A) → (Assign m → A) → A
Z m n t u = sumA m (λ a → sumA n (t a) * u a)

-- A replacement with the same tensor on the boundary leaves the partition function unchanged.
exchange : ∀ m n n′ (t : Assign m → Assign n → A) (t′ : Assign m → Assign n′ → A) (u : Assign m → A) →
  (∀ a → sumA n (t a) ≈ sumA n′ (t′ a)) → Z m n t u ≈ Z m n′ t′ u
exchange m n n′ t t′ u same = sumA-cong m (λ a → *-congʳ (same a))

-- The grouped form is the full partition function: if f (a ++ b) = t a b · u a, then Σ f = Z.
Z-full : ∀ m n (t : Assign m → Assign n → A) (u : Assign m → A) (f : Assign (m ⊕ n) → A) →
  (∀ a b → f (a ++ b) ≈ t a b * u a) → sumA (m ⊕ n) f ≈ Z m n t u
Z-full m n t u f e = trans (glue m n f) (sumA-cong m (λ a →
  trans (sumA-cong n (λ b → e a b))
  (trans (sumA-cong n (λ b → *-comm (t a b) (u a)))
  (trans (sumA-scale n (u a) (t a)) (*-comm (u a) (sumA n (t a)))))))
