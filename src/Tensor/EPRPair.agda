{-# OPTIONS --safe --without-K #-}
-- EPR tensors on an arbitrary pair of legs, and the symmetry of the pair.
--
-- `EPRPair k i j m` has shape (m at the legs i and j, 1 at the other k - 2 legs) and entry δ(aᵢ, aⱼ).
-- Legs are named by their position (a natural number), and the entry compares the positions' values as
-- natural numbers (`compℕ`), so the array does not depend on the order of the pair.  Only the shape
-- list is built from the pair, and `dimsPair k i j m ≡ dimsPair k j i m` is a statement about
-- `tabulate` of commuting Booleans.
--   * `restricts-pair-sym`   Restricts T (EPRPair k i j m) → Restricts T (EPRPair k j i m)
--                            (the legwise maps are unchanged: the two arrays are the same function).
--   * `EPRPair-E₁₂`, `EPRPair-E₁₃`  for k = 3 the arrays of Arithmetic.PairwiseWitness (entrywise).
-- The symmetry of Qᵢⱼ(T) = max{r : T ≥ ⟨r⟩ᵢⱼ} follows by applying `restricts-pair-sym` in both
-- directions; no leg permutation of T is used.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.EPRPair {c ℓ} (R : CommutativeSemiring c ℓ) where

private module K = CommutativeSemiring R
open CommutativeSemiring R hiding (zero; refl; sym; trans)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
import Data.Bool.Properties as B
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; tabulate)
import Data.List.Properties as L
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as ≡
open import Data.Product.Base using ()
open import Tensor.Finite R using (Tensor; Index; _≈ᵗ_)
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Arithmetic.PairwiseWitness R using (E₁₂; E₁₃)
open import Matrix.Base semiring using (I)

-- The value of the n-th coordinate as a natural number (0 beyond the last leg).
compℕ : ∀ {ds} → ℕ → Index ds → ℕ
compℕ {[]} n tt = 0
compℕ {d ∷ ds} zero (a , x) = toℕ a
compℕ {d ∷ ds} (suc n) (a , x) = compℕ {ds} n x

dimsPair : ℕ → ℕ → ℕ → ℕ → List ℕ
dimsPair k i j m = tabulate {n = k} (λ x → if (toℕ x ≡ᵇ i) ∨ (toℕ x ≡ᵇ j) then m else 1)

EPRPair : ∀ k i j m → Tensor (dimsPair k i j m)
EPRPair k i j m x = if compℕ i x ≡ᵇ compℕ j x then 1# else 0#

------------------------------------------------------------------------
-- Symmetry

≡ᵇ-comm : ∀ a b → (a ≡ᵇ b) ≡ (b ≡ᵇ a)
≡ᵇ-comm zero zero = refl
≡ᵇ-comm zero (suc b) = refl
≡ᵇ-comm (suc a) zero = refl
≡ᵇ-comm (suc a) (suc b) = ≡ᵇ-comm a b

dimsPair-sym : ∀ k i j m → dimsPair k i j m ≡ dimsPair k j i m
dimsPair-sym k i j m = L.tabulate-cong (λ x → cong (λ b → if b then m else 1) (B.∨-comm (toℕ x ≡ᵇ i) (toℕ x ≡ᵇ j)))

compℕ-cast : ∀ {ds es} (e : ds ≡ es) n (x : Index ds) → compℕ n (subst Index e x) ≡ compℕ n x
compℕ-cast refl n x = refl

-- Restriction to an array transports along an equality of shapes, given the entries agree after the cast.
restricts-reshape : ∀ {ds es fs} {T : Tensor fs} (e : ds ≡ es) {B : Tensor ds} {B′ : Tensor es} →
  (∀ x → B x ≈ B′ (subst Index e x)) → Restricts T B → Restricts T B′
restricts-reshape refl h r = restricts-congʳ h r

restricts-pair-sym : ∀ {fs} {T : Tensor fs} k i j m →
  Restricts T (EPRPair k i j m) → Restricts T (EPRPair k j i m)
restricts-pair-sym {T = T} k i j m =
  restricts-reshape (dimsPair-sym k i j m) {B = EPRPair k i j m} {B′ = EPRPair k j i m} entry
  where
  entry : ∀ x → EPRPair k i j m x ≈ EPRPair k j i m (subst Index (dimsPair-sym k i j m) x)
  entry x = reflexive (≡.trans (cong (λ b → if b then 1# else 0#) (≡ᵇ-comm (compℕ i x) (compℕ j x)))
              (sym (cong₂ (λ a b → if a ≡ᵇ b then 1# else 0#) (compℕ-cast e j x) (compℕ-cast e i x))))
    where e = dimsPair-sym k i j m

------------------------------------------------------------------------
-- Agreement with the three-leg arrays of Arithmetic.PairwiseWitness

I-≡ᵇ : ∀ {n} (a b : Fin n) → I a b ≡ (if toℕ a ≡ᵇ toℕ b then 1# else 0#)
I-≡ᵇ Fin.zero Fin.zero = refl
I-≡ᵇ Fin.zero (Fin.suc b) = refl
I-≡ᵇ (Fin.suc a) Fin.zero = refl
I-≡ᵇ (Fin.suc a) (Fin.suc b) = I-≡ᵇ a b

EPRPair-E₁₂ : ∀ r (a b : Fin r) (c : Fin 1) → EPRPair 3 0 1 r (a , b , c , tt) ≈ E₁₂ r (a , b , c , tt)
EPRPair-E₁₂ r a b c = K.sym (reflexive (I-≡ᵇ a b))

EPRPair-E₁₃ : ∀ r (a : Fin r) (b : Fin 1) (c : Fin r) → EPRPair 3 0 2 r (a , b , c , tt) ≈ E₁₃ r (a , b , c , tt)
EPRPair-E₁₃ r a b c = K.sym (reflexive (I-≡ᵇ a c))
