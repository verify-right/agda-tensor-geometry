{-# OPTIONS --safe --without-K #-}
-- Finite Chernoff bound over m-tuples of states, at any rational tilt t = p/r ≤ 1
-- (Lemma B of the C2 plan, fermionic-state-count-C2-reviewed.md §5; Lemma 7 there is t = 1/2):
--
--   #{(T₀,…,T_{m−1}) ∈ State n^m : Σ energy Tⱼ ≤ V} · p^V · (r^(n²))^m ≤ r^V · Z^m,
--
-- where Z = Π_{i<n} (r^(2i+1) + p^(2i+1)) = ZZ p r n (Arithmetic.TiltModes).
module Arithmetic.TiltTupleChernoff where

open import Arithmetic.EnergyCounting using (count; count-bound; denom; numer)
open import Arithmetic.FermionAsymptoticUpper using (oddWeights)
open import Arithmetic.SubsetSums using (rep; denom-rep; numer-rep)
open import Arithmetic.TupleChernoff using (tupleCount; tuple-count)
open import Arithmetic.TiltNumer using (denom-odd; ZZ-numer)
open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; sym; trans)

tuple-bound-tilt : ∀ p r → p ≤ r → ∀ m n V →
  tupleCount m n V * p ^ V * (r ^ (n * n)) ^ m ≤ r ^ V * numer p r (oddWeights 0 n) ^ m
tuple-bound-tilt p r p≤r m n V =
  ≤-trans (≤-reflexive (cong₂ (λ c d → c * p ^ V * d) (tuple-count m n V)
                          (trans (cong (_^ m) (sym (denom-odd p r n))) (sym (denom-rep p r m ws)))))
    (≤-trans (count-bound p r p≤r (rep m ws) V)
      (≤-reflexive (cong (r ^ V *_) (numer-rep p r m ws))))
  where ws = oddWeights 0 n
