{-# OPTIONS --safe --without-K #-}
-- Half-turn rotation of skew standard tableaux.
--
-- Rotating the rectangle k^a by a half turn sends a shape ν to its complement ν^c, and reverses inclusions.  A path
-- ν = ρ⁰ ⊂ … ⊂ ρⁿ = σ inside k^a becomes the path σ^c ⊂ … ⊂ ν^c.  Hence
--
--   #SSYT_n(σ/ν)  =  #SSYT_n(ν^c/σ^c)            for ν, σ ⊆ k^a          (`rotation`),
--
-- and for σ = k^a, where σ^c = ∅,
--
--   #SSYT_n(k^a/ν)  =  #SYT_n(ν^c)               for ν ⊆ k^a             (`skew-rect`).
--
-- Proof of `rotation`, by induction on n.  Count the left side by the first box (`Arithmetic.SkewPeeling.peel-first`) and the
-- right side by the last box (definition of `cntSkew`).  Adding a box to row j of ν removes a box from row a−1−j of ν^c, so the
-- two sums agree term by term after the substitution j ↦ a−1−j (`Fin.opposite`).  The rows j where ν + e_j leaves the rectangle
-- have no counterpart on the right; their terms are 0 (`cntSkew-outside`).
--
-- The first-box recursion makes the sums run over rows.  The alternative, composing one-box steps through all intermediate
-- shapes, needs in addition the invariance of a sum over all shapes in k^a under ν ↦ ν^c; it is not used.
--
-- These are identities between the numbers `cntSkew` and `cnt`, which are defined by recursion.  `cnt` is the length of a
-- complete list of tableaux (`Arithmetic.SYTEnumeration`); the same statement for `cntSkew` is not proved here.
--
-- Source: H. Chen and Y. Yuan, arXiv:2611.28474v2, proof of Proposition 5.2, which rotates the skew diagram and reverses the
-- labels.  Here the statement is about numbers and the proof is an induction on the number of boxes, not that bijection.
-- See also: R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999, §7.10;
-- B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10.

module Arithmetic.SkewRotation where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
import Data.Nat.Properties as ℕₚ
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; opposite; inject₁; fromℕ)
import Data.Fin.Properties as Finₚ
import Data.Fin.Permutation as Perm
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; replicate)
open import Data.Vec.Relation.Unary.All using (All; _∷_; all?)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Properties.Semiring.Sum ℕₚ.+-*-semiring using (sum-permute) renaming (sum to ∑)
open import Arithmetic.YoungDiagram
open import Arithmetic.SkewTableaux using (Partition-≡; cntSkew; cntSkew-term)
open import Arithmetic.PartitionSum using (_≟ᵛ_; ∑≗; one-if-cong)
open import Arithmetic.PathCutting using (decr?; dec-inside; inside-rect)
open import Arithmetic.PrefixLaw using (Inside; compl; compl-∷; compl-compl; compl-inside; decr-compl; complement; complement-size)
open import Arithmetic.RectangularSYT using (rect; size-rect)
open import Arithmetic.AitkenFormula using (all-zeros; size-zero)
open import Arithmetic.SkewPeeling

private variable
  a k : ℕ

------------------------------------------------------------------------
-- Rows of the complement

inc-∷ʳ-inject₁ : ∀ (v : Vec ℕ a) y j → inc (v ∷ʳ y) (inject₁ j) ≡ inc v j ∷ʳ y
inc-∷ʳ-inject₁ (x ∷ v) y zero    = refl
inc-∷ʳ-inject₁ (x ∷ v) y (suc j) = cong (x ∷_) (inc-∷ʳ-inject₁ v y j)

inc-∷ʳ-last : ∀ (v : Vec ℕ a) y → inc (v ∷ʳ y) (fromℕ a) ≡ v ∷ʳ suc y
inc-∷ʳ-last []      y = refl
inc-∷ʳ-last (x ∷ v) y = cong (x ∷_) (inc-∷ʳ-last v y)

-- (ν + e_j)^c + e_{a−1−j} = ν^c, if ν + e_j is inside k^a.
inc-compl : ∀ (v : Vec ℕ a) j → Inside k (inc v j) → inc (compl k (inc v j)) (opposite j) ≡ compl k v
inc-compl {k = k} (x ∷ v) zero (x<k ∷ _) =
  trans (cong (λ w → inc w (opposite zero)) (compl-∷ k (suc x) v))
    (trans (inc-∷ʳ-last (compl k v) (k ∸ suc x))
      (trans (cong (compl k v ∷ʳ_) (sym (ℕₚ.+-∸-assoc 1 x<k))) (sym (compl-∷ k x v))))
inc-compl {k = k} (x ∷ v) (suc j) (_ ∷ ins) =
  trans (cong (λ w → inc w (opposite (suc j))) (compl-∷ k x (inc v j)))
    (trans (inc-∷ʳ-inject₁ (compl k (inc v j)) (k ∸ x) (opposite j))
      (trans (cong (_∷ʳ (k ∸ x)) (inc-compl v j ins)) (sym (compl-∷ k x v))))

private
  -- If ν + e_j is a partition inside k^a, then ν^c has a corner in row a−1−j.
  corner-compl : ∀ (ν : Partition a) j → Decreasing (inc (rows ν) j) → Inside k (inc (rows ν) j) →
    Corner (compl k (rows ν)) (opposite j)
  corner-compl {k = k} ν j d ins =
    subst (λ v → Corner v (opposite j)) (inc-compl (rows ν) j ins)
      (corner-inc (compl k (inc (rows ν) j)) (opposite j) (decr-compl k d)
        (subst Decreasing (sym (inc-compl (rows ν) j ins)) (decr-compl k (decr ν))))

  -- Conversely, removing a corner of ν^c in row a−1−j adds a box to row j of ν.
  uncorner : ∀ (ν : Partition a) j → Inside k (rows ν) → Corner (compl k (rows ν)) (opposite j) →
    inc (rows ν) j ≡ compl k (dec (compl k (rows ν)) (opposite j))
  uncorner {k = k} ν j ins c =
    trans (cong₂ inc ν≡ (sym (Finₚ.opposite-involutive j))) (inc-compl μ (opposite j) (subst (Inside k) (sym (inc-dec c)) (compl-inside k (rows ν))))
    where
      μ = dec (compl k (rows ν)) (opposite j)
      ν≡ : rows ν ≡ compl k (inc μ (opposite j))
      ν≡ = trans (sym (compl-compl k ins)) (cong (compl k) (sym (inc-dec c)))

------------------------------------------------------------------------
-- The rotation

-- #SSYT_n(σ/ν) = #SSYT_n(ν^c/σ^c)
rotation : ∀ n (ν σ : Partition a) → Inside k (rows ν) → Inside k (rows σ) →
  cntSkew n ν σ ≡ cntSkew n (complement k σ) (complement k ν)
rotation {k = k} zero ν σ insν insσ =
  one-if-cong (rows ν ≟ᵛ rows σ) (compl k (rows σ) ≟ᵛ compl k (rows ν))
    (λ e → cong (compl k) (sym e))
    (λ e → trans (sym (compl-compl k insν)) (trans (cong (compl k) (sym e)) (compl-compl k insσ)))
rotation {a = a} {k = k} (suc n) ν σ insν insσ =
  trans (peel-first n ν σ)
    (trans (∑≗ _ _ (λ j → term j (decr? (inc (rows ν) j)) (corner? (rows νᶜ) (opposite j))))
           (sym (sum-permute (λ i → cntSkew-term n σᶜ νᶜ i (corner? (rows νᶜ) i)) Perm.reverse)))
  where
    νᶜ σᶜ : Partition a
    νᶜ = complement k ν
    σᶜ = complement k σ

    term : ∀ j (d? : Dec (Decreasing (inc (rows ν) j))) (c? : Dec (Corner (rows νᶜ) (opposite j))) →
      first-term n ν σ j d? ≡ cntSkew-term n σᶜ νᶜ (opposite j) c?
    term j (yes d) (yes c) =
      trans (rotation n (inc (rows ν) j , d) σ (subst (Inside k) (sym e) (compl-inside k (dec (rows νᶜ) (opposite j)))) insσ)
            (cong (cntSkew n σᶜ) (Partition-≡ (trans (cong (compl k) e) (compl-compl k (dec-inside c (compl-inside k (rows ν)))))))
      where e = uncorner ν j insν c
    term j (yes d) (no ¬c) =
      cntSkew-outside n (inc (rows ν) j , d) σ insσ (λ ins → ¬c (corner-compl ν j d ins))
    term j (no ¬d) (yes c) =
      ⊥-elim (¬d (subst Decreasing (sym (uncorner ν j insν c)) (decr-compl k (decr (remove νᶜ c)))))
    term j (no _)  (no _)  = refl

------------------------------------------------------------------------
-- Ordinary tableaux are the skew tableaux with empty inner shape

∅ : Partition a
∅ {a} = rect a 0

cnt-∅ : ∀ n (μ : Partition a) → cntSkew n ∅ μ ≡ cnt n μ
cnt-∅ {a} zero μ = one-if-cong (replicate a 0 ≟ᵛ rows μ) (all? (λ x → x ℕₚ.≟ 0) (rows μ))
  (λ e → subst (All (_≡ 0)) e (all-zeros a)) (λ z → sym (size-zero (rows μ) (SYT-size (nil {ν = μ} z))))
cnt-∅ (suc n) μ = ∑≗ _ _ (λ i → go i (corner? (rows μ) i))
  where
    go : ∀ i (c? : Dec (Corner (rows μ) i)) → cntSkew-term n ∅ μ i c? ≡ cnt-term n μ i c?
    go i (yes c) = cnt-∅ n (remove μ c)
    go i (no _)  = refl

-- (k^a)^c = ∅
complement-rect : ∀ a k → complement k (rect a k) ≡ ∅
complement-rect a k = Partition-≡ (size-zero (rows (complement k (rect a k))) (ℕₚ.+-cancelˡ-≡ (a * k) _ _
  (trans (cong (_+ size (rows (complement k (rect a k)))) (sym (size-rect a k)))
    (trans (complement-size k (rect a k) (inside-rect a k)) (sym (ℕₚ.+-identityʳ (a * k)))))))

------------------------------------------------------------------------
-- Skew shapes k^a/ν

-- #SSYT_n(k^a/ν) = #SYT_n(ν^c)
skew-rect : ∀ {a} n k (ν : Partition a) → Inside k (rows ν) → cntSkew n ν (rect a k) ≡ cnt n (complement k ν)
skew-rect {a} n k ν ins =
  trans (rotation n ν (rect a k) ins (inside-rect a k))
    (trans (cong (λ μ → cntSkew n μ (complement k ν)) (complement-rect a k)) (cnt-∅ n (complement k ν)))
