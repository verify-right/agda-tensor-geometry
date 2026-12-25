{-# OPTIONS --safe --without-K #-}
-- Grouping binary words by degree, and the restriction step for one degree.
--
-- Words of length n are occupation states x ∈ {0,1}ⁿ (`Arithmetic.FermionBasis.State`),
-- with degree |x| the number of ones. The words of degree k are encoded by
-- Fin (choose n k) through `decode` (`FermionBasis.weight`, `complete`, `unique`).
--
-- Results.
--   `fixed-degree-sum`   Σ_{|x| = k} f(x) = Σ_{i < C(n,k)} f(decode i): the indicator
--                        sum over all 2ⁿ words agrees with the sum over the subset basis;
--   `binomial-grouping`  Σ_x f(x) = Σ_{k ≤ n} Σ_{i < C(n,k)} f(decode i), the refinement
--                        of 2ⁿ = Σ_k C(n,k) to arbitrary summands;
--   `fixed-degree-restricts`
--                        for maps P_x on every leg and one tensor U,
--                        Σ_{|x| = k} (⊗_v P_{x,v}) U is a restriction of ⟨C(n,k)⟩ ⊗ U.
--
-- The last result is E1 (`Arithmetic.CopyRestriction.copy-restricts`) with the copies
-- labelled by the words of degree k, followed by `fixed-degree-sum`. `family` converts
-- the word-indexed maps into the leg-indexed `Family` that E1 expects; it is the
-- inverse of `CopyRestriction.at` (`at-family`).
--
-- Application. In (S ⊕ T)^{⊗n} every nonzero entry has one word x ∈ {0,1}ⁿ recording
-- which tensor factors take their coordinates from S, shared by all legs; mixed words
-- vanish. The block of a word of degree k is (⊗_v P_{x,v}) (S^{⊗k} ⊗ T^{⊗(n−k)}),
-- where P_{x,v} permutes the tensor factors at leg v and embeds them into the
-- coordinates of the block. So the degree-k part of (S ⊕ T)^{⊗n} is a restriction of
-- ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}. `Arithmetic.BinomialGroupingExample` checks this for
-- n = 2 with 1×1 blocks, where the P_{x,v} are coordinate vectors. The maps P_{x,v}
-- for general blocks (reindexing Kronecker factors) are not constructed here.
--
-- Assumptions. R is a commutative semiring; no subtraction, division or decidable
-- equality in R is used. The shape is arbitrary, including zero legs.
--
-- Source. The copy restriction is (E1) of T. Eto, "The integers we thought we knew:
-- Arithmetic tensor geometry through the proofs of Alpöge and OpenAI",
-- arXiv:2612.04265v1, §4.3, https://arxiv.org/abs/2612.04265v1. Grouping the words of
-- a tensor power of a direct sum by degree is the binomial expansion of
-- (S ⊕ T)^{⊗n} in Strassen's theory of the asymptotic spectrum (V. Strassen, The
-- asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152,
-- https://doi.org/10.1515/crll.1988.384.102). This module is an elementary
-- formalization of the counting step, not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.BinomialGrouping {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒m≤1+n)
open import Data.Fin.Base using (Fin; toℕ; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Vec.Base using ([]; _∷_; replicate)
open import Data.List.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Algebra.WordSum using (IsWordSum; module PairLaws)
open import Freyd.Cokernel semiring using (sum-split)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Arithmetic.FermionBasis using (State; degree; choose; decode)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_; Family; []; _∷_; at; copy-restricts)

------------------------------------------------------------------------
-- Sums over words

-- Σ over all 2ⁿ words; the occupied first letter comes first, as in `decode`. This is
-- `Probability.WordSums.sum` (ℕ-valued) and `Presentation.DeletionMatrix.sumV` (over a
-- ring) for a commutative semiring.
sumWords : ∀ {n} → (State n → Carrier) → Carrier
sumWords {zero}  f = f []
sumWords {suc n} f = sumWords (λ x → f (true ∷ x)) + sumWords (λ x → f (false ∷ x))

-- [|x| = k] as a coefficient.
indicator : ℕ → ∀ {n} → State n → Carrier
indicator k x = if degree x ≡ᵇ k then 1# else 0#

-- Σ_{|x| = k} f(x).
sumDegree : ∀ {n} → ℕ → (State n → Carrier) → Carrier
sumDegree k f = sumWords (λ x → indicator k x * f x)

-- The laws of `sumWords`, from `Algebra.WordSum` with the letters true and false.
private
  sumWords-isWordSum : IsWordSum setoid [] _∷_ (λ _ f → f true + f false) (λ n → sumWords {n})
  sumWords-isWordSum = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

  module Words = PairLaws +-commutativeMonoid (λ _ → true) (λ _ → false) sumWords-isWordSum

sumWords-cong : ∀ {n} {f g : State n → Carrier} → (∀ x → f x ≈ g x) → sumWords f ≈ sumWords g
sumWords-cong {n} = Words.cong n

sumWords-zero : ∀ {n} {f : State n → Carrier} → (∀ x → f x ≈ 0#) → sumWords f ≈ 0#
sumWords-zero {n} = Words.vanishes n

-- Sums over words commute with sums over Fin m.
sumWords-sum : ∀ {n m} (g : Fin m → State n → Carrier) →
  sumWords (λ x → sum {m} (λ k → g k x)) ≈ sum {m} (λ k → sumWords (g k))
sumWords-sum {n} {m} g = sym (Words.exchange (sum {m}) (sum-cong-≋ {m})
  (λ _ F → ∑-distrib-+ {m} (F true) (F false)) n (λ x k → g k x))

------------------------------------------------------------------------
-- The words of degree k

private
  decode-↑ˡ : ∀ {n k} (j : Fin (choose n k)) →
    decode {suc n} {suc k} (j ↑ˡ choose n (suc k)) E.≡ true ∷ decode {n} {k} j
  decode-↑ˡ {n} {k} j rewrite splitAt-↑ˡ (choose n k) j (choose n (suc k)) = E.refl

  decode-↑ʳ : ∀ {n k} (j : Fin (choose n (suc k))) →
    decode {suc n} {suc k} (choose n k ↑ʳ j) E.≡ false ∷ decode {n} {suc k} j
  decode-↑ʳ {n} {k} j rewrite splitAt-↑ʳ (choose n k) (choose n (suc k)) j = E.refl

-- The indicator sum over all words equals the sum over the subset basis.
fixed-degree-sum : ∀ {n} k (f : State n → Carrier) →
  sumDegree k f ≈ sum {choose n k} (λ i → f (decode {n} {k} i))
fixed-degree-sum {zero}  zero    f = trans (*-identityˡ (f [])) (sym (+-identityʳ (f [])))
fixed-degree-sum {zero}  (suc k) f = zeroˡ (f [])
fixed-degree-sum {suc n} zero    f =
  -- No word true ∷ x has degree 0; choose n 0 = 1 and decode {suc n} {0} = false ∷ decode {n} {0}.
  trans (+-cong (sumWords-zero (λ x → zeroˡ (f (true ∷ x)))) (fixed-degree-sum zero (λ x → f (false ∷ x))))
        (+-identityˡ _)
fixed-degree-sum {suc n} (suc k) f = begin
  sumDegree k (λ x → f (true ∷ x)) + sumDegree (suc k) (λ x → f (false ∷ x))
    ≈⟨ +-cong (fixed-degree-sum k (λ x → f (true ∷ x))) (fixed-degree-sum (suc k) (λ x → f (false ∷ x))) ⟩
  sum {choose n k} (λ j → f (true ∷ decode j)) + sum {choose n (suc k)} (λ j → f (false ∷ decode j))
    ≈⟨ +-cong (sum-cong-≋ {choose n k} λ j → reflexive (E.cong f (E.sym (decode-↑ˡ j))))
              (sum-cong-≋ {choose n (suc k)} λ j → reflexive (E.cong f (E.sym (decode-↑ʳ {n} {k} j)))) ⟩
  sum {choose n k} (λ j → f (decode (j ↑ˡ choose n (suc k)))) + sum {choose n (suc k)} (λ j → f (decode (choose n k ↑ʳ j)))
    ≈⟨ sum-split (choose n k) (choose n (suc k)) (λ i → f (decode i)) ⟨
  sum {choose (suc n) (suc k)} (λ i → f (decode i)) ∎

------------------------------------------------------------------------
-- Grouping all words by degree

private
  degree-≤ : ∀ {n} (x : State n) → degree x ≤ n
  degree-≤ []          = z≤n
  degree-≤ (false ∷ x) = m≤n⇒m≤1+n (degree-≤ x)
  degree-≤ (true ∷ x)  = s≤s (degree-≤ x)

  -- A degree d ≤ n equals exactly one k ≤ n.
  exactly-one : ∀ {d n} → d ≤ n → sum {suc n} (λ k → if d ≡ᵇ toℕ k then 1# else 0#) ≈ 1#
  exactly-one {n = n} z≤n = trans (+-congˡ (sum-zero n)) (+-identityʳ 1#)
  exactly-one (s≤s d≤n)   = trans (+-identityˡ _) (exactly-one d≤n)

binomial-grouping : ∀ {n} (f : State n → Carrier) →
  sumWords f ≈ sum {suc n} (λ k → sum {choose n (toℕ k)} (λ i → f (decode {n} {toℕ k} i)))
binomial-grouping {n} f = begin
  sumWords f
    ≈⟨ sumWords-cong (λ x → trans (sym (*-identityˡ (f x)))
                                  (*-cong (sym (exactly-one (degree-≤ x))) refl)) ⟩
  sumWords (λ x → sum {suc n} (λ k → indicator (toℕ k) x) * f x)
    ≈⟨ sumWords-cong (λ x → *-distribʳ-sum {suc n} (f x) (λ k → indicator (toℕ k) x)) ⟩
  sumWords (λ x → sum {suc n} (λ k → indicator (toℕ k) x * f x))
    ≈⟨ sumWords-sum {m = suc n} (λ k x → indicator (toℕ k) x * f x) ⟩
  sum {suc n} (λ k → sumDegree (toℕ k) f)
    ≈⟨ sum-cong-≋ {suc n} (λ k → fixed-degree-sum (toℕ k) f) ⟩
  sum {suc n} (λ k → sum {choose n (toℕ k)} (λ i → f (decode {n} {toℕ k} i))) ∎

------------------------------------------------------------------------
-- Copies labelled by words: the restriction step

private
  head : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Matrix e d
  head (A ∷ _) = A

  tail : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Maps es ds
  tail (_ ∷ As) = As

  -- Uniqueness (η) for `Maps`, proved by its eliminator.
  η-[] : (As : Maps [] []) → [] E.≡ As
  η-[] [] = E.refl

  η-∷ : ∀ {e d es ds} (As : Maps (e ∷ es) (d ∷ ds)) → head As ∷ tail As E.≡ As
  η-∷ (A ∷ As) = E.refl

-- Maps indexed by copies, regrouped leg by leg; the inverse of `at`. The first argument
-- only fixes the legs (es and ds have equal length), which no copy supplies when m = 0.
family : ∀ {m es ds} → Maps es ds → (Fin m → Maps es ds) → Family m es ds
family []      G = []
family (_ ∷ L) G = (λ i → head (G i)) ∷ family L (λ i → tail (G i))

at-family : ∀ {m es ds} (L : Maps es ds) (G : Fin m → Maps es ds) (i : Fin m) → at (family L G) i E.≡ G i
at-family []      G i = η-[] (G i)
at-family (_ ∷ L) G i = E.trans (E.cong (head (G i) ∷_) (at-family L (λ j → tail (G j)) i)) (η-∷ (G i))

-- A shape witness L also covers empty copy alphabets.
indexed-copy-restricts : ∀ {m es ds} (L : Maps es ds) (G : Fin m → Maps es ds) (U : Tensor ds) →
  Restricts (⟨ m ⟩⊗ U) (λ y → sum (λ i → act (G i) U y))
indexed-copy-restricts {m} L G U =
  restricts-congʳ (λ y → sum-cong-≋ {m} λ i →
    reflexive (E.cong (λ As → act As U y) (at-family L G i)))
    (copy-restricts (family L G) U)

fixed-degree-restricts : ∀ {n es ds} k (P : State n → Maps es ds) (U : Tensor ds) →
  Restricts (⟨ choose n k ⟩⊗ U) (λ y → sumDegree k (λ x → act (P x) U y))
fixed-degree-restricts {n} k P U =
  restricts-congʳ (λ y → sym (fixed-degree-sum k (λ x → act (P x) U y)))
    (indexed-copy-restricts (P vacuum) G U)
  where
  G : Fin (choose n k) → Maps _ _
  G i = P (decode {n} {k} i)
  vacuum : State n
  vacuum = replicate n false
