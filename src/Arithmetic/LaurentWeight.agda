{-# OPTIONS --safe --without-K #-}
-- Weights of Wick matchings over the Laurent ring, and the clearing identity in that form.
--
-- `ringSig K` is the signature (1, ·, −) of a commutative ring. `WeightRing.weight-ring`:
-- the weight `Weight.weight (ringSig K) κ M` of `Arithmetic.PoleApprox` is the weight of
-- `Algebra.Wick.Algebra.Fields.Contraction` clause by clause (both are
-- (−1)^|l| · (−1)^j · κ x y per pair), so it is the weight of the Wick expansion in K.
--
-- Over K = ℤ[T, T⁻¹] (`Algebra.Laurent`), let
--
--   forwardKernel N x y = fwdL (x+y+1) (fwdSeries N x y),   reverseKernel N x y = revL (x+y+1) (revSeries N x y).
--
-- Their coefficients are the truncated contractions (`coef-forwardKernel`, `coef-reverseKernel`),
-- and `Hom.weight-hom` for the embeddings `fwdL`, `revL` gives that the coefficients of the
-- Laurent weights are the series weights of `Arithmetic.FermionPoleApprox`
-- (`coef-forward-weight`, `coef-reverse-weight`). `clear-term-laurent` is `clear-term` with
-- the Laurent weights in place of the coefficient functions of series weights.
--
-- Source: Lean `Matching.eventually_clear_term` (WickClearTerm.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearTerm.lean
-- Differences from the Lean: explicit cutoff `bound` instead of `∀ᶠ N in atTop`; the
-- reverse kernel is `revL … (revSeries N x y)` with coefficients `reverse-contraction N x y`,
-- where the Lean writes `-contractionPolynomial N y x`; the Lean multiplier (1 − T)^L is
-- absorbed into `Arithmetic.FermionClear.act`/`Δ`.
module Arithmetic.LaurentWeight where

open import Algebra.Bundles using (CommutativeRing; Ring)
open import Level using () renaming (zero to lzero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (length)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Laurent
open import Algebra.Wick using (CentralEmbedding; module Deletion)
import Algebra.Wick as W
open import Arithmetic.PoleApprox using (Sig; module Weight)
open import Arithmetic.KernelConvolution using (Series; conv; one; negS)
open import Arithmetic.PoleApprox
open import Arithmetic.PoleEmbed
open import Arithmetic.PoleEmbedLaurent
open import Arithmetic.MatchingWeight using (Matching; pole; Σ)
open import Arithmetic.FermionKernel using (F; R; Δ)
open import Arithmetic.FermionContraction using (contraction; reverse-contraction)
open import Arithmetic.FermionClear using (Residual; act; sumC; bound)
open import Arithmetic.FermionClearMatching using (clear-of-coeff; whenEmpty)
open import Arithmetic.FermionPoleApprox
open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

private _⊔_ = ℕ._⊔_

------------------------------------------------------------------------
-- Weights in a commutative ring

ringSig : ∀ {ℓ} (K : CommutativeRing lzero ℓ) → Sig (CommutativeRing.Carrier K)
ringSig K = record { unit = CommutativeRing.1# K ; mul = CommutativeRing._*_ K ; neg = CommutativeRing.-_ K }

module WeightRing {ℓ d m} (K : CommutativeRing lzero ℓ) (E : Ring d m) (S : CentralEmbedding K E)
  (C A : ℕ → Ring.Carrier E) (κ : ℕ → ℕ → CommutativeRing.Carrier K)
  (hac : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (A x) (C y)) (Ring._*_ E (C y) (A x))) (Ring._*_ E (CentralEmbedding.ι S (κ x y)) (Ring.1# E)))
  (haa : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (A x) (A y)) (Ring._*_ E (A y) (A x))) (Ring.0# E))
  where
  private
    module Wk = Weight (ringSig K)
  open W.Algebra K E S using (sp)
  open W.Algebra.Fields K E S C A using (sgnΔ)
  open W.Algebra.Fields.Contraction K E S C A κ hac haa using (weight)

  sp-ring : ∀ n → Wk.sp n ≡ sp n
  sp-ring zero    = refl
  sp-ring (suc n) = cong (CommutativeRing.-_ K) (sp-ring n)

  sgn-ring : ∀ {y r r′} (d : Deletion.Del {α = ℕ} y r r′) → Wk.sgn d ≡ sgnΔ d
  sgn-ring Deletion.here      = refl
  sgn-ring (Deletion.there d) = cong (CommutativeRing.-_ K) (sgn-ring d)

  weight-ring : ∀ {l r ρ} (M : Matching l r ρ) → Wk.weight κ M ≡ weight M
  weight-ring Deletion.nil      = refl
  weight-ring (Deletion.skip M) = weight-ring M
  weight-ring (Deletion.pair {x} {y} {l} d M) =
    cong₂ (CommutativeRing._*_ K)
      (cong₂ (CommutativeRing._*_ K) (sp-ring (length l)) (cong (λ g → CommutativeRing._*_ K g (κ x y)) (sgn-ring d)))
      (weight-ring M)

------------------------------------------------------------------------
-- Finite versions of the truncated series

private
  vanish-at : ∀ N j n → N ≤ n → ∀ c (dec : Dec (n ℕ.< N ℕ.∸ j)) → (if does dec then c else 0ℤ) ≡ 0ℤ
  vanish-at N j n le c (yes w) = ⊥-elim (ℕP.<⇒≱ w (ℕP.≤-trans (ℕP.m∸n≤m N j) le))
  vanish-at N j n le c (no _)  = refl

fwdFin : ℕ → ℕ → ℕ → FinSeries
fwdFin N i j = fin (fwdSeries N i j) N (λ n le → vanish-at N j n le _ (n ℕP.<? N ℕ.∸ j))

revFin : ℕ → ℕ → ℕ → FinSeries
revFin N i j = fin (revSeries N i j) N (λ n le → vanish-at N i n le _ (n ℕP.<? N ℕ.∸ i))

-- The Laurent kernels, of pole order i + j + 1.
forwardKernel : ℕ → ℕ → ℕ → Laurent
forwardKernel N i j = fwdL (i ℕ.+ j ℕ.+ 1) (fwdFin N i j)

reverseKernel : ℕ → ℕ → ℕ → Laurent
reverseKernel N i j = revL (i ℕ.+ j ℕ.+ 1) (revFin N i j)

coef-forwardKernel : ∀ N i j w → coef (forwardKernel N i j) w ≡ contraction N i j w
coef-forwardKernel N i j w = trans (coef-fwdL (i ℕ.+ j ℕ.+ 1) (fwdFin N i j) w) (fwd-atom N i j w)

coef-reverseKernel : ∀ N i j w → coef (reverseKernel N i j) w ≡ reverse-contraction N i j w
coef-reverseKernel N i j w = trans (coef-revL (i ℕ.+ j ℕ.+ 1) (revFin N i j) w)
  (subst (λ k → revEmbed k (revSeries N i j) w ≡ reverse-contraction N i j w) (ℕP.+-comm 1 (i ℕ.+ j)) (rev-atom N i j w))

------------------------------------------------------------------------
-- The embeddings are graded homomorphisms from finite series

private
  natAt-negS : ∀ P t → natAt (negS P) t ≡ - natAt P t
  natAt-negS P (+ n)    = refl
  natAt-negS P -[1+ n ] = refl

module Forget = Hom FinSig SeriesSig _≡_ refl trans (cong₂ conv) (cong negS)
  (λ _ → FinSeries.series) refl (λ _ _ → refl) (λ _ _ _ _ → refl)
module Fwd = Hom FinSig (ringSig laurentRing) _≈_ (λ {x} → ≈-refl {x}) (λ {x} {y} {z} → ≈-trans {x} {y} {z})
  (λ {a} {a′} {b} {b′} → ⊛-cong {a} {a′} {b} {b′}) (λ {a} {a′} → negL-cong {a} {a′})
  fwdL (λ w → refl)
  (λ k F w → trans (coef-fwdL k (Sig.neg FinSig F) w)
     (trans (natAt-negS (FinSeries.series F) w) (sym (trans (coef-neg (fwdL k F) w) (cong -_ (coef-fwdL k F w))))))
  fwdL-mul
module Rev = Hom FinSig (ringSig laurentRing) _≈_ (λ {x} → ≈-refl {x}) (λ {x} {y} {z} → ≈-trans {x} {y} {z})
  (λ {a} {a′} {b} {b′} → ⊛-cong {a} {a′} {b} {b′}) (λ {a} {a′} → negL-cong {a} {a′})
  revL (λ w → refl)
  (λ k F w → trans (coef-revL k (Sig.neg FinSig F) w)
     (trans (cong (-1ℤ ^ k *_) (natAt-negS (FinSeries.series F) (- w - + k)))
       (trans (solve 2 (λ a x → a :* (:- x) := :- (a :* x)) refl (-1ℤ ^ k) (natAt (FinSeries.series F) (- w - + k)))
         (sym (trans (coef-neg (revL k F) w) (cong -_ (coef-revL k F w)))))))
  revL-mul

private
  module WF = Weight FinSig
  module WL = Weight (ringSig laurentRing)

-- Coefficients of the Laurent weights are the coefficient functions of the series weights.
coef-forward-weight : ∀ {l r ρ} (M : Matching l r ρ) N s →
  coef (WL.weight (forwardKernel N) M) s ≡ forwardWeight M N s
coef-forward-weight M N s =
  trans (sym (Fwd.weight-hom (fwdFin N) M s))
    (trans (coef-fwdL (pole M) (WF.weight (fwdFin N) M) s)
      (cong (λ P → fwdEmbed P s) (Forget.weight-hom (fwdFin N) M)))

coef-reverse-weight : ∀ {l r ρ} (M : Matching l r ρ) N s →
  coef (WL.weight (reverseKernel N) M) s ≡ reverseWeight M N s
coef-reverse-weight M N s =
  trans (sym (Rev.weight-hom (revFin N) M s))
    (trans (coef-revL (pole M) (WF.weight (revFin N) M) s)
      (cong (λ P → revEmbed (pole M) P s) (Forget.weight-hom (revFin N) M)))

-- Lean `Matching.eventually_clear_term`: the cleared difference of the forward and reverse
-- Laurent weights, with the explicit cutoff `bound`.
clear-term-laurent : ∀ {l r ρ d} (M : Matching l r ρ) → length l ≡ suc d → length r ≡ suc d →
  ∀ (P : Residual) s N →
  bound (forwardCut M) (Σ l ℕ.+ Σ r ℕ.+ d) P s ⊔ bound (reverseCut M) (Σ l ℕ.+ Σ r ℕ.+ d) P s ≤ N →
  iterate Δ (act P (coef (WL.weight (forwardKernel N) M))) (Σ l ℕ.+ Σ r ℕ.+ d) s
    - iterate Δ (act P (coef (WL.weight (reverseKernel N) M))) (Σ l ℕ.+ Σ r ℕ.+ d) s
    ≡ whenEmpty ρ (numerator M * sumC P)
clear-term-laurent M el er P s N b = clear-of-coeff M el er (forwardCut M) (reverseCut M) P (numerator M)
  (λ N′ → coef (WL.weight (forwardKernel N′) M)) (λ N′ → coef (WL.weight (reverseKernel N′) M)) s
  (λ s′ N′ le → trans (coef-forward-weight M N′ s′) (forward-coeff-eventually M s′ N′ le))
  (λ s′ N′ le → trans (coef-reverse-weight M N′ s′) (reverse-coeff-eventually M s′ N′ le)) N b
