{-# OPTIONS --safe --without-K #-}
-- Pole approximation of the truncated fermionic contractions and of Wick matchings.
--
-- For modes i (annihilation) and j (creation) and a truncation N, put
--
--   fwdSeries N i j n = kernelNumerator i j · F (i+j+1) n   if n < N ∸ j, else 0,
--   revSeries N i j n = kernelNumerator i j · F (i+j+1) n   if n < N ∸ i, else 0.
--
-- Their Laurent coefficient functions are the truncated contractions of
-- `Arithmetic.FermionContraction`:
--
--   fwdEmbed (fwdSeries N i j)               = contraction N i j          (`fwd-atom`)
--   revEmbed (i+j+1) (revSeries N i j)       = reverse-contraction N i j  (`rev-atom`)
--
-- and both families approximate the pole of order i + j + 1 with numerator
-- kernelNumerator i j (`fwd-pole`, `rev-pole`, cutoffs n + j + 1 and n + i + 1).
-- For a Wick matching M, `PoleApprox.weight-product-estimate` at the series
-- signature gives the same for the weight of M:
--
--   forward-pole M : Pole (pole M) (numerator M) (N ↦ weight (fwdSeries N) M)
--   reverse-pole M : Pole (pole M) (numerator M) (N ↦ weight (revSeries N) M)
--
-- with numerator M = weight kernelNumerator M in ℤ. `embed-forward` and
-- `embed-reverse` turn these into the coefficient hypotheses of
-- `FermionClearMatching.clear-of-coeff`, which gives `clear-term`: for every N at or
-- above the explicit window bound, the cleared difference of the forward and reverse
-- weights is `whenEmpty ρ (numerator M · sumC P)`.
--
-- Source: constructive counterpart of `poleApprox_contractionPolynomial`
-- (WickContractionApprox.lean), `Matching.weightPoleApprox`
-- (WickMatchingApprox.lean) and `Matching.eventually_clear_term` (WickClearTerm.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionApprox.lean
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickMatchingApprox.lean
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearTerm.lean
-- Differences from the Lean: the weights are taken in the series signature, not in the
-- ring of Laurent polynomials, so the reverse weight is the embedding of the weight
-- of `revSeries`; that this embedding is multiplicative (Lean `poleEmbed_mul`) is not
-- used here. The words are lists of modes, so the hypotheses `∀ f ∈ l, f.1 = false`
-- and `∀ g ∈ r, g.1 = true` are vacuous. The residual P is an arbitrary Laurent residual.
module Arithmetic.FermionPoleApprox where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Properties using (m+n≤o⇒m≤o∸n)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (length)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.FermionKernel using (F; R; Δ)
open import Arithmetic.KernelConvolution using (Series; Fs)
open import Arithmetic.FermionContraction
open import Arithmetic.MatchingWeight using (Matching; pole; Σ)
open import Arithmetic.FermionClear using (Residual; act; sumC; bound)
open import Arithmetic.FermionClearMatching using (clear-of-coeff; whenEmpty)
open import Arithmetic.PoleApprox

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

private _⊔_ = ℕ._⊔_

------------------------------------------------------------------------
-- The truncated series

fwdSeries : ℕ → ℕ → ℕ → Series
fwdSeries N i j n = if does (n ℕP.<? N ℕ.∸ j) then kernelNumerator i j * Fs (suc (i ℕ.+ j)) n else 0ℤ

revSeries : ℕ → ℕ → ℕ → Series
revSeries N i j n = if does (n ℕP.<? N ℕ.∸ i) then kernelNumerator i j * Fs (suc (i ℕ.+ j)) n else 0ℤ

private
  window : ∀ n d N → suc (n ℕ.+ d) ≤ N → n < N ℕ.∸ d
  window n d N le = m+n≤o⇒m≤o∸n (suc n) le

  approx-at : ∀ k c n d N → suc (n ℕ.+ d) ≤ N → (dec : Dec (n < N ℕ.∸ d)) →
    (if does dec then c * Fs k n else 0ℤ) ≡ c * Fs k n
  approx-at k c n d N le (yes _) = refl
  approx-at k c n d N le (no ¬w) = ⊥-elim (¬w (window n d N le))

fwd-approx : ∀ i j → Approx (suc (i ℕ.+ j)) (kernelNumerator i j) (λ n → suc (n ℕ.+ j)) (λ N → fwdSeries N i j)
fwd-approx i j n N le = approx-at (suc (i ℕ.+ j)) (kernelNumerator i j) n j N le (n ℕP.<? N ℕ.∸ j)

rev-approx : ∀ i j → Approx (suc (i ℕ.+ j)) (kernelNumerator i j) (λ n → suc (n ℕ.+ i)) (λ N → revSeries N i j)
rev-approx i j n N le = approx-at (suc (i ℕ.+ j)) (kernelNumerator i j) n i N le (n ℕP.<? N ℕ.∸ i)

-- Pole order x + y + 1 as in `Arithmetic.MatchingWeight.pole`.
fwd-pole : ∀ i j → Pole (i ℕ.+ j ℕ.+ 1) (kernelNumerator i j) (λ N → fwdSeries N i j)
fwd-pole i j = subst (λ k → Pole k (kernelNumerator i j) (λ N → fwdSeries N i j)) (sym (ℕP.+-comm (i ℕ.+ j) 1))
  ((λ n → suc (n ℕ.+ j)) , fwd-approx i j)

rev-pole : ∀ i j → Pole (i ℕ.+ j ℕ.+ 1) (kernelNumerator i j) (λ N → revSeries N i j)
rev-pole i j = subst (λ k → Pole k (kernelNumerator i j) (λ N → revSeries N i j)) (sym (ℕP.+-comm (i ℕ.+ j) 1))
  ((λ n → suc (n ℕ.+ i)) , rev-approx i j)

------------------------------------------------------------------------
-- The series are the truncated contractions

private
  fwd-at : ∀ N i j t (d : Dec (t < N ℕ.∸ j)) →
    (if does d then kernelNumerator i j * Fs (suc (i ℕ.+ j)) t else 0ℤ) ≡ contraction N i j (+ t)
  fwd-at N i j t (yes w) = sym (contraction-coeff N i j t w)
  fwd-at N i j t (no ¬w) = sym (contraction-above N i j t (ℕP.≮⇒≥ ¬w))

fwd-atom : ∀ N i j s → fwdEmbed (fwdSeries N i j) s ≡ contraction N i j s
fwd-atom N i j (+ t)    = fwd-at N i j t (t ℕP.<? N ℕ.∸ j)
fwd-atom N i j -[1+ n ] = sym (contraction-negative N i j n)

private
  -- The reflected index of -[1+ (i + t) + j ] at k = i + j + 1 is t.
  reflect : ∀ i j t → - -[1+ (i ℕ.+ t) ℕ.+ j ] - + suc (i ℕ.+ j) ≡ + t
  reflect i j t = trans (cong (λ m → + m - + suc (i ℕ.+ j)) (nat i j t))
    (trans (cong (_- + suc (i ℕ.+ j)) (ℤP.pos-+ t (suc (i ℕ.+ j))))
      (solve 2 (λ x y → (x :+ y) :- y := x) refl (+ t) (+ suc (i ℕ.+ j))))
    where
    nat : ∀ i j t → suc ((i ℕ.+ t) ℕ.+ j) ≡ t ℕ.+ suc (i ℕ.+ j)
    nat = solve-∀

  -- Nonpositive reflected index: no coefficient.
  natAt-neg : ∀ P n m → natAt P (- (+ n) - + suc m) ≡ 0ℤ
  natAt-neg P zero    m = refl
  natAt-neg P (suc n) m = refl

  natAt-neg-pos : ∀ P k → 0 < k → natAt P (- (+ k)) ≡ 0ℤ
  natAt-neg-pos P (suc k) _ = refl

  rev-low-at : ∀ P m q → m < q → natAt P (- -[1+ m ] - + suc q) ≡ 0ℤ
  rev-low-at P m q lt = trans (cong (natAt P) (ℤP.⊖-< (ℕ.s≤s lt))) (natAt-neg-pos P (q ℕ.∸ m) (ℕP.m<n⇒0<n∸m lt))

  rev-high-at : ∀ N i j o (d : Dec (o < N ℕ.∸ i)) →
    -1ℤ ^ suc (i ℕ.+ j) * (if does d then kernelNumerator i j * Fs (suc (i ℕ.+ j)) o else 0ℤ)
      ≡ reverse-contraction N i j -[1+ (i ℕ.+ o) ℕ.+ j ]
  rev-high-at N i j o (yes w) = trans
    (solve 3 (λ a c x → a :* (c :* x) := c :* (a :* x)) refl (-1ℤ ^ suc (i ℕ.+ j)) (kernelNumerator i j) (Fs (suc (i ℕ.+ j)) o))
    (trans (cong (λ v → kernelNumerator i j * (-1ℤ ^ suc (i ℕ.+ j) * F (suc (i ℕ.+ j)) v)) (sym (reflect i j o)))
           (sym (reverse-coeff N i j o w)))
  rev-high-at N i j o (no ¬w) = trans (ℤP.*-zeroʳ (-1ℤ ^ suc (i ℕ.+ j)))
    (sym (reverse-above N i j o (ℕP.≮⇒≥ ¬w)))

  rev-high : ∀ N i j o → revEmbed (suc (i ℕ.+ j)) (revSeries N i j) -[1+ (i ℕ.+ o) ℕ.+ j ]
    ≡ reverse-contraction N i j -[1+ (i ℕ.+ o) ℕ.+ j ]
  rev-high N i j o = trans
    (cong (λ v → -1ℤ ^ suc (i ℕ.+ j) * natAt (revSeries N i j) v) (reflect i j o))
    (rev-high-at N i j o (o ℕP.<? N ℕ.∸ i))

  rev-mid : ∀ N i j m → i ℕ.+ j ≤ m → revEmbed (suc (i ℕ.+ j)) (revSeries N i j) -[1+ m ]
    ≡ reverse-contraction N i j -[1+ m ]
  rev-mid N i j m le with ℕP.m≤n⇒∃[o]m+o≡n le
  ... | o , refl = subst (λ m′ → revEmbed (suc (i ℕ.+ j)) (revSeries N i j) -[1+ m′ ] ≡ reverse-contraction N i j -[1+ m′ ])
    (sym (arith i j o)) (rev-high N i j o)
    where
    arith : ∀ i j o → (i ℕ.+ j) ℕ.+ o ≡ (i ℕ.+ o) ℕ.+ j
    arith = solve-∀

rev-atom : ∀ N i j s → revEmbed (suc (i ℕ.+ j)) (revSeries N i j) s ≡ reverse-contraction N i j s
rev-atom N i j (+ n) = trans
  (cong (-1ℤ ^ suc (i ℕ.+ j) *_) (natAt-neg (revSeries N i j) n (i ℕ.+ j)))
  (trans (ℤP.*-zeroʳ (-1ℤ ^ suc (i ℕ.+ j))) (sym (reverse-nonneg N i j n)))
rev-atom N i j -[1+ m ] with m ℕP.<? i ℕ.+ j
... | yes lt = trans
  (cong (-1ℤ ^ suc (i ℕ.+ j) *_) (rev-low-at (revSeries N i j) m (i ℕ.+ j) lt))
  (trans (ℤP.*-zeroʳ (-1ℤ ^ suc (i ℕ.+ j))) (sym (reverse-low N i j m lt)))
... | no ¬lt = rev-mid N i j m (ℕP.≮⇒≥ ¬lt)

------------------------------------------------------------------------
-- Wick matchings

private
  module WS = Weight SeriesSig
  module WZ = Weight ℤSig

-- The numerator of a matching: its weight with the integer kernel numerators.
numerator : ∀ {l r ρ} → Matching l r ρ → ℤ
numerator M = WZ.weight kernelNumerator M

-- Lean `Matching.weightPoleApprox`, forward and reverse.
forward-pole : ∀ {l r ρ} (M : Matching l r ρ) →
  Pole (pole M) (numerator M) (λ N → WS.weight (fwdSeries N) M)
forward-pole M = SeriesEstimate.weight-product-estimate kernelNumerator fwdSeries fwd-pole M

reverse-pole : ∀ {l r ρ} (M : Matching l r ρ) →
  Pole (pole M) (numerator M) (λ N → WS.weight (revSeries N) M)
reverse-pole M = SeriesEstimate.weight-product-estimate kernelNumerator revSeries rev-pole M

-- The forward and reverse Laurent coefficient functions of the truncated weight.
forwardWeight : ∀ {l r ρ} → Matching l r ρ → ℕ → ℤ → ℤ
forwardWeight M N = fwdEmbed (WS.weight (fwdSeries N) M)

reverseWeight : ∀ {l r ρ} → Matching l r ρ → ℕ → ℤ → ℤ
reverseWeight M N = revEmbed (pole M) (WS.weight (revSeries N) M)

forwardCut : ∀ {l r ρ} → Matching l r ρ → ℤ → ℕ
forwardCut M = fwdCut (proj₁ (forward-pole M))

reverseCut : ∀ {l r ρ} → Matching l r ρ → ℤ → ℕ
reverseCut M = revCut (proj₁ (reverse-pole M)) (pole M)

-- The coefficient hypotheses `hf`, `hg` of `clear-of-coeff`.
forward-coeff-eventually : ∀ {l r ρ} (M : Matching l r ρ) s N → forwardCut M s ≤ N →
  forwardWeight M N s ≡ numerator M * F (pole M) s
forward-coeff-eventually M = embed-forward {pole M} {numerator M} {proj₁ (forward-pole M)}
  {λ N → WS.weight (fwdSeries N) M} (proj₂ (forward-pole M))

reverse-coeff-eventually : ∀ {l r ρ} (M : Matching l r ρ) s N → reverseCut M s ≤ N →
  reverseWeight M N s ≡ numerator M * R (pole M) s
reverse-coeff-eventually M = embed-reverse {pole M} {numerator M} {proj₁ (reverse-pole M)}
  {λ N → WS.weight (revSeries N) M} (proj₂ (reverse-pole M))

-- Lean `Matching.eventually_clear_term`, with the explicit cutoff `bound`.
clear-term : ∀ {l r ρ d} (M : Matching l r ρ) → length l ≡ suc d → length r ≡ suc d →
  ∀ (P : Residual) s N →
  bound (forwardCut M) (Σ l ℕ.+ Σ r ℕ.+ d) P s ⊔ bound (reverseCut M) (Σ l ℕ.+ Σ r ℕ.+ d) P s ≤ N →
  iterate Δ (act P (forwardWeight M N)) (Σ l ℕ.+ Σ r ℕ.+ d) s
    - iterate Δ (act P (reverseWeight M N)) (Σ l ℕ.+ Σ r ℕ.+ d) s
    ≡ whenEmpty ρ (numerator M * sumC P)
clear-term M el er P s N b = clear-of-coeff M el er (forwardCut M) (reverseCut M) P (numerator M)
  (forwardWeight M) (reverseWeight M) s
  (λ s′ N′ le → forward-coeff-eventually M s′ N′ le)
  (λ s′ N′ le → reverse-coeff-eventually M s′ N′ le) N b
