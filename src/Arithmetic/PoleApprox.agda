{-# OPTIONS --safe --without-K #-}
-- Pole approximation of truncated kernels, and its multiplicativity over Wick matchings.
--
-- A family of series P N : ℕ → ℤ (N the truncation parameter) approximates the
-- pole of order k with numerator c if, for every degree n, the coefficient
-- P N n equals c · F k n from a cutoff cut n on (`Approx`). `Pole k c P` packages a
-- cutoff function, the explicit form of the Lean filter "eventually in N".
--
--   `pole-const`  the constant c approximates the pole of order 0
--   `pole-neg`    negation preserves the approximation
--   `pole-mul`    the convolutions P N · Q N approximate order k + l, numerator c · d
--                 (cutoff at n: the maximum of both cutoffs on degrees ≤ n)
--
-- A Wick matching has weight Π (−1)^|l'| (−1)^j κ x y, with κ valued in any carrier
-- with a unit, product and negation (`Sig`). `weight-product-estimate` lifts a
-- multiplicative estimate for the atoms κ x y of order x + y + 1 to the weight of
-- the matching, of order `pole M`.
--
-- The Laurent coefficient functions ℤ → ℤ of the two expansions are read off a
-- series by `fwdEmbed` (ordinary variable) and `revEmbed k` (variable X⁻¹, shift
-- −k, sign (−1)^k). `embed-forward`, `embed-reverse` give the coefficients c · F k s
-- and c · R k s from the cutoffs `fwdCut`, `revCut`.
--
-- Source: constructive counterpart of `PoleApprox`, `PoleApprox.constant`,
-- `PoleApprox.mul`, `PoleApprox.coeff` (WickApproximation.lean) and
-- `weight_product_estimate` (WickMatchingProduct.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickApproximation.lean
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickMatchingProduct.lean
-- Differences from the Lean: witnesses are formal power series (no finite support
-- is required of P N); `rev` does not occur in `Pole` (it only selects the
-- embedding); the filter is an explicit cutoff function; `weight_product_estimate`
-- takes unit and negation hypotheses instead of the constants `C c`, and the weight
-- is computed in a signature `Sig` instead of a commutative ring.
module Arithmetic.PoleApprox where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (length)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.FermionKernel using (F; R)
open import Arithmetic.KernelConvolution
open import Arithmetic.MatchingWeight using (Matching; nil; skip; pair; pole; Del; here; there)

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

private _⊔_ = ℕ._⊔_

------------------------------------------------------------------------
-- Pole approximation

Approx : ℕ → ℤ → (ℕ → ℕ) → (ℕ → Series) → Set
Approx k c cut P = ∀ n N → cut n ≤ N → P N n ≡ c * Fs k n

Pole : ℕ → ℤ → (ℕ → Series) → Set
Pole k c P = Σ (ℕ → ℕ) (λ cut → Approx k c cut P)

pole-const : ∀ c → Pole 0 c (λ _ → scaleS c one)
pole-const c = (λ _ → 0) , λ { zero N _ → refl ; (suc n) N _ → refl }

pole-neg : ∀ {k c P} → Pole k c P → Pole k (- c) (λ N → negS (P N))
pole-neg {k} {c} (cut , h) = cut , λ n N le → trans (cong -_ (h n N le)) (ℤP.neg-distribˡ-* c (Fs k n))

-- The maximum of h 0, …, h n.
supTo : (ℕ → ℕ) → ℕ → ℕ
supTo h zero    = h 0
supTo h (suc n) = supTo h n ⊔ h (suc n)

≤-supTo : ∀ h {a} n → a ≤ n → h a ≤ supTo h n
≤-supTo h {zero}  zero    z≤n     = ℕP.≤-refl
≤-supTo h {suc a} zero    ()
≤-supTo h {a}     (suc n) a≤sn with ℕP.m≤n⇒m<n∨m≡n a≤sn
... | inj₁ (s≤s a≤n) = ℕP.≤-trans (≤-supTo h n a≤n) (ℕP.m≤m⊔n _ _)
... | inj₂ refl       = ℕP.m≤n⊔m _ _

pole-mul : ∀ {k l c d P Q} → Pole k c P → Pole l d Q → Pole (k ℕ.+ l) (c * d) (λ N → conv (P N) (Q N))
pole-mul {k} {l} {c} {d} {P} {Q} (cp , hp) (cq , hq) = cut , approx
  where
  both : ℕ → ℕ
  both m = cp m ⊔ cq m
  cut : ℕ → ℕ
  cut n = supTo both n
  step₁ : ∀ n N → cut n ≤ N → conv (P N) (Q N) n ≡ conv (scaleS c (Fs k)) (scaleS d (Fs l)) n
  step₁ n N le = conv-cong n {P N} {scaleS c (Fs k)} {Q N} {scaleS d (Fs l)}
       (λ a a≤n → hp a N (ℕP.≤-trans (ℕP.m≤m⊔n _ _) (ℕP.≤-trans (≤-supTo both n a≤n) le)))
       (λ a a≤n → hq a N (ℕP.≤-trans (ℕP.m≤n⊔m _ _) (ℕP.≤-trans (≤-supTo both n a≤n) le)))
  step₂ : ∀ n → conv (scaleS c (Fs k)) (scaleS d (Fs l)) n ≡ (c * d) * Fs (k ℕ.+ l) n
  step₂ n = trans (conv-scaleˡ c (Fs k) (scaleS d (Fs l)) n)
    (trans (cong (c *_) (conv-scaleʳ d (Fs k) (Fs l) n))
      (trans (cong (λ v → c * (d * v)) (Fs-conv k l n)) (sym (ℤP.*-assoc c d (Fs (k ℕ.+ l) n)))))
  approx : Approx (k ℕ.+ l) (c * d) cut (λ N → conv (P N) (Q N))
  approx n N le = trans (step₁ n N le) (step₂ n)

pole-one : Pole 0 1ℤ (λ _ → one)
pole-one = (λ _ → 0) , λ { zero N _ → refl ; (suc n) N _ → refl }

------------------------------------------------------------------------
-- Laurent coefficient functions of the two expansions

-- The coefficient of X^n, and 0 for negative degrees.
natAt : Series → ℤ → ℤ
natAt P (+ n)    = P n
natAt P -[1+ _ ] = 0ℤ

natCut : (ℕ → ℕ) → ℤ → ℕ
natCut cut (+ n)    = cut n
natCut cut -[1+ _ ] = 0

-- Expansion at zero: the series itself.
fwdEmbed : Series → ℤ → ℤ
fwdEmbed P s = natAt P s

fwdCut : (ℕ → ℕ) → ℤ → ℕ
fwdCut = natCut

-- Expansion at infinity of a pole of order k: (−1)^k X^(−k) P(X⁻¹).
revEmbed : ℕ → Series → ℤ → ℤ
revEmbed k P s = -1ℤ ^ k * natAt P (- s - + k)

revCut : (ℕ → ℕ) → ℕ → ℤ → ℕ
revCut cut k s = natCut cut (- s - + k)

private
  F-negative : ∀ k n → F k -[1+ n ] ≡ 0ℤ
  F-negative zero    n = refl
  F-negative (suc k) n = refl

embed-forward : ∀ {k c cut P} → Approx k c cut P → ∀ s N → fwdCut cut s ≤ N →
  fwdEmbed (P N) s ≡ c * F k s
embed-forward h (+ n)    N le = h n N le
embed-forward {k} {c} h -[1+ n ] N le = sym (trans (cong (c *_) (F-negative k n)) (ℤP.*-zeroʳ c))

private
  rev-at : ∀ k c P u N (t : ℤ) → natCut u t ≤ N → (∀ n → u n ≤ N → P n ≡ c * Fs k n) →
    -1ℤ ^ k * natAt P t ≡ c * (-1ℤ ^ k * F k t)
  rev-at k c P u N (+ n) le h = trans (cong (-1ℤ ^ k *_) (h n le))
    (solve 3 (λ a b x → a :* (b :* x) := b :* (a :* x)) refl (-1ℤ ^ k) c (F k (+ n)))
  rev-at k c P u N -[1+ n ] le h = trans (ℤP.*-zeroʳ (-1ℤ ^ k))
    (sym (trans (cong (λ v → c * (-1ℤ ^ k * v)) (F-negative k n)) (trans (cong (c *_) (ℤP.*-zeroʳ (-1ℤ ^ k))) (ℤP.*-zeroʳ c))))

embed-reverse : ∀ {k c cut P} → Approx k c cut P → ∀ s N → revCut cut k s ≤ N →
  revEmbed k (P N) s ≡ c * R k s
embed-reverse {k} {c} {cut} {P} h s N le =
  rev-at k c (P N) cut N (- s - + k) le (λ n le′ → h n N le′)

------------------------------------------------------------------------
-- Weights of matchings in a signature

record Sig (X : Set) : Set where
  field
    unit : X
    mul  : X → X → X
    neg  : X → X

ℤSig : Sig ℤ
ℤSig = record { unit = 1ℤ ; mul = _*_ ; neg = -_ }

SeriesSig : Sig Series
SeriesSig = record { unit = one ; mul = conv ; neg = negS }

module Weight {X : Set} (S : Sig X) where
  open Sig S

  -- (-1)^n
  sp : ℕ → X
  sp zero    = unit
  sp (suc n) = neg (sp n)

  -- (-1)^j for the deletion of position j.
  sgn : ∀ {y r r′} → Del y r r′ → X
  sgn here      = unit
  sgn (there d) = neg (sgn d)

  -- Each matched pair (x, y) contributes (-1)^|l'| (-1)^j κ x y.
  weight : (ℕ → ℕ → X) → ∀ {l r ρ} → Matching l r ρ → X
  weight κ nil = unit
  weight κ (skip M) = weight κ M
  weight κ (pair {x} {y} {l} d M) = mul (mul (sp (length l)) (mul (sgn d) (κ x y))) (weight κ M)

module Estimate {X : Set} (S : Sig X) (Rel : ℕ → ℤ → (ℕ → X) → Set)
  (hone : Rel 0 1ℤ (λ _ → Sig.unit S))
  (hneg : ∀ {k c f} → Rel k c f → Rel k (- c) (λ N → Sig.neg S (f N)))
  (hmul : ∀ {k l c d f g} → Rel k c f → Rel l d g → Rel (k ℕ.+ l) (c * d) (λ N → Sig.mul S (f N) (g N)))
  where
  private
    module WX = Weight S
    module WZ = Weight ℤSig

  rel-sp : ∀ n → Rel 0 (WZ.sp n) (λ _ → WX.sp n)
  rel-sp zero    = hone
  rel-sp (suc n) = hneg (rel-sp n)

  rel-sgn : ∀ {y r r′} (d : Del y r r′) → Rel 0 (WZ.sgn d) (λ _ → WX.sgn d)
  rel-sgn here      = hone
  rel-sgn (there d) = hneg (rel-sgn d)

  -- Lean `weight_product_estimate`.
  weight-product-estimate : ∀ (num : ℕ → ℕ → ℤ) (kern : ℕ → ℕ → ℕ → X) →
    (∀ x y → Rel (x ℕ.+ y ℕ.+ 1) (num x y) (λ N → kern N x y)) →
    ∀ {l r ρ} (M : Matching l r ρ) → Rel (pole M) (WZ.weight num M) (λ N → WX.weight (kern N) M)
  weight-product-estimate num kern hatom nil      = hone
  weight-product-estimate num kern hatom (skip M) = weight-product-estimate num kern hatom M
  weight-product-estimate num kern hatom (pair {x} {y} {l} d M) =
    hmul (hmul (rel-sp (length l)) (hmul (rel-sgn d) (hatom x y))) (weight-product-estimate num kern hatom M)

module SeriesEstimate = Estimate SeriesSig Pole pole-one
  (λ {k} {c} {P} h → pole-neg {k} {c} {P} h)
  (λ {k} {l} {c} {d} {P} {Q} hp hq → pole-mul {k} {l} {c} {d} {P} {Q} hp hq)
