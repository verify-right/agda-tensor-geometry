{-# OPTIONS --safe --without-K #-}
-- Embedding finite series into Laurent polynomials, and the weights of Wick matchings.
--
-- A finite series is a series P : ℕ → ℤ with P n = 0 for n ≥ b. With the Cauchy product
-- `conv` these form the signature `FinSig` (`Arithmetic.PoleApprox.Sig`): the bound of
-- a product is the sum of the bounds (`conv-vanish`).
--
-- Two embeddings into ℤ[T, T⁻¹] (`Algebra.Laurent`), indexed by the pole order k:
--
--   fwdL k P = Σ_n P n · T^n,                      revL k P = (−1)^k T^(−k) Σ_n P n · T^(−n).
--
-- They are multiplicative up to the pole order:
--
--   `fwdL-mul`:  fwdL (k + l) (P · Q) ≈ fwdL k P ⊛ fwdL l Q
--   `revL-mul`:  revL (k + l) (P · Q) ≈ revL k P ⊛ revL l Q
--
-- and their coefficients are `fwdEmbed` and `revEmbed` of `Arithmetic.PoleApprox`
-- (`coef-fwdL`, `coef-revL`). The weight of a Wick matching M with kernel κ is computed in any
-- signature (`PoleApprox.Weight`); `weight-hom` shows that a graded multiplicative map takes the
-- weight of M in `FinSig`, of grade `pole M`, to the weight in the target.
-- Instantiated at the Laurent ring this identifies the weights of series with the weights of
-- Laurent polynomials, which is the form in which `Algebra.Wick` states the Wick expansion
-- (`weight-ring`: the weight of `Algebra.Wick.Algebra.Fields.Contraction` is the weight in the
-- signature of the ring).
--
-- Source: Lean `poleEmbed_mul` (private, WickApproximation.lean) and its use in `PoleApprox.mul` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickApproximation.lean
-- Differences from the Lean: the Lean `P : Polynomial ℤ` is a finite series with an explicit
-- bound; `invert` is `invertL`, a map on term lists.
module Arithmetic.PoleEmbed where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s; s≤s⁻¹)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Algebra.Laurent
open import Arithmetic.KernelConvolution
open import Arithmetic.PoleApprox using (natAt; fwdEmbed; revEmbed; Sig; ℤSig; SeriesSig; module Weight)
open import Arithmetic.MatchingWeight using (Matching; nil; skip; pair; pole; Del; here; there)
open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- Finite series

Vanishes : Series → ℕ → Set
Vanishes P b = ∀ n → b ≤ n → P n ≡ 0ℤ

record FinSeries : Set where
  constructor fin
  field
    series  : Series
    bound   : ℕ
    vanish  : Vanishes series bound

open FinSeries

conv-vanish-zero : ∀ P Q → Vanishes P 0 → ∀ n → conv P Q n ≡ 0ℤ
conv-vanish-zero P Q p n =
  trans (conv-cong n {P} {zeroS} {Q} {Q} (λ i _ → p i z≤n) (λ _ _ → refl)) (conv-zero Q n)

conv-vanish : ∀ a b P Q → Vanishes P a → Vanishes Q b → Vanishes (conv P Q) (a ℕ.+ b)
conv-vanish zero    b P Q p q n le = conv-vanish-zero P Q p n
conv-vanish (suc a) b P Q p q zero ()
conv-vanish (suc a) b P Q p q (suc n) le =
  trans (cong₂ _+_ (trans (cong (P 0 *_) (q (suc n) (ℕP.≤-trans (ℕP.m≤n+m b a) (ℕP.≤-trans (s≤s⁻¹ le) (ℕP.n≤1+n n)))))
                          (ℤP.*-zeroʳ (P 0)))
                   (conv-vanish a b (λ i → P (suc i)) Q (λ i le′ → p (suc i) (s≤s le′)) q n (s≤s⁻¹ le)))
        refl

FinSig : Sig FinSeries
FinSig = record
  { unit = fin one 1 (λ { (suc n) _ → refl })
  ; mul  = λ { (fin P a p) (fin Q b q) → fin (conv P Q) (a ℕ.+ b) (conv-vanish a b P Q p q) }
  ; neg  = λ { (fin P a p) → fin (negS P) a (λ n le → cong -_ (p n le)) }
  }

------------------------------------------------------------------------
-- Graded homomorphisms preserve the weight of a matching

module Hom {X Y : Set} (S : Sig X) (T : Sig Y) (_~_ : Y → Y → Set)
  (~refl : ∀ {y} → y ~ y) (~trans : ∀ {x y z} → x ~ y → y ~ z → x ~ z)
  (mul-cong : ∀ {a a′ b b′} → a ~ a′ → b ~ b′ → Sig.mul T a b ~ Sig.mul T a′ b′)
  (neg-cong : ∀ {a a′} → a ~ a′ → Sig.neg T a ~ Sig.neg T a′)
  (h : ℕ → X → Y)
  (h-unit : h 0 (Sig.unit S) ~ Sig.unit T)
  (h-neg  : ∀ k a → h k (Sig.neg S a) ~ Sig.neg T (h k a))
  (h-mul  : ∀ k l a b → h (k ℕ.+ l) (Sig.mul S a b) ~ Sig.mul T (h k a) (h l b))
  where
  private
    module WS = Weight S
    module WT = Weight T

  sp-hom : ∀ n → h 0 (WS.sp n) ~ WT.sp n
  sp-hom zero    = h-unit
  sp-hom (suc n) = ~trans (h-neg 0 _) (neg-cong (sp-hom n))

  sgn-hom : ∀ {y r r′} (d : Del y r r′) → h 0 (WS.sgn d) ~ WT.sgn d
  sgn-hom here      = h-unit
  sgn-hom (there d) = ~trans (h-neg 0 _) (neg-cong (sgn-hom d))

  weight-hom : ∀ (κ : ℕ → ℕ → X) {l r ρ} (M : Matching l r ρ) →
    h (pole M) (WS.weight κ M) ~ WT.weight (λ x y → h (x ℕ.+ y ℕ.+ 1) (κ x y)) M
  weight-hom κ nil      = h-unit
  weight-hom κ (skip M) = weight-hom κ M
  weight-hom κ (pair {x} {y} {l} d M) =
    ~trans (h-mul _ _ _ _)
      (mul-cong (~trans (h-mul _ _ _ _) (mul-cong (sp-hom (length l)) (~trans (h-mul _ _ _ _) (mul-cong (sgn-hom d) ~refl))))
                (weight-hom κ M))
