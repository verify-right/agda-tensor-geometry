{-# OPTIONS --safe --without-K #-}
-- The constant tensor 3 has leading degree 1 under multiplication by X.
-- The zero additive price is unchanged by that degeneration.
module Arithmetic.PreflatDegenerationExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_; 1ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing; i*j≡0⇒i≡0∨j≡0)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-mono-≤; +-0-commutativeMonoid)
open import Data.Fin.Base using () renaming (zero to fzero)
open import Data.List.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.CommutativeMonoid.Mult +-0-commutativeMonoid using (_×_)
open import Polynomial.ListRing +-*-commutativeRing
  using (polyRing; const; coeff; X; _*ₚ_; _≈ₚ_; ≈-refl; coeffs)
private
  R = +-*-commutativeRing
  K = CommutativeRing.commutativeSemiring R
  P = CommutativeRing.commutativeSemiring polyRing
open CommutativeRing R using (_*_; zeroʳ)
open import Tensor.Finite K using (Tensor)
import Tensor.Finite P as F
open import Tensor.Zero K using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops K using (power)
open import Arithmetic.ListMapDegeneration R using (laws)
open import Tensor.Coefficients K P using (module Laws; module Leading)
open Laws laws using (constant)
open Leading laws using (Lead)
open import Arithmetic.NonzeroTensorPower K as NZ
open NZ.Powers (λ x y eq → i*j≡0⇒i≡0∨j≡0 x {y} eq)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)

mul : ∀ a b → const (a * b) ≈ₚ (const a *ₚ const b)
mul a b = coeffs proof
  where
  proof : ∀ n → coeff (const (a * b)) n ≡ coeff (const a *ₚ const b) n
  proof zero = sym (constant a (const b) zero)
  proof (suc i) = sym (trans (constant a (const b) (suc i)) (zeroʳ a))

open import Arithmetic.PreflatDegeneration +-0-commutativeMonoid _≤_
  ≤-reflexive ≤-trans +-mono-≤ K P laws ≈-refl mul

times-zero : ∀ n → n × 0 ≡ 0
times-zero zero = refl
times-zero (suc n) rewrite times-zero n = refl

T : Tensor (1 ∷ 1 ∷ [])
T _ = + 3

B : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
B = (λ _ _ → X) F.∷ ((λ _ _ → const 1ℤ) F.∷ F.[])

lead : ∀ x → Lead 1 (F.act B (λ i → const (T i)) x) (T x)
lead _ = (λ { zero _ → refl ; (suc _) (s≤s ()) }) , refl

alive : ∀ k → ¬ IsZero (power T (suc k))
alive k = present (powered T (fzero , fzero , tt) three k)
  where
  three : ¬ (T (fzero , fzero , tt) ≡ + 0)
  three ()

open Prices counts charge groups z≤n (λ _ → 0)
  (λ _ _ → ≤-reflexive refl)
  (λ _ k _ → ≤-reflexive (times-zero (suc k)))
  (λ _ k → ≤-reflexive (sym (times-zero (suc k))))
  (λ _ _ → z≤n)

same : 0 ≤ 0
same = monotone B T T lead alive
