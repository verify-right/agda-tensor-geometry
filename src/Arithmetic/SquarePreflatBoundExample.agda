{-# OPTIONS --safe --without-K #-}
-- Five constant legs, cutoff 0. The zero additive price is unchanged.
module Arithmetic.SquarePreflatBoundExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_; 1ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing; i*j≡0⇒i≡0∨j≡0)
open import Data.Nat.Base using (zero; suc; _≤_; z≤n)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-mono-≤; +-0-commutativeMonoid)
open import Data.Fin.Base using () renaming (zero to fzero)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Algebra.Properties.CommutativeMonoid.Mult +-0-commutativeMonoid using (_×_)
open import Polynomial.ListRing +-*-commutativeRing using (polyRing; const)
private
  R = +-*-commutativeRing
  K = CommutativeRing.commutativeSemiring R
  P = CommutativeRing.commutativeSemiring polyRing
open import Tensor.Finite K using (Tensor; Index)
import Tensor.Finite P as F
open import Arithmetic.ListMapDegeneration R using (laws)
open import Tensor.Coefficients K P using (module Leading)
open Leading laws using (Lead)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.SquarePreflatBound +-0-commutativeMonoid _≤_
  ≤-reflexive ≤-trans +-mono-≤ R

times-zero : ∀ n → n × 0 ≡ 0
times-zero zero = refl
times-zero (suc n) rewrite times-zero n = refl

shape : _
shape = 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []

T : Tensor shape
T _ = + 3

oneM : F.Matrix 1 1
oneM _ _ = const 1ℤ

As : F.Maps shape shape
As = oneM F.∷ (oneM F.∷ (oneM F.∷ (oneM F.∷ (oneM F.∷ F.[]))))

lead : ∀ (x : Index shape) → Lead zero (F.act As (λ i → const (T i)) x) (T x)
lead _ = (λ _ ()) , refl

open Prices counts charge groups z≤n (λ _ → 0)
  (λ _ _ → ≤-reflexive refl)
  (λ _ k _ → ≤-reflexive (times-zero (suc k)))
  (λ _ k → ≤-reflexive (sym (times-zero (suc k))))
  (λ _ _ → z≤n)

ix : Index shape
ix = fzero , fzero , fzero , fzero , fzero , tt

open Five zero As T T lead (λ x y eq → i*j≡0⇒i≡0∨j≡0 x {y} eq) ix (λ ())

same : 0 ≤ 0
same = compared
