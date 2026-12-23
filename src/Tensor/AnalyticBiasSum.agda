{-# OPTIONS --safe --without-K #-}
-- Zero count of a sum F(x) + G(y) of two multilinear forms on independent variables.
--
-- F : Tensor ds₁, G : Tensor ds₂ with one output coordinate each; (x, y) ↦ F x + G y is the
-- evaluation of the direct sum of the two tensors. Over any finite commutative ring on Fin q
--   #{(x,y) | F x + G y = 0} = Σ_k #{x | F x = k} · #{y | G y = −k}          (`zero-sum`)
-- by `Counting.CountConvolution`. The fibre counts `Dist F k` also satisfy Σ_k Dist F k = N ds
-- (`dist-total`). For q = 2 the convolution is multiplicative in the signed counts
-- (`Tensor.AnalyticBiasF2`); for q > 2 it becomes multiplicative after applying an additive character,
-- which this module does not construct.
-- Reference: Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Tensor.AnalyticBiasSum {q : ℕ} {_+F_ _*F_ : Fin q → Fin q → Fin q} { -F_ : Fin q → Fin q} {0F 1F : Fin q}
  (isF : IsCommutativeRing _≡_ _+F_ _*F_ -F_ 0F 1F) where

import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)
open import Tensor.Index using (Index)
open import Counting.Finite using (Finite; size; to; count; does-⇔)
open import Counting.CountProduct using (finite-×)
open import Counting.CountConvolution
open import Tensor.Index using (Shape)
open import Tensor.AnalyticBias isF
open import Data.Fin.Base using (zero; suc)
open IsCommutativeRing isF using (+-assoc; +-identityˡ; +-congˡ; -‿inverseˡ; -‿inverseʳ)

-- Difference c − a, with the defining equivalence a + b = c ⇔ b = c − a.
sub : Fin q → Fin q → Fin q
sub c a = (-F a) +F c

sub-⇔ : ∀ a b c → (a +F b ≡ c) Function.Bundles.⇔ (b ≡ sub c a)
sub-⇔ a b c = mk⇔
  (λ e → trans (sym (+-identityˡ b)) (trans (cong (_+F b) (sym (-‿inverseˡ a))) (trans (+-assoc (-F a) a b) (cong ((-F a) +F_) e))))
  (λ e → trans (cong (a +F_) e) (trans (sym (+-assoc a (-F a) c)) (trans (cong (_+F c) (-‿inverseʳ a)) (+-identityˡ c))))

open Convolution _+F_ sub sub-⇔ public

-- Number of points of x with F x = k.
Dist : ∀ {ds} → (Index ds → Fin q) → Fin q → ℕ
Dist {ds} T k = count (points ds) (λ x → evalT T x ≟ k)

-- The fibre counts add up to the number of points.
dist-total : ∀ {ds} (T : Index ds → Fin q) → sum {q} (λ k → Dist T k) ≡ N ds
dist-total {ds} T = fibres-total (points ds) (λ x → evalT T x)

-- A one-output map vanishes where its coordinate is 0.
zero-dist : ∀ {ds} (T : Index ds → Fin q) → Zero {w = 1} (λ _ → T) ≡ Dist T 0F
zero-dist {ds} T = sum-cong-≋ {n = size (points ds)} (λ i → cong indicator
  (does-⇔ (λ v → v zero) (λ e o → trans (cong (λ t → evalT T (to (points ds) i)) (fin1 o)) e) (vanishes? {w = 1} (λ _ → T) (to (points ds) i)) (evalT T (to (points ds) i) ≟ 0F)))
  where
  open import Counting.Finite using (indicator)
  open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum-cong-≋)
  fin1 : ∀ (o : Fin 1) → o ≡ zero
  fin1 zero = refl

-- Number of pairs (x, y) with F x + G y = 0: the direct sum of F and G.
ZeroSum : ∀ {ds₁ ds₂} → (Index ds₁ → Fin q) → (Index ds₂ → Fin q) → ℕ
ZeroSum {ds₁} {ds₂} F G = count (finite-× (points ds₁) (points ds₂)) (λ { (x , y) → (evalT F x +F evalT G y) ≟ 0F })

zero-sum : ∀ {ds₁ ds₂} (F : Index ds₁ → Fin q) (G : Index ds₂ → Fin q) →
  ZeroSum F G ≡ sum {q} (λ k → Dist F k * Dist G (sub 0F k))
zero-sum {ds₁} {ds₂} F G = count-convolution (points ds₁) (points ds₂) (evalT F) (evalT G) 0F
