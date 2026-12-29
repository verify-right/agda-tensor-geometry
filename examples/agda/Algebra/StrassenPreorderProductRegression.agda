{-# OPTIONS --safe --without-K #-}
-- Regression: the shared asymptotic-price infrastructure on the non-degenerate Strassen
-- preorder ℕ × ℕ (Algebra.StrassenPreorderProduct) with base class κ = (2,1), 1 ≲ κ.
--   1. Algebra.CostPinExtensionAsymptotic and Algebra.AsymptoticCostRelation.asymptoticCost apply.
--   2. Arithmetic.TermCoefficient.termChoice applies with NZ k = 1 ≲ k (empty rule list, n = 0).
--   3. (3,1) has price 2 for κ, since (3,1) ≲ κ²; (1,0) has price 0.  The incomparability of (1,0)
--      and (0,1) is not changed by pricing.
module Algebra.StrassenPreorderProductRegression where

open import Algebra.StrassenPreorderProduct
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticCostRelation using (asymptoticCost)
open import Algebra.SubexponentialConstant using (subexp-const)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base using ([])
open import Data.List.Relation.Unary.All using ([])
import Data.Vec.Relation.Unary.All as VAll
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_)
open import Data.Rational.Properties using (≤-reflexive)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst₂)
open import Arithmetic.TermCoefficient using (NZ; nz-one; termChoice)
open import Arithmetic.CatalyticMonomial using (multipliers)

open CommutativeSemiring ℕ² using (_*_; 1#; _+_; *-cong; *-identityˡ; +-identityʳ; Carrier)
  renaming (sym to ≈sym; trans to ≈trans)
open IsStrassenPreorder isStrassenPreorder

κ : Carrier
κ = 2 , 1

-- 1. The instances.
open import Algebra.CostPinExtensionAsymptotic using (pin-extension)

price : CostRelation _ _
price = asymptoticCost ℕ² isStrassenPreorder κ

open CostRelation price using () renaming (C to Price)

-- x ≲ y gives asymptotic x ≲ y with constant 1.
≲-AL : ∀ {x y} → x ≲ y → AsymptoticLe ℕ² isPreorder mul-mono x y
≲-AL {x} {y} h = (λ _ → 1) , subexp-const 1 (s≤s z≤n) ,
  λ n _ → ≲-trans (pw n) (≲-reflexive (≈sym (≈trans (*-cong (+-identityʳ 1#) (refl , refl)) (*-identityˡ _))))
  where
  pw : ∀ n → pow ℕ² x n ≲ pow ℕ² y n
  pw zero = ≲-refl
  pw (suc n) = mul-mono h (pw n)

-- 3. Prices.  Price x r = Σ p q, p ≤ (q+1) r and x^(q+1) ≲ κ^p asymptotically.
2ℚ : ℚ
2ℚ = 1ℚ +ℚ 1ℚ

-- (3,1) ≲ (4,1) = κ², so (3,1) has price 2 (p = 2, q = 0).
price-3,1 : Price (3 , 1) 2ℚ
price-3,1 = 2 , 0 , ≤-reflexive refl , ≲-AL (s≤s (s≤s (s≤s z≤n)) , ≤-refl′)
  where ≤-refl′ = s≤s z≤n -- 1 ≤ 1 (second coordinate of (3,1)·1 against κ·(κ·1))

-- (1,0) ≲ 1 = κ⁰, so (1,0) has price 0 (and so has (0,1)); the classes remain incomparable.
price-1,0 : Price (1 , 0) 0ℚ
price-1,0 = 0 , 0 , ≤-reflexive refl , ≲-AL (s≤s z≤n , z≤n)

-- The price 2 is not an order fact about κ: (3,1) ≲ κ fails, (3,1) ≲ κ² holds.
not-≲ : ((3 , 1) ≲ κ) → ⊥
not-≲ (s≤s (s≤s ()) , _)

-- 2. termChoice with NZ k = 1 ≲ k.
0-least : ∀ b → CommutativeSemiring.0# ℕ² ≲ b
0-least b = z≤n , z≤n


nz-κ : NZ ℕ² isStrassenPreorder 0-least κ
nz-κ = lift (s≤s z≤n , s≤s z≤n)

-- (0,1) is not nonzero: 1 ≰ 0 in the first coordinate.
nz-0,1 : NZ ℕ² isStrassenPreorder 0-least (0 , 1) → ⊥
nz-0,1 (lift (() , _))

-- The trivial certificate (no rules, no catalysts): x = y = (1,1), coefficients 1 = ⟨1⟩.
one-nat : ∀ {A′ : ℕ} → (1 ≡ proj₁ (natCast ℕ² A′)) → A′ ≡ 1
one-nat {A′} p = sym (trans p (proj₁ (cast A′)))

h-nat : ∀ A′ B′ → 1 ≡ proj₁ (natCast ℕ² A′) → 1 ≡ proj₁ (natCast ℕ² B′) → A′ ℕ.* 1 ℕ.^ 1 ℕ.≤ B′ ℕ.* 1 ℕ.^ 1
h-nat A′ B′ p q with one-nat {A′} p | one-nat {B′} q
... | refl | refl = s≤s z≤n

choice : _
choice = termChoice ℕ² isStrassenPreorder 0-least [] VAll.[] [] (λ ()) {1#} {1#} [] [] (multipliers 0 [] [] refl)
  {a = 1#} {b = 1#} {α = 1} {β = 1} (nz-one ℕ² isStrassenPreorder 0-least)
  (refl , refl) (refl , refl) (refl , refl) (refl , refl)
  (λ A′ B′ (p , _) (q , _) → h-nat A′ B′ p q)
