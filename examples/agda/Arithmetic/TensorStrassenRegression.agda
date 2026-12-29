{-# OPTIONS --safe --without-K #-}
-- Regression: the shared asymptotic-price infrastructure on the restriction preorder of
-- order-3 tensors over ℤ (Arithmetic.TensorStrassen.tensorStrassenPreorder) with base class κ = ⟨2⟩.
--   1. Algebra.AsymptoticCostRelation.asymptoticCost and Algebra.CostPinExtensionAsymptotic.pin-extension apply.
--   2. Arithmetic.PolynomialBlockAssembly.polynomial-block-rules applies to P = κ, y = 1, with rule list [].
--   3. natCast reflection makes the preorder nondegenerate: ⟨2⟩ is not below ⟨1⟩.
--   4. Algebra.CostPinTable.pin-table on a two-class diagram with one rule (`PinTableRegression`).
module Arithmetic.TensorStrassenRegression where

open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Algebra.CostSaturation using (CostRelation)
open import Algebra.AsymptoticCostRelation using (asymptoticCost)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (_×_)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Relation.Unary.All as VAll
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl)
open import Arithmetic.TermCoefficient using (NZ; nz-one; nz-mul; nz-add)
open import Arithmetic.PolynomialBlockAssembly using (Ineq; polynomial-block-rules)
open import Algebra.AsymptoticCatalytic using (monotone)
import Arithmetic.MonomialCatalyst
open import Arithmetic.CatalyticMonomial using (multipliers; MultiplierCert; Mono)

R : CommutativeRing _ _
R = +-*-commutativeRing

nontrivial : ¬ (CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))
nontrivial ()

open import Arithmetic.TensorStrassen R nontrivial
open import Arithmetic.TensorRestrictionSemiring (CommutativeRing.commutativeSemiring R) 3 using (tensorSemiring)
open import Arithmetic.TensorStrassenNat (CommutativeRing.commutativeSemiring R) using (_≲_)

open CommutativeSemiring tensorSemiring using (1#; Carrier)
open IsStrassenPreorder tensorStrassenPreorder

κ : Carrier
κ = natCast tensorSemiring 2

-- 1. The instances.
open import Algebra.CostPinExtensionAsymptotic using (pin-extension)

price : CostRelation _ _
price = asymptoticCost tensorSemiring tensorStrassenPreorder κ

-- 3. natCast n ≲ natCast m forces n ≤ m, so ⟨2⟩ is not below ⟨1⟩ (generic helper, then instance).
strict : ∀ {n m} → m ℕ.< n → natCast tensorSemiring n ≲ natCast tensorSemiring m → ⊥
strict m<n h = ℕP.<⇒≱ m<n (natCast-reflects h)

not-≲ : natCast tensorSemiring 2 ≲ natCast tensorSemiring 1 → ⊥
not-≲ = strict {2} {1} (s≤s (s≤s z≤n))

-- 2. polynomial-block-rules with no rules.
nzκ : NZ tensorSemiring tensorStrassenPreorder zero-least κ
nzκ = lift (≲-trans (≲-reflexive (CommutativeSemiring.sym tensorSemiring (CommutativeSemiring.+-identityʳ tensorSemiring 1#)))
  (natCast-monotone {1} {2} (s≤s z≤n)))

X : Vec Carrier 1
X = κ ∷ []

nzX : VAll.All (NZ tensorSemiring tensorStrassenPreorder zero-least) X
nzX = nzκ VAll.∷ VAll.[]

module MC = Arithmetic.MonomialCatalyst tensorSemiring (λ a b → b ≲ a)
open CommutativeSemiring tensorSemiring using (_≈_; +-identityʳ)
  renaming (sym to ≈sym; trans to ≈trans)

rules : List (MC.Rule (monotone tensorSemiring tensorStrassenPreorder) (NZ tensorSemiring tensorStrassenPreorder zero-least)
  (nz-one tensorSemiring tensorStrassenPreorder zero-least) (nz-mul tensorSemiring tensorStrassenPreorder zero-least)
  (nz-add tensorSemiring tensorStrassenPreorder zero-least) X)
rules = []

ps : List (ℕ × Mono 1)
ps = (1 , (1 ∷ [])) ∷ []

v : Mono 1
v = 1 ∷ []

cert : MultiplierCert (map MC.Rule.rel rules) (1 ∷ []) v
cert = multipliers 0 [] [] refl

-- 1 ≈ ⟨A′⟩ forces A′ ≤ 1 and 1 ≤ A′.
nat-le : ∀ {A′} → 1# ≈ natCast tensorSemiring A′ → A′ ℕ.≤ 1
nat-le {A′} p = natCast-reflects {A′} {1}
  (≲-trans (≲-reflexive (≈sym p)) (≲-reflexive (≈sym (+-identityʳ 1#))))

nat-ge : ∀ {B′} → 1# ≈ natCast tensorSemiring B′ → 1 ℕ.≤ B′
nat-ge {B′} p = natCast-reflects {1} {B′}
  (≲-trans (≲-reflexive (+-identityʳ 1#)) (≲-reflexive p))

ineq : Ineq tensorSemiring tensorStrassenPreorder zero-least X nzX rules ps 1 (1 ∷ []) cert
ineq A′ B′ pa pb = ℕP.≤-trans (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.*-identityʳ A′)) (nat-le pa))
  (ℕP.≤-trans (nat-ge pb) (ℕP.≤-reflexive (≡.sym (ℕP.*-identityʳ B′))))

result = polynomial-block-rules tensorSemiring tensorStrassenPreorder zero-least X nzX rules (λ ())
  ps (s≤s z≤n ∷ []) 1 (s≤s z≤n) v 1 ((cert , ineq) ∷ [])

-- 4. Algebra.CostPinTable.pin-table on the tensor Strassen preorder, with base class κ = ⟨2⟩.
--    Classes 0 = 1 and 1 = κ; distinguished class κ with lower bound L = 1 (Algebra.AsymptoticNatCastLowerBound,
--    which rests on natCast-reflects); every class has some price (price-exists, from `bounded`); listed upper costs 0 and 1; the sum κ = 1 · κ; one rule "the price of κ is at
--    most 1 plus the price of the premise 1", valid for every catalyst by price-add.  `pin-table` returns a
--    support, winners and an exact rational solution of the system.
module PinTableRegression where
  open import Algebra.AsymptoticNatCastLowerBound tensorSemiring tensorStrassenPreorder
    using (price-nonneg; price-κ-lb; price-exists)
  open import Algebra.CostSatLift (CommutativeSemiring.*-commutativeMonoid tensorSemiring) price using (lb-lift)
  open import Algebra.CostPinTable (CommutativeSemiring.*-commutativeMonoid tensorSemiring) price
  open import Arithmetic.PinTableSystem using (Diagram; Rule)
  open import Data.Fin.Base using (Fin; zero; suc)
  open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_)
  open import Data.Rational.Properties using (≤-reflexive; +-identityˡ; *-identityʳ)
  open import Relation.Binary.PropositionalEquality.Core using (sym)
  open import Data.List.Relation.Unary.Any using (here; there)
  open import Algebra.AsymptoticComparison using (asymptotic-refl)
  open import Algebra.StrassenPreorder using (pow)

  open CommutativeSemiring tensorSemiring using (*-identityˡ; _*_; *-cong)
    renaming (sym to semiring-sym; refl to ≈refl)
  open CostRelation price using () renaming (C to Price; unit to price-unit; cong to price-cong; add to price-add; up to price-up)

  xs : Fin 2 → Carrier
  xs zero = 1#
  xs (suc zero) = κ

  rule : Rule 2
  rule = record { k = 1 ; xi = suc zero ; r = 1ℚ ; yi = λ _ → zero ; ss = λ _ → 0ℚ }

  D : Diagram 2
  D = record
    { i0 = zero ; iD = suc zero ; L = 1ℚ
    ; highs = (zero , 0ℚ) ∷ (suc zero , 1ℚ) ∷ []
    ; sums = (zero , suc zero , suc zero) ∷ []
    ; rules = rule ∷ [] }

  -- κ has price 1: κ¹ ≲ κ¹.
  price-κ : Price κ 1ℚ
  price-κ = 1 , 0 , ≤-reflexive (sym (*-identityʳ (1ℚ +ℚ 0ℚ))) , asymptotic-refl tensorSemiring isPreorder mul-mono {pow tensorSemiring κ 1}

  rule-valid : ∀ w t → (∀ (i : Fin 1) → Price (1# * w) (0ℚ +ℚ t)) → Price (κ * w) (1ℚ +ℚ t)
  rule-valid w t h = price-add price-κ (price-up (price-cong (*-identityˡ w) (h zero)) (≤-reflexive (+-identityˡ t)))

  input : Input xs D
  input = record
    { cost0 = price-exists
    ; unitEq = ≈refl
    ; ulb0 = lb-lift (λ u h → price-nonneg h)
    ; Dlb0 = lb-lift (λ u h → price-κ-lb h)
    ; highOk = λ { (here refl) → price-unit ; (there (here refl)) → price-κ ; (there (there ())) }
    ; sumOk = λ { (here refl) → semiring-sym (*-identityˡ κ) ; (there ()) }
    ; ruleOk = λ { (here refl) → rule-valid ; (there ()) }
    }

  table = pin-table xs D input
