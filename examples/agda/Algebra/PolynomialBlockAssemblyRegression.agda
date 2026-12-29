{-# OPTIONS --safe --without-K #-}
-- Regression: Arithmetic.PolynomialBlockAssembly.polynomial-block-rules on the Strassen semiring ℕ × ℕ
-- (Algebra.StrassenPreorderProduct) with a non-empty rule list.
--   X = κ = (2,1) (nonzero: 1 ≲ κ),   rule  1·X¹ ≳ 1·X⁰  (that is 1 ≲ κ),
--   P = X (one term, α = 1, u = (1)),   y = 1·X⁰ = 1,   n = 1.
-- The certificate Σ k p + m v = Σ k q + m u is  1·(1) + 1·(0) = 1·(0) + 1·(1)  (k = 1, m = 1);
-- its coefficients A = B = 1 satisfy A·β ≤ B·ncoef = 1.  The result is  Cat (P¹) (1·y).
module Algebra.PolynomialBlockAssemblyRegression where

open import Algebra.StrassenPreorderProduct
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Relation.Unary.All as VAll
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Arithmetic.TermCoefficient using (NZ; nz-one; nz-mul; nz-add)
import Arithmetic.MonomialCatalyst
open import Arithmetic.CatalyticMonomial using (multipliers; MultiplierCert; Mono)
open import Arithmetic.PolynomialBlockAssembly using (Ineq; polynomial-block-rules)
open import Algebra.AsymptoticCatalytic using (monotone)

open CommutativeSemiring ℕ² using (1#; Carrier)
open IsStrassenPreorder isStrassenPreorder

0-least : ∀ b → CommutativeSemiring.0# ℕ² ≲ b
0-least b = z≤n , z≤n

κ : Carrier
κ = 2 , 1

X : Vec Carrier 1
X = κ ∷ []

nzκ : NZ ℕ² isStrassenPreorder 0-least κ
nzκ = lift (s≤s z≤n , s≤s z≤n)

nzX : VAll.All (NZ ℕ² isStrassenPreorder 0-least) X
nzX = nzκ VAll.∷ VAll.[]

module MC = Arithmetic.MonomialCatalyst ℕ² (λ a b → b ≲ a)

rule : MC.Rule (monotone ℕ² isStrassenPreorder) (NZ ℕ² isStrassenPreorder 0-least) (nz-one ℕ² isStrassenPreorder 0-least)
         (nz-mul ℕ² isStrassenPreorder 0-least) (nz-add ℕ² isStrassenPreorder 0-least) X
rule = record { a = 1# ; b = 1# ; rel = (1 ∷ []) , (0 ∷ []) ; nza = nz-one ℕ² isStrassenPreorder 0-least
              ; holds = (s≤s z≤n , s≤s z≤n) }

rules : List (MC.Rule (monotone ℕ² isStrassenPreorder) (NZ ℕ² isStrassenPreorder 0-least) (nz-one ℕ² isStrassenPreorder 0-least)
         (nz-mul ℕ² isStrassenPreorder 0-least) (nz-add ℕ² isStrassenPreorder 0-least) X)
rules = rule ∷ []

ps : List (ℕ × Mono 1)
ps = (1 , (1 ∷ [])) ∷ []

v : Mono 1
v = 0 ∷ []

-- Certificate of  x^(1) ≼ x^(0)  from the single rule.
cert : MultiplierCert (map MC.Rule.rel rules) (1 ∷ []) (0 ∷ [])
cert = multipliers 0 ((1 , (1 ∷ []) , (0 ∷ [])) ∷ []) (here refl ∷ []) refl

one-nat : ∀ {A′ : ℕ} → (1 ≡ proj₁ (natCast ℕ² A′)) → A′ ≡ 1
one-nat {A′} p = sym (trans p (proj₁ (cast A′)))

ineq : Ineq ℕ² isStrassenPreorder 0-least X nzX rules ps 1 (1 ∷ []) cert
ineq A′ B′ (p , _) (q , _) with one-nat {A′} p | one-nat {B′} q
... | refl | refl = s≤s z≤n

result = polynomial-block-rules ℕ² isStrassenPreorder 0-least X nzX rules
  (λ { (here refl) → 1 , 1 , (refl , refl) , (refl , refl) }) ps (s≤s z≤n ∷ []) 1 (s≤s z≤n) v 1 ((cert , ineq) ∷ [])
