{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.RadicalTowerOrder and Arithmetic.OrderedDomainLength.
--
-- K = ℚ[√2][√5]. The independence hypotheses are that 2, 5 and 2·5 are not
-- rational squares. The vectors (1,1), (0,1) and (1,2) have the lengths √2,
-- 1 and √5 = ‖(1,1) + (0,1)‖, and Minkowski's inequality reads √5 ≤ √2 + 1.
-- No single ℚ[√d] contains both √2 and √5 (Arithmetic.RadicalLength).
module Arithmetic.RadicalTowerOrderExample where

open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength
open import Arithmetic.RadicalIndep using (indep-ℚ)
open import Arithmetic.RadicalIndepExample using (sqrt2-irrational)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder
open import Arithmetic.RadicalIrrStep using (Irr)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.Squarefree using (sf; sf-squarefree)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; NonNegative) renaming (_*_ to _*ℚ_; _+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness; True)

two five : ℚ
two = ℕ→ℚ (sf 2 (λ ()))
five = ℕ→ℚ (sf 5 (λ ()))

irr5 : Irr ℚ-domain five
irr5 = indep-ℚ (sf-squarefree 5 (λ ())) (λ ()) (λ ())

irr10 : Irr ℚ-domain (two *ℚ five)
irr10 = indep-ℚ (sf-squarefree 10 (λ ())) (λ ()) (λ ())

pos2 : Pos two
pos2 = Q.nonNegative⁻¹ two {{_}} , λ ()

pos5 : Pos five
pos5 = Q.nonNegative⁻¹ five {{_}} , λ ()

good : Good (five ∷ two ∷ [])
good = (tt , pos2 , sqrt2-irrational) , (pos5 , (irr5 , irr10))

T : Level (five ∷ two ∷ [])
T = tower (five ∷ two ∷ []) good

open Level T
module L = Lengths K embedding
open Embedding embedding using (ι)
open OrderedDomain K using (Carrier; _+_; _*_; 0#; _≤_)
open Lemmas K using (_≤?_)

-- Elements of K are pairs of elements of ℚ[√2], themselves pairs of rationals.
s2 s5 one : Carrier
s2 = (0ℚ , 1ℚ) , (0ℚ , 0ℚ)
s5 = (0ℚ , 0ℚ) , (1ℚ , 0ℚ)
one = ι 1ℚ

-- √2 and √5 square to ι 2 and ι 5.
s2-square : s2 * s2 ≡ ι two
s2-square = refl

s5-square : s5 * s5 ≡ ι five
s5-square = refl

nn : ∀ a → True (0# ≤? a) → 0# ≤ a
nn a t = toWitness t

len₁ : L.IsLenK (1ℚ , 1ℚ) s2
len₁ = L.mkLen (nn s2 tt) refl

len₂ : L.IsLenK (0ℚ , 1ℚ) one
len₂ = L.mkLen (nn one tt) refl

len₃ : L.IsLenK (1ℚ +ℚ 0ℚ , 1ℚ +ℚ 1ℚ) s5
len₃ = L.mkLen (nn s5 tt) refl

-- Minkowski: ‖(1,2)‖ = ‖(1,1) + (0,1)‖ ≤ ‖(1,1)‖ + ‖(0,1)‖, that is √5 ≤ √2 + 1.
minkowski : s5 ≤ s2 + one
minkowski = LengthLaws.len-triangle L.lengths len₁ len₂ len₃
