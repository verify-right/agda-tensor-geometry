{-# OPTIONS --safe --without-K #-}
-- Counterexample to `Price.compare : price S′ ≤ price S` of
-- Arithmetic.A10Finite.Nest.In, and the correct direction on the same data.
--
-- Data: c = (0,0), ρ = 1, ε = 1, so t = 2, L = (−2,0), R = (2,0), S = {(0,0)}.
-- Price: price Z = 2·max{|x| : (x,y) ∈ Z}. It is monotone under inclusion and
-- satisfies the wire law price {L, R} = 2t = 4. But price S = 0 < 4 = price S′,
-- so price S′ ≤ price S fails. The excess W − price of A.10 is compared
-- instead (Arithmetic.A10Compare.ExcessCompare).
module Arithmetic.A10CompareExample where

open import Arithmetic.A10Finite using (far-set)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; _∷_; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ∣_∣; _⊔_) renaming (_+_ to _+ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- max |x| over the list; 0 for the empty list.
xmax : List Vec → ℚ
xmax [] = 0ℚ
xmax (p ∷ Z) = ∣ proj₁ p ∣ ⊔ xmax Z

price : List Vec → ℚ
price Z = xmax Z +ℚ xmax Z

0≤xmax : ∀ Z → 0ℚ ≤ℚ xmax Z
0≤xmax [] = Q.≤-refl
0≤xmax (p ∷ Z) = Q.≤-trans (Q.0≤∣p∣ (proj₁ p)) (Q.p≤p⊔q ∣ proj₁ p ∣ (xmax Z))

≤xmax : ∀ {Z z} → z ∈ Z → ∣ proj₁ z ∣ ≤ℚ xmax Z
≤xmax {p ∷ Z} (here refl) = Q.p≤p⊔q _ (xmax Z)
≤xmax {p ∷ Z} (there m) = Q.≤-trans (≤xmax m) (Q.p≤q⊔p ∣ proj₁ p ∣ (xmax Z))

xmax-mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → xmax Z ≤ℚ xmax Z′
xmax-mono {[]} {Z′} inc = 0≤xmax Z′
xmax-mono {p ∷ Z} inc = Q.⊔-lub (≤xmax (inc (here refl))) (xmax-mono (λ m → inc (there m)))

-- The price is monotone under inclusion.
price-mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ℚ price Z′
price-mono inc = Q.+-mono-≤ (xmax-mono inc) (xmax-mono inc)

ρ ε cx cy : ℚ
ρ = + 1 ℚ./ 1
ε = + 1 ℚ./ 1
cx = 0ℚ
cy = 0ℚ

0<ρ : 0ℚ <ℚ ρ
0<ρ = toWitness {a? = 0ℚ Q.<? ρ} _

0<ε : 0ℚ <ℚ ε
0<ε = toWitness {a? = 0ℚ Q.<? ε} _

S : List Vec
S = (0ℚ , 0ℚ) ∷ []

-- t = 2, S′ = S ∪ {(−2,0), (2,0)}.
S′ : List Vec
S′ = far-set cx cy ρ 0<ρ S ε 0<ε

t≡2 : farT⁺ ρ ε 0<ε ≡ + 2 ℚ./ 1
t≡2 = refl

-- The wire law holds: price {L, R} = 2t.
wire : price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷
              R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ [])
       ≡ farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε
wire = refl

price-S : price S ≡ 0ℚ
price-S = refl

price-S′ : price S′ ≡ + 4 ℚ./ 1
price-S′ = refl

-- price S′ ≤ price S fails.
not-compare : ¬ (price S′ ≤ℚ price S)
not-compare h = Q.<-irrefl refl (Q.<-≤-trans (toWitness {a? = price S Q.<? price S′} _) h)
