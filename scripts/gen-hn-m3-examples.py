import sys
MODE=sys.argv[1] if len(sys.argv)>1 else 'weighted'
E=['O','A','B','C','T']
def join(x,y):
    if x==y: return x
    if x=='O': return y
    if y=='O': return x
    return 'T'
def meet(x,y):
    if x==y: return x
    if x=='T': return y
    if y=='T': return x
    return 'O'
val={'O':0,'A':1,'B':1,'C':1,'T':2}
D={'O':0,'A':3,'B':1,'C':1,'T':5} if MODE=='weighted' else {'O':0,'A':1,'B':1,'C':1,'T':3}
leq=lambda x,y: meet(x,y)==x
o=['''{-# OPTIONS --safe --without-K #-}
-- Harder–Narasimhan filtration of F₂² for the weights (3/5, 1/5, 1/5) on the three lines.
-- Degree D(x) = 5 Σ_ℓ w_ℓ dim (x ∧ ℓ) = 3 dim(x∧A) + dim(x∧B) + dim(x∧C), rank = dim:
--   D(0)=0, D(A)=3, D(B)=D(C)=1, D(T)=5.  D is supermodular (checked case by case below).
-- Slopes from 0: A has 3, B and C have 1, T has 5/2, so A is the greatest maximal-slope subobject;
-- then [A,T] has slope 2 < 3 and is semistable. The HN filtration is 0 < A < T with slopes 3, 2,
-- i.e. grades 3/5 and 2/5 after dividing by 5. This is the Cornut example (finite experiment),
-- here computed by the verified scan (`HN.FiniteProducer.producer`) and `HN.Series.hn`.
module HN.M3Example where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (_≤?_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Lattice.M3Example
open import Relation.Binary.Lattice.Bundles using (module Lattice)
open Lattice L using (_≤_)
import HN.FiniteProducer
import HN.Series
open import Lattice.Valued L using (Strict)
open import Lattice.Valued L using (module Valuation)

D : M3 → ℤ''']
for x in E: o.append(f"D {x} = + {D[x]}")
o.append("")
o.append("D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)")
for x in E:
    for y in E:
        o.append(f"D-super {x} {y} = toWitness {{a? = (D {x} + D {y}) ≤? (D ({x} ∧ {y}) + D ({x} ∨ {y}))}} _")
o.append("")
o.append("strict : Strict dimension")
for x in E:
    for y in E:
        if leq(x,y):
            if val[x]==val[y]: o.append(f"strict {{{x}}} {{{y}}} _ _ = refl")
            else: o.append(f"strict {{{x}}} {{{y}}} _ ()")
        else: o.append(f"strict {{{x}}} {{{y}}} ()")
o.append("_≟_ : (x y : M3) → Dec (x ≡ y)")
for x in E:
    for y in E:
        if x==y: o.append(f"{x} ≟ {y} = yes refl")
        else: o.append(f"{x} ≟ {y} = no (λ ())")
o.append('''
dec≤ : ∀ x y → Dec (x ≤ y)
dec≤ x y = x ≟ (x ∧ y)

elems : List M3
elems = O ∷ A ∷ B ∷ C ∷ T ∷ []

cover : ∀ y → Any (y ≡_) elems
cover O = here refl
cover A = there (here refl)
cover B = there (there (here refl))
cover C = there (there (there (here refl)))
cover T = there (there (there (there (here refl))))

D-cong : ∀ {x y} → x ≡ y → D x ≡ D y
D-cong = cong D

module P = HN.FiniteProducer L
module Sr = HN.Series L
open Sr.Core dimension strict D D-cong D-super using (hn; breakpoints; HN)

producer = P.producer dimension strict D D-cong D-super dec≤ elems cover

O≤T : O ≤ T
O≤T = refl

series : HN O T
series = hn producer O T O≤T

-- The HN filtration of the weighted three-line example: 0 < A < T.
breakpoints-are : breakpoints series ≡ A ∷ T ∷ []
breakpoints-are = refl
''')
open('src/HN/%s.agda' % ('M3Example' if MODE=='weighted' else 'M3EqualExample'),'w').write('\n'.join(o))
