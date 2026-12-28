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
leq=lambda x,y: meet(x,y)==x
o=[]
o.append('''{-# OPTIONS --safe --without-K #-}
-- The lattice M₃ of subspaces of F₂²: 0, the three lines A, B, C and the plane T,
-- with val = dimension. It is the smallest non-distributive modular lattice.
-- Regression for `Lattice.Submodular`: for a = C, x = A, y = B the exact defect
-- val (a ∧ (x ∨ y)) − val ((a ∧ x) ∨ (a ∧ y)) = 1 − 0 = 1, and the symmetric
-- distance dist C (·) has submodularity slack 2 (one from each of the meet and join sides).
-- The lattice is given by its operation tables; the subspace lattice of a general space
-- is a separate construction.
module Lattice.M3Example where

open import Data.Nat.Base using (ℕ; _+_; _∸_; z≤n; s≤s) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Algebra.Lattice.Bundles using (Lattice)
open import Algebra.Lattice.Structures using (IsLattice)
open import Data.Product.Base using (_,_)

data M3 : Set where O A B C T : M3

infixr 6 _∨_
infixr 7 _∧_
''')
def tbl(name,f):
    r=[f"{name} : M3 → M3 → M3"]
    for x in E:
        for y in E: r.append(f"{name} {x} {y} = {f(x,y)}")
    return '\n'.join(r)+'\n'
o.append(tbl("_∨_",join)); o.append(tbl("_∧_",meet))
o.append("∨-comm : ∀ x y → x ∨ y ≡ y ∨ x")
for x in E:
    for y in E: o.append(f"∨-comm {x} {y} = refl")
o.append("∧-comm : ∀ x y → x ∧ y ≡ y ∧ x")
for x in E:
    for y in E: o.append(f"∧-comm {x} {y} = refl")
for op,nm in (('∨','∨-assoc'),('∧','∧-assoc')):
    o.append(f"{nm} : ∀ x y z → (x {op} y) {op} z ≡ x {op} (y {op} z)")
    for x in E:
        for y in E:
            for z in E: o.append(f"{nm} {x} {y} {z} = refl")
o.append("∨-absorbs-∧ : ∀ x y → x ∨ (x ∧ y) ≡ x")
for x in E:
    for y in E: o.append(f"∨-absorbs-∧ {x} {y} = refl")
o.append("∧-absorbs-∨ : ∀ x y → x ∧ (x ∨ y) ≡ x")
for x in E:
    for y in E: o.append(f"∧-absorbs-∨ {x} {y} = refl")
o.append('''
isLattice : IsLattice _≡_ _∨_ _∧_
isLattice = record
  { isEquivalence = record { refl = refl ; sym = λ { refl → refl } ; trans = λ { refl q → q } }
  ; ∨-comm = ∨-comm ; ∨-assoc = ∨-assoc ; ∨-cong = cong₂ _∨_
  ; ∧-comm = ∧-comm ; ∧-assoc = ∧-assoc ; ∧-cong = cong₂ _∧_
  ; absorptive = ∨-absorbs-∧ , ∧-absorbs-∨
  }

algLattice : Lattice _ _
algLattice = record { isLattice = isLattice }

open import Algebra.Lattice.Properties.Lattice algLattice using (∨-∧-orderTheoreticLattice)
L = ∨-∧-orderTheoreticLattice
open import Lattice.Valued L

dim : M3 → ℕ''')
for x in E: o.append(f"dim {x} = {val[x]}")
o.append("")
o.append("dim-mono : ∀ {a b} → a ≡ a ∧ b → dim a ≤ₙ dim b")
for x in E:
    for y in E:
        if leq(x,y):
            r='z≤n' if val[x]==0 else '≤-refl' if val[x]==val[y] else 's≤s z≤n'
            o.append(f"dim-mono {{{x}}} {{{y}}} _ = {r}")
        else: o.append(f"dim-mono {{{x}}} {{{y}}} ()")
o.append("")
o.append("dim-modular : ∀ a b → dim (a ∨ b) + dim (a ∧ b) ≡ dim a + dim b")
for x in E:
    for y in E: o.append(f"dim-modular {x} {y} = refl")
o.append('''
dimension : Valuation
dimension = record { val = dim ; val-mono = dim-mono ; modular = dim-modular }

open import Lattice.Submodular L

-- Exact defect for a = C, x = A, y = B.
defect-C-A-B : defect dimension C A B ≡ 1
defect-C-A-B = refl

-- Symmetric distance from C: slack 2 in submodularity.
dist-slack : dist dimension C (A ∧ B) + dist dimension C (A ∨ B) + 2 ≡ dist dimension C A + dist dimension C B
dist-slack = refl
''')
open('../agda-module-theory/src/Lattice/M3Example.agda','w').write('\n'.join(o))
