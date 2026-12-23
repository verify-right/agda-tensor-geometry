{-# OPTIONS --safe --without-K #-}
-- Two blocks of one bit over ℤ/2: every function is a sum of |Bool| = 2 products of cylinders.
module Tensor.CylinderUniversalExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
import Data.Empty
open import Data.Bool.Properties using (_≟_)
open import Data.List.Base using (_∷_; []; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Modular.Ring as M
open import Tensor.Cylinder (M.commutativeRing 0)
open import Tensor.CylinderUniversal (M.commutativeRing 0)

X : Fin 2 → Set
X _ = Bool

bit : Bool → ℕ
bit false = 0
bit true = 1

f : Pt X → ℕ
f x = bit (x fz) + bit (x (fs fz))

vals-complete : ∀ y → y ∈ (false ∷ true ∷ [])
vals-complete false = here refl
vals-complete true = there (here refl)

vals-unique : AP.AllPairs (λ a b → a ≡ b → Data.Empty.⊥) (false ∷ true ∷ [])
vals-unique = (All._∷_ (λ ()) All.[]) AP.∷ (All.[] AP.∷ AP.[])

congf : ∀ x y → (∀ j → x j ≡ y j) → M._≈_ 0 (f x) (f y)
congf x y e rewrite e fz | e (fs fz) = refl

cert : Cyl X f
cert = Universal.universal X (false ∷ true ∷ []) _≟_ vals-complete vals-unique f congf

-- |X₂| = 2 terms.
_ : length (terms cert) ≡ 2
_ = refl
