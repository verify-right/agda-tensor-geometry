{-# OPTIONS --safe --without-K #-}

-- Strictly ordered upper rays are determined up to positive scaling by
-- the directions they cover. Mutual coverage forces the two minima to
-- be parallel. Strictness then excludes both minima from the tails.
module Arithmetic.CroftonRayAlignment where

open import Arithmetic.CroftonComplete using (≤0-of-sorted; head-mem)
open import Arithmetic.CroftonSorted using (SE; SE-trans; par-SE)
open import Arithmetic.CroftonStrict using (se-zero)
open import Arithmetic.ProjectionChain using (Vec; cross; Upper; Sorted)
open import Arithmetic.UpperGeometry using (Strict)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_; proj₂)
open import Data.Rational.Base using (0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

Covers : List Vec → List Vec → Set
Covers xs ys = ∀ {x} → x ∈ xs → ∃ λ y → y ∈ ys × SE x y

private
  before : ∀ {x xs y ys} → AllPairs Sorted (y ∷ ys) →
    Covers (x ∷ xs) (y ∷ ys) → cross x y ≤ 0ℚ
  before {x} {xs} {y} {ys} sorted cov with cov (here refl)
  ... | z , mem , se = proj₂ (se y)
    (≤0-of-sorted {y} {z} (head-mem {y} {ys} {z} sorted mem))

  first : ∀ {x xs y ys} → Upper x → Upper y →
    AllPairs Sorted (x ∷ xs) → AllPairs Sorted (y ∷ ys) →
    Covers (x ∷ xs) (y ∷ ys) → Covers (y ∷ ys) (x ∷ xs) → SE x y
  first {x} {xs} {y} {ys} ux uy sx sy f g = par-SE {x} {y} ux uy
    (Q.≤-antisym (before sy f)
      (subst (0ℚ ≤_) (sym (Arithmetic.CroftonSorted.cross-anti y x))
        (Q.neg-antimono-≤ (before sx g))))

  tails : ∀ {x xs y ys} → All (Strict x) xs → SE y x →
    Covers (x ∷ xs) (y ∷ ys) → Covers xs ys
  tails {x} {xs} {y} lt yx cov {z} mem with cov (there mem)
  ... | w , there m , se = w , m , se
  ... | .y , here refl , se = ⊥-elim
    (Q.<⇒≢ (All.lookup lt mem) (Q.≤-antisym (Q.<⇒≤ (All.lookup lt mem))
      (≤0-of-sorted {z} {x} (Q.≤-reflexive (sym (se-zero {z} {x} (SE-trans {z} {y} {x} se yx)))))))

align : ∀ {xs ys} → All Upper xs → All Upper ys →
  AllPairs Sorted xs → AllPairs Sorted ys → AllPairs Strict xs → AllPairs Strict ys →
  Covers xs ys → Covers ys xs → Pointwise SE xs ys
align [] [] _ _ _ _ _ _ = []
align [] (_ ∷ _) _ _ _ _ _ g with g (here refl)
... | _ , () , _
align (_ ∷ _) [] _ _ _ _ f _ with f (here refl)
... | _ , () , _
align (u ∷ us) (v ∷ vs) sx@(s ∷ ss) sy@(t ∷ ts) (a ∷ as) (b ∷ bs) f g =
  xy ∷ align us vs ss ts as bs (tails a yx f) (tails b xy g)
  where
  xy = first u v sx sy f g
  yx = first v u sy sx g f
