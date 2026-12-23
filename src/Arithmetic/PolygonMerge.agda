{-# OPTIONS --safe --without-K #-}
-- Minkowski sum of convex polygons by merging their angularly sorted edge
-- lists.
--
-- `merge` interleaves two lists sorted by the weak angular order `Sorted`
-- (cross x y ≥ 0): the head x goes first when cross x y ≥ 0, otherwise y does.
-- For any predicate U on which `Sorted` is transitive:
--
--   merge-perm    merge xs ys ↭ xs ++ ys        (same edge multiset)
--   merge-sorted  AllPairs Sorted (merge xs ys) for sorted xs, ys with All U
--   merge-sum     vecSum (merge xs ys) = vecSum xs + vecSum ys
--
-- Instantiated with U = Upper (via Arithmetic.AngularOrder.sorted-trans) for
-- the upper edges and with U e = Upper (−e) for the lower edges, this gives
-- `_⊞_ : Polygon → Polygon → Polygon` with edges the merged edges.
-- Standard: the edges of A + B are the merged edges of A and B (Schneider,
-- Convex Bodies, Section 3.5; de Berg et al., Computational Geometry, §13.3).
module Arithmetic.PolygonMerge where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.ProjectionChain
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; trans; swap)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)
open import Relation.Nullary.Decidable using (Dec; yes; no)

abstract
  cmp : ∀ x y → Dec (0ℚ ≤ cross x y)
  cmp x y = 0ℚ Q.≤? cross x y

-- Insertion into a list sorted by `Sorted`, and the merge by repeated insertion.
-- Structural recursion keeps the proofs simple; the result for sorted inputs
-- is the usual merge.
insert : Vec → List Vec → List Vec
insert x [] = x ∷ []
insert x (y ∷ ys) with cmp x y
... | yes _ = x ∷ y ∷ ys
... | no  _ = y ∷ insert x ys

merge : List Vec → List Vec → List Vec
merge []       ys = ys
merge (x ∷ xs) ys = insert x (merge xs ys)

insert-perm : ∀ x ys → insert x ys ↭ x ∷ ys
insert-perm x [] = refl
insert-perm x (y ∷ ys) with cmp x y
... | yes _ = refl
... | no  _ = trans (prep y (insert-perm x ys)) (swap y x refl)

merge-perm : ∀ xs ys → merge xs ys ↭ xs ++ ys
merge-perm [] ys = refl
merge-perm (x ∷ xs) ys = trans (insert-perm x (merge xs ys)) (prep x (merge-perm xs ys))

insert-all : ∀ {P : Vec → Set} {x ys} → P x → All P ys → All P (insert x ys)
insert-all {x = x} px [] = px ∷ []
insert-all {x = x} px (_∷_ {y} py r) with cmp x y
... | yes _ = px ∷ py ∷ r
... | no  _ = py ∷ insert-all px r

merge-all : ∀ {P : Vec → Set} {xs ys} → All P xs → All P ys → All P (merge xs ys)
merge-all {xs = []} _ py = py
merge-all {xs = x ∷ xs} (hx ∷ tx) py = insert-all hx (merge-all tx py)

cross-flip : ∀ x y → cross y x ≡ - cross x y
cross-flip (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
  where
  lem : ∀ x₁ x₂ y₁ y₂ → y₁ * x₂ - y₂ * x₁ ≡ - (x₁ * y₂ - x₂ * y₁)
  lem = solve-∀

module _ {U : Vec → Set} (tr : ∀ {x y z} → U x → U y → U z → Sorted x y → Sorted y z → Sorted x z) where

  private
    flip : ∀ {x y} → (0ℚ ≤ cross x y → ⊥) → Sorted y x
    flip {x} {y} n = subst (0ℚ ≤_) (sym (cross-flip x y)) (neg-nonneg (cross x y) (Q.<⇒≤ (Q.≰⇒> n)))
      where
      neg-nonneg : ∀ c → c ≤ 0ℚ → 0ℚ ≤ - c
      neg-nonneg c h = Q.neg-antimono-≤ h

    below : ∀ {x y zs} → U x → U y → All U zs → Sorted x y → All (Sorted y) zs → All (Sorted x) zs
    below ux uy [] sxy [] = []
    below ux uy (uz ∷ r) sxy (syz ∷ r′) = tr ux uy uz sxy syz ∷ below ux uy r sxy r′

  insert-sorted : ∀ {x ys} → U x → All U ys → AllPairs Sorted ys → AllPairs Sorted (insert x ys)
  insert-sorted {x} ux [] [] = [] ∷ []
  insert-sorted {x} ux (_∷_ {y} uy uys) (hy ∷ sy) with cmp x y
  ... | yes s = (s ∷ below ux uy uys s hy) ∷ hy ∷ sy
  ... | no  n = insert-all {P = Sorted y} (flip {x} {y} n) hy ∷ insert-sorted ux uys sy

  merge-sorted : ∀ {xs ys} → All U xs → All U ys → AllPairs Sorted ys → AllPairs Sorted (merge xs ys)
  merge-sorted {[]} _ _ sy = sy
  merge-sorted {x ∷ xs} (ux ∷ uxs) uys sy = insert-sorted ux (merge-all uxs uys) (merge-sorted uxs uys sy)

-- Vector sums.
vecSum-∷ : ∀ e es → vecSum (e ∷ es) ≡ (proj₁ e + proj₁ (vecSum es) , proj₂ e + proj₂ (vecSum es))
vecSum-∷ e es = refl

vplus : Vec → Vec → Vec
vplus (a , b) (c , d) = a + c , b + d

vplus-comm : ∀ u v → vplus u v ≡ vplus v u
vplus-comm (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)
vplus-assoc : ∀ u v w → vplus (vplus u v) w ≡ vplus u (vplus v w)
vplus-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)
vplus-zeroˡ : ∀ v → vplus (0ℚ , 0ℚ) v ≡ v
vplus-zeroˡ (a , b) = cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b)
vplus-zeroʳ : ∀ v → vplus v (0ℚ , 0ℚ) ≡ v
vplus-zeroʳ (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

insert-sum : ∀ x ys → vecSum (insert x ys) ≡ vplus x (vecSum ys)
insert-sum x [] = refl
insert-sum x (y ∷ ys) with cmp x y
... | yes _ = refl
... | no  _ = ≡-trans (cong (vplus y) (insert-sum x ys))
    (≡-trans (sym (vplus-assoc y x (vecSum ys)))
    (≡-trans (cong (λ t → vplus t (vecSum ys)) (vplus-comm y x)) (vplus-assoc x y (vecSum ys))))

merge-sum : ∀ xs ys → vecSum (merge xs ys) ≡ vplus (vecSum xs) (vecSum ys)
merge-sum [] ys = sym (vplus-zeroˡ _)
merge-sum (x ∷ xs) ys = ≡-trans (insert-sum x (merge xs ys))
  (≡-trans (cong (vplus x) (merge-sum xs ys)) (sym (vplus-assoc x (vecSum xs) (vecSum ys))))
