{-# OPTIONS --safe --without-K #-}
-- The Minkowski sum of two convex polygons: edge lists merged by angle.
--
--   _⊞_            Polygon → Polygon → Polygon, with up = merge (up A) (up B),
--                  lo = merge (lo A) (lo B)       (Arithmetic.PolygonMerge)
--   edges-⊞        edges (A ⊞ B) is a permutation of edges A ++ edges B
--   per-⊞          Per (edges A) p → Per (edges B) q → Per (edges (A ⊞ B)) (p + q)
--                  (perimeter is additive; parametric in the length laws)
--
-- Per is invariant under permutation of the edge list (per-perm), since the
-- carrier group is commutative.
module Arithmetic.PolygonSum where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonMerge
open import Arithmetic.PolygonPerimeter using (Per; per-++)
open import Arithmetic.ProjectionChain
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-reflexive; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺; ++⁺ˡ; ++⁺ʳ; ++-comm)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)

private
  cross-neg : ∀ x y → cross (neg x) (neg y) ≡ cross x y
  cross-neg (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
    where
    lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) + - ((- x₂) * (- y₁)) ≡ x₁ * y₂ + - (x₂ * y₁)
    lem = solve-∀

  lo-trans : ∀ {x y z} → Upper (neg x) → Upper (neg y) → Upper (neg z) → Sorted x y → Sorted y z → Sorted x z
  lo-trans {x} {y} {z} ux uy uz sxy syz = subst (0ℚ ≤_) (cross-neg x z)
    (sorted-trans ux uy uz (subst (0ℚ ≤_) (sym (cross-neg x y)) sxy) (subst (0ℚ ≤_) (sym (cross-neg y z)) syz))

  vecSum-++ : ∀ xs ys → vecSum (xs ++ ys) ≡ vplus (vecSum xs) (vecSum ys)
  vecSum-++ [] ys = sym (vplus-zeroˡ _)
  vecSum-++ (x ∷ xs) ys = ≡-trans (cong (vplus x) (vecSum-++ xs ys)) (sym (vplus-assoc x (vecSum xs) (vecSum ys)))

  regroup : ∀ a b c d → vplus (vplus a b) (vplus c d) ≡ vplus (vplus a c) (vplus b d)
  regroup (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) (d₁ , d₂) = cong₂ _,_ (r a₁ b₁ c₁ d₁) (r a₂ b₂ c₂ d₂)
    where
    r : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    r = solve-∀

infixl 6 _⊞_

_⊞_ : Polygon → Polygon → Polygon
A ⊞ B = record
  { up        = merge (up A) (up B)
  ; lo        = merge (lo A) (lo B)
  ; up-upper  = merge-all (up-upper A) (up-upper B)
  ; up-sorted = merge-sorted sorted-trans (up-upper A) (up-upper B) (up-sorted B)
  ; lo-upper  = merge-all (lo-upper A) (lo-upper B)
  ; lo-sorted = merge-sorted lo-trans (lo-upper A) (lo-upper B) (lo-sorted B)
  ; closed    = ≡-trans (vecSum-++ (merge (up A) (up B)) (merge (lo A) (lo B)))
      (≡-trans (cong₂ vplus (merge-sum (up A) (up B)) (merge-sum (lo A) (lo B)))
      (≡-trans (regroup (vecSum (up A)) (vecSum (up B)) (vecSum (lo A)) (vecSum (lo B)))
      (≡-trans (cong₂ vplus (sym (vecSum-++ (up A) (lo A))) (sym (vecSum-++ (up B) (lo B))))
      (≡-trans (cong₂ vplus (closed A) (closed B)) (cong₂ _,_ (Q.+-identityˡ 0ℚ) (Q.+-identityˡ 0ℚ))))))
  }

edges-⊞ : ∀ A B → edges (A ⊞ B) ↭ edges A ++ edges B
edges-⊞ A B = trans (++⁺ (merge-perm (up A) (up B)) (merge-perm (lo A) (lo B)))
                    (shuffle (up A) (up B) (lo A) (lo B))
  where
  shuffle : ∀ (a b c d : List Vec) → (a ++ b) ++ (c ++ d) ↭ (a ++ c) ++ (b ++ d)
  shuffle a b c d =
    trans (↭-reflexive (++-assoc a b (c ++ d)))
    (trans (++⁺ˡ a mid) (↭-reflexive (sym (++-assoc a c (b ++ d)))))
    where
    mid : b ++ (c ++ d) ↭ c ++ (b ++ d)
    mid = trans (↭-reflexive (sym (++-assoc b c d)))
          (trans (++⁺ʳ d (++-comm b c)) (↭-reflexive (++-assoc c b d)))

-- Perimeter is additive.
module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_; _≤_ to _≤G_)

  per-perm : ∀ {xs ys p} → xs ↭ ys → Per G L xs p → Per G L ys p
  per-perm refl P = P
  per-perm (prep x r) (Per.cons l P) = Per.cons l (per-perm r P)
  per-perm (swap x y r) (Per.cons {a = a} la (Per.cons {a = b} lb P)) =
    subst′ (≡-trans (sym (+-assoc b a _)) (≡-trans (cong (_⊹ _) (+-comm b a)) (+-assoc a b _)))
      (Per.cons lb (Per.cons la (per-perm r P)))
    where
    subst′ : ∀ {ys q q′} → q ≡ q′ → Per G L ys q → Per G L ys q′
    subst′ refl R = R
  per-perm (trans r s) P = per-perm s (per-perm r P)

  per-⊞ : ∀ {A B p q} → Per G L (edges A) p → Per G L (edges B) q → Per G L (edges (A ⊞ B)) (p ⊹ q)
  per-⊞ {A} {B} P Q = per-perm (↭-sym (edges-⊞ A B)) (per-++ G L P Q)
