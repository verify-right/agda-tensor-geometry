{-# OPTIONS --safe --without-K #-}
-- Perimeter and width of a polygon given by its edge vectors, parametric
-- over the length laws of Arithmetic.LengthLaws.
--
-- Definitions.
--   Per es p        p is the sum of the lengths of the edges es.
--   PerLens es p c  Per es p together with lengths of every suffix sum of es;
--                   c is the length of the sum of es (zero for a closed walk).
--   W = (1/2) ⊙ per, with per of a segment [p,q] the traversal there and back,
--                   2‖p − q‖, so that W of a segment is its length.
--
-- Theorems (all unconditional in the length laws, except where noted).
--   perlens-triangle   c ≤ p                        (iterated Minkowski)
--   replace-perimeter  replacing a run of edges by its sum does not increase
--                      the perimeter; the closing sum is unchanged.
--                      This is the core of perimeter monotonicity under
--                      clipping (the boundary path cut off is replaced by the
--                      chord); that a clipped polygon is such a replacement
--                      is geometry of the clipping, not proved here.
--   segment-W          W of the segment (e, −e) is the length of e
--                      (needs distributivity of ⊙ over the group sum).
--   W-replace          the same monotonicity for W (needs ⊙ monotone).
module Arithmetic.PolygonPerimeter where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

sumV : List Point → Point
sumV []       = 0ℚ , 0ℚ
sumV (e ∷ es) = add e (sumV es)

private
  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  add-identityˡ : ∀ v → add (0ℚ , 0ℚ) v ≡ v
  add-identityˡ (a , b) = cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b)

sumV-++ : ∀ xs ys → sumV (xs ++ ys) ≡ add (sumV xs) (sumV ys)
sumV-++ []       ys = sym (add-identityˡ (sumV ys))
sumV-++ (x ∷ xs) ys = trans (cong (add x) (sumV-++ xs ys)) (sym (add-assoc x (sumV xs) (sumV ys)))

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G
  open LengthLaws L

  data Per : List Point → Carrier → Set where
    nil  : Per [] 0#
    cons : ∀ {e a es p} → IsLen e a → Per es p → Per (e ∷ es) (a + p)

  data PerLens : List Point → Carrier → Carrier → Set where
    nil  : PerLens [] 0# 0#
    cons : ∀ {e a es p c c′} → IsLen e a → PerLens es p c →
      IsLen (add e (sumV es)) c′ → PerLens (e ∷ es) (a + p) c′

  perlens-per : ∀ {es p c} → PerLens es p c → Per es p
  perlens-per nil = nil
  perlens-per (cons l r _) = cons l (perlens-per r)

  perlens-len : ∀ {es p c} → PerLens es p c → IsLen (sumV es) c
  perlens-len nil = len-zero
  perlens-len (cons _ _ s) = s

  -- Iterated Minkowski inequality: ‖Σ eᵢ‖ ≤ Σ ‖eᵢ‖.
  perlens-triangle : ∀ {es p c} → PerLens es p c → c ≤ p
  perlens-triangle nil = ≤-refl
  perlens-triangle (cons {a = a} l r s) =
    ≤-trans (len-triangle l (perlens-len r) s) (+-monoʳ-≤ a (perlens-triangle r))

  per-unique : ∀ {es p q} → Per es p → Per es q → p ≡ q
  per-unique nil nil = refl
  per-unique (cons l r) (cons l′ r′) = cong₂ _+_ (len-unique l l′) (per-unique r r′)

  per-++ : ∀ {xs ys p q} → Per xs p → Per ys q → Per (xs ++ ys) (p + q)
  per-++ nil r = subst′ (+-identityˡ _) r
    where
    subst′ : ∀ {ys q q′} → q′ ≡ q → Per ys q → Per ys q′
    subst′ refl r = r
  per-++ (cons {a = a} {p = p} l r) s =
    subst′ (sym (+-assoc a p _)) (cons l (per-++ r s))
    where
    subst′ : ∀ {ys q q′} → q ≡ q′ → Per ys q → Per ys q′
    subst′ refl r = r

  -- Replacing a run of edges by its sum.
  replace-perimeter : ∀ {pre run post p₁ p p₂ c} →
    Per pre p₁ → PerLens run p c → Per post p₂ →
    Per (pre ++ sumV run ∷ post) (p₁ + (c + p₂)) ×
    Per (pre ++ run ++ post) (p₁ + (p + p₂)) ×
    (p₁ + (c + p₂)) ≤ (p₁ + (p + p₂)) ×
    sumV (pre ++ sumV run ∷ post) ≡ sumV (pre ++ run ++ post)
  replace-perimeter {pre} {run} {post} {p₁} {p} {p₂} {c} A R B =
    per-++ A (cons (perlens-len R) B)
    , per-++ A (per-++ (perlens-per R) B)
    , +-monoʳ-≤ p₁ (+-monoˡ-≤ p₂ (perlens-triangle R))
    , trans (sumV-++ pre (sumV run ∷ post))
        (sym (trans (sumV-++ pre (run ++ post)) (cong (add (sumV pre)) (sumV-++ run post))))

  -- Width W = (1/2) ⊙ per.
  module Width (S : Scaling G) (D : DistribOverSum G S) where
    open Scaling S

    W : Carrier → Carrier
    W p = R.½ ⊙ p

    -- The segment (e, −e) has perimeter 2‖e‖ and width ‖e‖.
    segment-Per : ∀ {e a} → IsLen e a → Per (e ∷ neg e ∷ []) (a + (a + 0#))
    segment-Per l = cons l (cons (len-neg l) nil)

    segment-W : ∀ {e a} → IsLen e a → W (a + (a + 0#)) ≡ a
    segment-W {a = a} l = sym (halve G S D (sym (cong (a +_) (+-identityʳ a))))

    -- Monotonicity of W under replacement, when ⊙ by 1/2 is monotone.
    W-replace : (∀ {x y} → x ≤ y → W x ≤ W y) →
      ∀ {pre run post p₁ p p₂ c} →
      Per pre p₁ → PerLens run p c → Per post p₂ →
      W (p₁ + (c + p₂)) ≤ W (p₁ + (p + p₂))
    W-replace mono A R B with replace-perimeter A R B
    ... | _ , _ , le , _ = mono le
