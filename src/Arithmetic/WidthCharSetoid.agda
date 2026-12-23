{-# OPTIONS --safe --without-K #-}
-- Width characterisation (R27) for bodies represented up to an equivalence.
--
-- Same statement and proof as Arithmetic.WidthChar, with the zonogon identity
-- K ⊕ ⊖K ≈ Z es stated for an equivalence ≈ that W respects. Convex bodies
-- have many polygon representatives (parallel edges may be listed in any
-- order or split), so propositional equality of representatives is too strong;
-- the hypothesis `W-cong` (representation independence of W) takes its place.
-- Every `BodyAlgebra` is a `BodySetoid` for ≈ = ≡ (`fromBodyAlgebra`).
module Arithmetic.WidthCharSetoid where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.WidthChar using (BodyAlgebra)
open import Data.List.Base using (List; []; _∷_)
import Data.Rational.Base as R
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

record BodySetoid (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) : Set₁ where
  open OrderedAbelianGroup G
  open LengthLaws L
  field
    Body : Set
    _≈_  : Body → Body → Set
    _⊕_  : Body → Body → Body
    ⊖_   : Body → Body
    pt   : Body
    seg  : Point → Body
    W    : Body → Carrier
    W-cong   : ∀ {A B} → A ≈ B → W A ≡ W B
    additive : ∀ A B → W (A ⊕ B) ≡ W A + W B
    reflect  : ∀ K → W (⊖ K) ≡ W K
    point    : W pt ≡ 0#
    segment  : ∀ {e a} → IsLen e a → W (seg e) ≡ a

  Z : List Point → Body
  Z []       = pt
  Z (e ∷ es) = seg e ⊕ Z es

  W-zonogon : ∀ {es p} → Per G L es p → W (Z es) ≡ p
  W-zonogon Per.nil = point
  W-zonogon (Per.cons l r) = trans (additive _ _) (cong₂ _+_ (segment l) (W-zonogon r))

  twice-W : ∀ {K es p} → (K ⊕ (⊖ K)) ≈ Z es → Per G L es p → W K + W K ≡ p
  twice-W {K} eq P = trans (cong (W K +_) (sym (reflect K)))
    (trans (sym (additive K (⊖ K))) (trans (W-cong eq) (W-zonogon P)))

  module _ (S : Scaling G) (D : DistribOverSum G S) where
    open Scaling S
    R27 : ∀ {K es p} → (K ⊕ (⊖ K)) ≈ Z es → Per G L es p → W K ≡ R.½ ⊙ p
    R27 eq P = halve G S D (twice-W eq P)

fromBodyAlgebra : ∀ {G L} → BodyAlgebra G L → BodySetoid G L
fromBodyAlgebra B = record
  { Body = Body; _≈_ = _≡_; _⊕_ = _⊕_; ⊖_ = ⊖_; pt = pt; seg = seg; W = W
  ; W-cong = cong W; additive = additive; reflect = reflect; point = point; segment = segment }
  where open BodyAlgebra B
