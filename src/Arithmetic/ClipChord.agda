{-# OPTIONS --safe --without-K #-}
-- Perimeter of a clipped edge walk.
--
-- Clipping a convex polygon by a half-plane cuts off a run of its boundary.
-- After splitting the two crossing edges e = a + b and e′ = a′ + b′
-- (Arithmetic.ClipExit), the original edge list is
--
--     pre ++ e ∷ mid ++ e′ ∷ post,
--
-- the refinement is  pre ++ a ∷ b ∷ mid ++ a′ ∷ b′ ∷ post,  the cut-off run
-- is  run = b ∷ mid ++ a′ ∷ [],  and the clipped walk is
--
--     pre ++ a ∷ sumV run ∷ b′ ∷ post.
--
-- Theorem `clip-per`. Over any length laws, if a and b (a′ and b′) are
-- collinear pieces of e (e′), that is ‖e‖ = ‖a‖ + ‖b‖, then
-- perimeter(clipped) ≤ perimeter(original), and the clipped and original
-- walks have the same sum. Theorem `clip-W` is the same for W = (1/2)·per.
--
-- The additivity ‖e‖ = ‖a‖ + ‖b‖ for e = t·e + (1−t)·e is a hypothesis: the
-- length laws of Arithmetic.LengthLaws do not state homogeneity.
-- Which edges are cut and why the cut-off part is one cyclic run is
-- geometry of the clipping, not proved here.
module Arithmetic.ClipChord where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G
  open LengthLaws L
  open import Algebra.Solver.CommutativeMonoid commutativeMonoid

  clip-per : ∀ {pre mid post run a b a′ b′ e e′ p₁ pm p₂ x y x′ y′ z z′ p c} →
    run ≡ b ∷ mid ++ a′ ∷ [] →
    Per G L pre p₁ → Per G L mid pm → Per G L post p₂ →
    IsLen e z → IsLen a x → IsLen b y → z ≡ x + y →
    IsLen e′ z′ → IsLen a′ x′ → IsLen b′ y′ → z′ ≡ x′ + y′ →
    PerLens G L run p c →
    Per G L (pre ++ a ∷ sumV run ∷ b′ ∷ post) (p₁ + (x + (c + (y′ + p₂)))) ×
    Per G L (pre ++ e ∷ mid ++ e′ ∷ post) (p₁ + (z + (pm + (z′ + p₂)))) ×
    (p₁ + (x + (c + (y′ + p₂)))) ≤ (p₁ + (z + (pm + (z′ + p₂))))
  clip-per {pre} {mid} {post} {run} {a} {b} {a′} {b′} {e} {e′} {p₁} {pm} {p₂} {x} {y} {x′} {y′} {z} {z′} {p} {c}
    refl A M B le la lb zeq le′ la′ lb′ zeq′ R =
    per-++ G L A (cons la (cons (perlens-len G L R) (cons lb′ B)))
    , per-++ G L A (cons le (per-++ G L M (cons le′ B)))
    , chain
    where
    runPer : Per G L (b ∷ mid ++ a′ ∷ []) (y + (pm + (x′ + 0#)))
    runPer = cons lb (per-++ G L M (cons la′ nil))
    p≡ : p ≡ y + (pm + (x′ + 0#))
    p≡ = per-unique G L (perlens-per G L R) runPer
    c≤ : c ≤ y + (pm + (x′ + 0#))
    c≤ = ≤-trans (perlens-triangle G L R) (≤-reflexive p≡)
    eq : p₁ + (x + ((y + (pm + (x′ + 0#))) + (y′ + p₂))) ≡ p₁ + ((x + y) + (pm + ((x′ + y′) + p₂)))
    eq = solve 7 (λ p₁ x y pm x′ y′ p₂ → p₁ ⊕ (x ⊕ ((y ⊕ (pm ⊕ (x′ ⊕ id))) ⊕ (y′ ⊕ p₂)))
                                        ⊜ p₁ ⊕ ((x ⊕ y) ⊕ (pm ⊕ ((x′ ⊕ y′) ⊕ p₂)))) refl p₁ x y pm x′ y′ p₂
    chain : (p₁ + (x + (c + (y′ + p₂)))) ≤ (p₁ + (z + (pm + (z′ + p₂))))
    chain = ≤-trans (+-monoʳ-≤ p₁ (+-monoʳ-≤ x (+-monoˡ-≤ (y′ + p₂) c≤)))
      (≤-reflexive (trans eq (cong₂ (λ s s′ → p₁ + (s + (pm + (s′ + p₂)))) (sym zeq) (sym zeq′))))

  -- The same for the width W = (1/2) ⊙ per, when ⊙ by 1/2 is monotone.
  module ClipWidth (S : Scaling G) (D : DistribOverSum G S) where
    open Width G L S D using (W)

    clip-W : (∀ {x y} → x ≤ y → W x ≤ W y) →
      ∀ {pre mid post run a b a′ b′ e e′ p₁ pm p₂ x y x′ y′ z z′ p c} →
      run ≡ b ∷ mid ++ a′ ∷ [] →
      Per G L pre p₁ → Per G L mid pm → Per G L post p₂ →
      IsLen e z → IsLen a x → IsLen b y → z ≡ x + y →
      IsLen e′ z′ → IsLen a′ x′ → IsLen b′ y′ → z′ ≡ x′ + y′ →
      PerLens G L run p c →
      W (p₁ + (x + (c + (y′ + p₂)))) ≤ W (p₁ + (z + (pm + (z′ + p₂))))
    clip-W mono h A M B le la lb zeq le′ la′ lb′ zeq′ R with clip-per h A M B le la lb zeq le′ la′ lb′ zeq′ R
    ... | _ , _ , le″ = mono le″
