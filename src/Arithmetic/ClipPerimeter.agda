{-# OPTIONS --safe --without-K #-}
-- Perimeter of a clipped closed walk (the R24 chain inequality).
--
-- A `Cut` of a closed walk with edges D ++ U (Arithmetic.ClipDecomp) replaces
-- the cut-off run
--
--     run = (1−t)·ed ∷ (D₃ ++ U₁) ++ s·ed′ ∷ []
--
-- by its sum (the chord). The clipped walk
--
--     clipped X = D₁ ++ t·ed ∷ sumV run ∷ (1−s)·ed′ ∷ U₃
--
-- has the same edge sum as D ++ U (`clipped-sum`) and, over any length laws
-- with total, homogeneous lengths, perimeter at most that of D ++ U
-- (`clip-perimeter`). The length of every vector is a hypothesis
-- (`Total`) because the Euclidean length of a rational vector is in general
-- not rational; Arithmetic.L1Length satisfies all hypotheses.
module Arithmetic.ClipPerimeter where

open import Arithmetic.ClipChord using (clip-per)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.LengthHomogeneity using (Homogeneous; split-additive)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _-_)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  -- The cut-off run and the clipped walk.
  run : List Point
  run = scale (1ℚ - t) ed ∷ (D₃ ++ U₁) ++ scale s ed′ ∷ []

  clipped : List Point
  clipped = D₁ ++ scale t ed ∷ sumV run ∷ scale (1ℚ - s) ed′ ∷ U₃

private
  pt-lem : ∀ a b a′ b′ M T →
    add a (add (add b (add M (add a′ (0ℚ , 0ℚ)))) (add b′ T))
      ≡ add (add a b) (add M (add (add a′ b′) T))
  pt-lem (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) (d₁ , d₂) (m₁ , m₂) (t₁ , t₂) =
    cong₂ _,_ (lem a₁ b₁ c₁ d₁ m₁ t₁) (lem a₂ b₂ c₂ d₂ m₂ t₂)
    where
    lem : ∀ a b c d m t → a Data.Rational.Base.+ ((b Data.Rational.Base.+ (m Data.Rational.Base.+ (c Data.Rational.Base.+ 0ℚ))) Data.Rational.Base.+ (d Data.Rational.Base.+ t))
        ≡ (a Data.Rational.Base.+ b) Data.Rational.Base.+ (m Data.Rational.Base.+ ((c Data.Rational.Base.+ d) Data.Rational.Base.+ t))
    lem = solve-∀

-- The clipped walk has the same sum as the original walk.
clipped-sum : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → sumV (clipped X) ≡ sumV (D ++ U)
clipped-sum X = trans (sumV-++ D₁ _)
  (trans (cong (add (sumV D₁)) body) (sym (trans (cong sumV edges-eq) (sumV-++ D₁ _))))
  where
  open Cut X
  M = D₃ ++ U₁
  body : sumV (scale t ed ∷ sumV (run X) ∷ scale (1ℚ - s) ed′ ∷ U₃)
       ≡ sumV (ed ∷ M ++ ed′ ∷ U₃)
  body = trans (cong (λ z → add (scale t ed) (add (add (scale (1ℚ - t) ed) z) (add (scale (1ℚ - s) ed′) (sumV U₃))))
                     (sumV-++ M (scale s ed′ ∷ [])))
           (trans (pt-lem (scale t ed) (scale (1ℚ - t) ed) (scale s ed′) (scale (1ℚ - s) ed′) (sumV M) (sumV U₃))
             (trans (cong₂ (λ x y → add x (add (sumV M) (add y (sumV U₃)))) exit-pieces entry-pieces)
                    (cong (add ed) (sym (sumV-++ M (ed′ ∷ U₃))))))

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G
  open LengthLaws L

  -- Every list of edges has a perimeter when every vector has a length.
  per-total : (∀ v → ∃ λ a → IsLen v a) → ∀ E → ∃ λ p → Per G L E p
  per-total total [] = 0# , nil
  per-total total (e ∷ es) with total e | per-total total es
  ... | a , la | p , r = a + p , cons la r

  perlens-total : (∀ v → ∃ λ a → IsLen v a) → ∀ E → ∃ λ p → ∃ λ c → PerLens G L E p c
  perlens-total total [] = 0# , 0# , nil
  perlens-total total (e ∷ es) with total e | perlens-total total es | total (add e (sumV es))
  ... | a , la | p , c , r | c′ , lc = a + p , c′ , cons la r lc

  module _ (S : Scaling G) (H : Homogeneous G L S) where

    assemble : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) {p₁ p₂ pm z z′ x y x′ y′ p c₀} →
      Per G L (Cut.D₁ X) p₁ → Per G L (Cut.D₃ X ++ Cut.U₁ X) pm → Per G L (Cut.U₃ X) p₂ →
      IsLen (Cut.ed X) z → IsLen (scale (Cut.t X) (Cut.ed X)) x → IsLen (scale (1ℚ R.- Cut.t X) (Cut.ed X)) y →
      IsLen (Cut.ed′ X) z′ → IsLen (scale (Cut.s X) (Cut.ed′ X)) x′ → IsLen (scale (1ℚ R.- Cut.s X) (Cut.ed′ X)) y′ →
      PerLens G L (run X) p c₀ →
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × pc ≤ po
    assemble X A M B le la lb le′ la′ lb′ R with
      clip-per G L {run = run X} refl A M B le la lb
        (split-additive G L S H (Cut.t≥0 X) (Cut.t≤1 X) le la lb) le′ la′ lb′
        (split-additive G L S H (Cut.s≥0 X) (Cut.s≤1 X) le′ la′ lb′) R
    ... | O₁ , O₂ , ineq = _ , _ , O₁ , subst (λ l → Per G L l _) (sym (Cut.edges-eq X)) O₂ , ineq

    -- Theorem (R24 chain inequality). Clipping a closed walk by a half-plane
    -- does not increase its perimeter, when every vector has a length.
    clip-perimeter : (∀ v → ∃ λ a → IsLen v a) → ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × pc ≤ po
    clip-perimeter total X = assemble X
      (proj₂ (per-total total (Cut.D₁ X))) (proj₂ (per-total total (Cut.D₃ X ++ Cut.U₁ X)))
      (proj₂ (per-total total (Cut.U₃ X)))
      (proj₂ (total (Cut.ed X))) (proj₂ (total _)) (proj₂ (total _))
      (proj₂ (total (Cut.ed′ X))) (proj₂ (total _)) (proj₂ (total _))
      (proj₂ (proj₂ (perlens-total total (run X))))
