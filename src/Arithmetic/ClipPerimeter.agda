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
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Unit.Base using (⊤; tt)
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

  -- `Has v`: the vector v has a length. The theorems need lengths only for
  -- the vectors that occur, not for every vector.
  Has : Point → Set
  Has v = ∃ λ a → IsLen v a

  -- Lengths of all suffix sums of a walk.
  Sufs : List Point → Set
  Sufs [] = ⊤
  Sufs (e ∷ es) = Has (add e (sumV es)) × Sufs es

  -- A walk whose edges have lengths has a perimeter.
  per-total-rel : ∀ {E} → All Has E → ∃ λ p → Per G L E p
  per-total-rel [] = 0# , nil
  per-total-rel (h ∷ hs) = proj₁ h + proj₁ r , cons (proj₂ h) (proj₂ r)
    where r = per-total-rel hs

  perlens-total-rel : ∀ {E} → All Has E → Sufs E → ∃ λ p → ∃ λ c → PerLens G L E p c
  perlens-total-rel [] _ = 0# , 0# , nil
  perlens-total-rel (h ∷ hs) (s , ss) =
    proj₁ h + proj₁ r , proj₁ s , cons (proj₂ h) (proj₂ (proj₂ r)) (proj₂ s)
    where r = perlens-total-rel hs ss

  -- When every vector has a length.
  all-has : (∀ v → Has v) → ∀ E → All Has E
  all-has total [] = []
  all-has total (e ∷ es) = total e ∷ all-has total es

  sufs-has : (∀ v → Has v) → ∀ E → Sufs E
  sufs-has total [] = tt
  sufs-has total (e ∷ es) = total _ , sufs-has total es

  per-total : (∀ v → Has v) → ∀ E → ∃ λ p → Per G L E p
  per-total total E = per-total-rel (all-has total E)

  perlens-total : (∀ v → Has v) → ∀ E → ∃ λ p → ∃ λ c → PerLens G L E p c
  perlens-total total E = perlens-total-rel (all-has total E) (sufs-has total E)

  -- The lengths needed to clip by X: the edges of the three kept pieces, the
  -- edge pieces at both crossings, the run and its suffix sums.
  record Closed {u c p₀ D U} (X : Cut u c p₀ D U) : Set where
    field
      pre  : All Has (Cut.D₁ X)
      mid  : All Has (Cut.D₃ X ++ Cut.U₁ X)
      post : All Has (Cut.U₃ X)
      ed-has  : Has (Cut.ed X)
      ted-has : Has (scale (Cut.t X) (Cut.ed X))
      ued-has : Has (scale (1ℚ R.- Cut.t X) (Cut.ed X))
      ed′-has  : Has (Cut.ed′ X)
      ted′-has : Has (scale (Cut.s X) (Cut.ed′ X))
      ued′-has : Has (scale (1ℚ R.- Cut.s X) (Cut.ed′ X))
      run-has  : All Has (run X)
      run-sufs : Sufs (run X)

  total-closed : (∀ v → Has v) → ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → Closed X
  total-closed total X = record
    { pre = all-has total (Cut.D₁ X) ; mid = all-has total (Cut.D₃ X ++ Cut.U₁ X)
    ; post = all-has total (Cut.U₃ X)
    ; ed-has = total _ ; ted-has = total _ ; ued-has = total _
    ; ed′-has = total _ ; ted′-has = total _ ; ued′-has = total _
    ; run-has = all-has total (run X) ; run-sufs = sufs-has total (run X) }

  module _ (S : Scaling G) (H : Homogeneous G L S) where

    -- The inequality for abstract data: edge lists D₁, M, U₃, crossing edges
    -- ed, ed′, parameters t, s and a walk W with the edge list
    -- D₁ ++ ed ∷ M ++ ed′ ∷ U₃. Stated without `Cut`, so that no term of a
    -- concrete cut is normalised.
    Assemble : (D₁ M U₃ : List Point) (ed ed′ : Point) (t s : ℚ) (W : List Point) → Set
    Assemble D₁ M U₃ ed ed′ t s W =
      W ≡ D₁ ++ ed ∷ M ++ ed′ ∷ U₃ → 0ℚ R.≤ t → t R.≤ 1ℚ → 0ℚ R.≤ s → s R.≤ 1ℚ →
      ∀ {p₁ p₂ pm z z′ x y x′ y′ p c₀} →
      Per G L D₁ p₁ → Per G L M pm → Per G L U₃ p₂ →
      IsLen ed z → IsLen (scale t ed) x → IsLen (scale (1ℚ R.- t) ed) y →
      IsLen ed′ z′ → IsLen (scale s ed′) x′ → IsLen (scale (1ℚ R.- s) ed′) y′ →
      PerLens G L (scale (1ℚ R.- t) ed ∷ M ++ scale s ed′ ∷ []) p c₀ →
      ∃ λ pc → ∃ λ po →
        Per G L (D₁ ++ scale t ed ∷ sumV (scale (1ℚ R.- t) ed ∷ M ++ scale s ed′ ∷ []) ∷ scale (1ℚ R.- s) ed′ ∷ U₃) pc
        × Per G L W po × pc ≤ po

    pack : ∀ {A B pc po} → Per G L A pc × Per G L B po × pc ≤ po →
      ∃ λ pc → ∃ λ po → Per G L A pc × Per G L B po × pc ≤ po
    pack {pc = pc} {po = po} r = pc , po , r

    assemble-gen : ∀ D₁ M U₃ ed ed′ t s W → Assemble D₁ M U₃ ed ed′ t s W
    assemble-gen D₁ M U₃ ed ed′ t s W refl t≥0 t≤1 s≥0 s≤1 A Mp B le la lb le′ la′ lb′ R =
      pack (clip-per G L {run = scale (1ℚ R.- t) ed ∷ M ++ scale s ed′ ∷ []} refl A Mp B le la lb
        (split-additive G L S H t≥0 t≤1 le la lb) le′ la′ lb′
        (split-additive G L S H s≥0 s≤1 le′ la′ lb′) R)

    assemble : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) {p₁ p₂ pm z z′ x y x′ y′ p c₀} →
      Per G L (Cut.D₁ X) p₁ → Per G L (Cut.D₃ X ++ Cut.U₁ X) pm → Per G L (Cut.U₃ X) p₂ →
      IsLen (Cut.ed X) z → IsLen (scale (Cut.t X) (Cut.ed X)) x → IsLen (scale (1ℚ R.- Cut.t X) (Cut.ed X)) y →
      IsLen (Cut.ed′ X) z′ → IsLen (scale (Cut.s X) (Cut.ed′ X)) x′ → IsLen (scale (1ℚ R.- Cut.s X) (Cut.ed′ X)) y′ →
      PerLens G L (run X) p c₀ →
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × pc ≤ po
    assemble {D = D} {U = U} X = assemble-gen (Cut.D₁ X) (Cut.D₃ X ++ Cut.U₁ X) (Cut.U₃ X) (Cut.ed X) (Cut.ed′ X) (Cut.t X) (Cut.s X)
      (D ++ U) (Cut.edges-eq X) (Cut.t≥0 X) (Cut.t≤1 X) (Cut.s≥0 X) (Cut.s≤1 X)

    -- Theorem (R24 chain inequality). Clipping a closed walk by a half-plane
    -- does not increase its perimeter, given lengths of the vectors in `Closed X`.
    clip-perimeter-rel : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → Closed X →
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × pc ≤ po
    clip-perimeter-rel X K = assemble X
      (proj₂ (per-total-rel pre)) (proj₂ (per-total-rel mid)) (proj₂ (per-total-rel post))
      (proj₂ ed-has) (proj₂ ted-has) (proj₂ ued-has)
      (proj₂ ed′-has) (proj₂ ted′-has) (proj₂ ued′-has)
      (proj₂ (proj₂ (perlens-total-rel run-has run-sufs)))
      where open Closed K

    -- Lengths of the scaled pieces follow from homogeneity: only the edges,
    -- the crossing edges and the suffix sums of the run need lengths.
    closed-from-edges : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
      All Has (Cut.D₁ X) → All Has (Cut.D₃ X ++ Cut.U₁ X) → All Has (Cut.U₃ X) →
      Has (Cut.ed X) → Has (Cut.ed′ X) → Sufs (run X) → Closed X
    closed-from-edges X pre mid post (a , le) (a′ , le′) sufs = record
      { pre = pre ; mid = mid ; post = post
      ; ed-has = a , le ; ted-has = _ , tl ; ued-has = _ , ul
      ; ed′-has = a′ , le′ ; ted′-has = _ , tl′ ; ued′-has = _ , ul′
      ; run-has = (_ , ul) ∷ All.++⁺ mid ((_ , tl′) ∷ [])
      ; run-sufs = sufs }
      where
      open Homogeneous H
      1-≥0 : ∀ {r} → r R.≤ 1ℚ → 0ℚ R.≤ 1ℚ R.- r
      1-≥0 {r} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ r))) (Q.+-monoˡ-≤ (R.- r) h)
      tl  = scale-len (Cut.t≥0 X) le
      ul  = scale-len (1-≥0 (Cut.t≤1 X)) le
      tl′ = scale-len (Cut.s≥0 X) le′
      ul′ = scale-len (1-≥0 (Cut.s≤1 X)) le′

    -- Corollary: the absolute form, when every vector has a length.
    clip-perimeter : (∀ v → Has v) → ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × pc ≤ po
    clip-perimeter total X = clip-perimeter-rel X (total-closed total X)
