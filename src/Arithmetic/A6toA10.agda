{-# OPTIONS --safe --without-K #-}
-- Assembly of Lemmas A.6-A.10: W_S ≤ price S for every nonempty finite S in a square.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- This is the active proof route. It uses the comparison of excesses
-- e S ≤ e S′ (e = W − price, S′ = S ∪ {L, R}), never `Price.compare`, which is
-- false (Arithmetic.A10CompareExample.not-compare).
--
-- Split by `nc?` (Arithmetic.PlanarHullCollinear):
--   non-collinear S   the rational hulls of S and S′ (Arithmetic.RatHullOf),
--                     W = half perimeter in M (`Measured`), and
--                     Arithmetic.A10Limit.Limit.Hyp′.a10-limit′.
--   collinear S       (a singleton or points on one line) there is no RatHull.
--                     W_S is the width of the segment conv S (Arithmetic.WidthMask.wMask-flat:
--                     the length of [a, c]). The far-point bound is the same
--                     (Arithmetic.FarPointBound.far-point-excess); its length a of
--                     (t − ρ, ρ) comes from `HasRoots`. The comparison is a chain of cuts
--                     from S′ to S (`Excess.CutTrace`).
--
-- Cut traces of collinear S. If S lies on the line y = cy, then S′ is collinear
-- with extreme pair (L, R) and W_S′ = ι(2t); the trace has two cuts, at the end points
-- a and c of S, and ends in S itself. If S is collinear off that line, S′ is
-- non-collinear (a triangle or trapezoid), and the trace cuts along the
-- extreme-pair edges (Arithmetic.PlanarHullCollinear.hull⇔edges-total) instead
-- of the half-plane edges of Arithmetic.EdgeCutChain.edge-trace, which needs
-- non-collinear S.
--
-- Remaining hypotheses are exactly the fields of `A10Hypotheses`:
--   carrier       HasRoots M, NoInfinitesimals M.
--   price         monotone under inclusion, wire law.
--   non-collinear measured hulls in K_ε and M; ExcessCompare (the output of
--                 Arithmetic.EdgeCutChain.edge-trace and the mask-list bridge).
--   collinear     a width function w, a relation R of cuts with e non-increasing
--                 (Lemmas A.8, A.9), a trace from S′ to S, and the hexagon bound
--                 w S′ ≤ ι(2ρ) + 2a.
module Arithmetic.A6toA10 where

open import Arithmetic.A10Compare using (module Excess)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set)
open import Arithmetic.A10Limit using (HasRoots; module Limit)
open import Arithmetic.A10Trace using (farT⁺; farT⁺-gap; farT⁺->; module LimitStep)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullCollinear using (nc?)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RatHullOf using (ratHull; nc-mono)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.Segment using (norm²-nonneg)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary using (¬_)

module Assemble (M : OrderedDomain) (EM : Embedding M) (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where
  open OrderedDomain M using (Carrier; _≤_; _+_; _*_; -_; +-mono-≤; 0#)
  open Lemmas M hiding (_<_)
  open Embedding EM using (ι)
  open Lengths M EM using (IsLenK; mkLen)

  -- Monotone price with the wire law. No comparison field.
  record Price : Set where
    field
      price : List Vec → Carrier
      mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′
      wire : ∀ ε (0<ε : 0ℚ <ℚ ε) →
        price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
             ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ [])
        ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε)

  -- The two far points lie in S′.
  far-grows : ∀ (S : List Vec) ε (0<ε : 0ℚ <ℚ ε) {z} →
    z ∈ (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
        ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) →
    z ∈ far-set cx cy ρ 0<ρ S ε 0<ε
  far-grows S ε 0<ε (here refl) = ∈-++⁺ʳ S (here refl)
  far-grows S ε 0<ε (there (here refl)) = ∈-++⁺ʳ S (there (here refl))

  ------------------------------------------------------------------
  -- Collinear S: singleton or points on one line

  module Col (P : Price) (S : List Vec) where
    open Price P

    S′ : ∀ ε → 0ℚ <ℚ ε → List Vec
    S′ = far-set cx cy ρ 0<ρ S

    record ColData : Set₁ where
      field
        w : List Vec → Carrier
        R′ : List Vec → List Vec → Set
        step : ∀ {Z Z′} → R′ Z Z′ → (w Z′ + - price Z′) ≤ (w Z + - price Z)
        trace : ∀ ε (0<ε : 0ℚ <ℚ ε) → Excess.CutTrace M (λ Z → w Z + - price Z) R′ S (S′ ε 0<ε)
        hex : ∀ ε (0<ε : 0ℚ <ℚ ε) {a} → IsLenK (farT⁺ ρ ε 0<ε -ℚ ρ , ρ) a →
              w (S′ ε 0<ε) ≤ ι (ρ +ℚ ρ) + (a + a)

    module Of (D : ColData) (hr : HasRoots M EM) where
      open ColData D
      open S using (solve; _:+_; :-_; _:=_)

      -- e S ≤ e S′ gives W_S + price S′ ≤ W_S′ + price S.
      excess⇒compare : ∀ {s s′ d d′} → s + - d ≤ s′ + - d′ → s + d′ ≤ s′ + d
      excess⇒compare {s} {s′} {d} {d′} h =
        ≤-trans (≤-reflexive (solve 3 (λ s d d′ → (s :+ d′) := (((s :+ (:- d)) :+ d′) :+ d)) refl s d d′))
        (≤-trans (+-mono-≤ (+-mono-≤ h ≤-refl) ≤-refl)
          (≤-reflexive (solve 3 (λ s′ d d′ → (((s′ :+ (:- d′)) :+ d′) :+ d) := (s′ :+ d)) refl s′ d d′)))

      -- w S ≤ price S + ι ε: far-point excess plus the cut trace.
      a10-ε : ∀ ε (0<ε : 0ℚ <ℚ ε) → w S ≤ price S + ι ε
      a10-ε ε 0<ε =
        ≤-trans (≤-reflexive (solve 2 (λ s d → s := ((s :+ d) :+ (:- d))) refl (w S) Δ))
        (≤-trans (+-mono-≤ cmp ≤-refl)
        (≤-trans (≤-reflexive (solve 3 (λ b s d → ((b :+ s) :+ (:- d)) := ((b :+ (:- d)) :+ s)) refl (w S′ε) (price S) Δ))
        (≤-trans (+-mono-≤ excess ≤-refl)
          (≤-reflexive (+-comm (ι ε) (price S))))))
        where
        open S using (solve; _:+_; :-_; _:=_)
        S′ε = S′ ε 0<ε
        Δ = price S′ε
        v : Vec
        v = farT⁺ ρ ε 0<ε -ℚ ρ , ρ
        r : Σ Carrier (λ r → 0# ≤ r × r * r ≡ ι (norm² v))
        r = hr (norm² v) (norm²-nonneg v)
        la : IsLenK v (proj₁ r)
        la = mkLen (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
        cmp : w S + Δ ≤ w S′ε + price S
        cmp = excess⇒compare (Excess.trace⇒compare M (λ Z → w Z + - price Z) step (trace ε 0<ε))
        excess : w S′ε + - Δ ≤ ι ε
        excess = FPB.far-point-excess M EM ρ (farT⁺ ρ ε 0<ε) ε 0<ρ (farT⁺->  ρ ε 0<ε 0<ρ)
          (farT⁺-gap ρ ε 0<ε) la (hex ε 0<ε la) (wire ε 0<ε) (mono (far-grows S ε 0<ε))

      a10-col : NoInfinitesimals (Lengths.group M EM) ι → w S ≤ price S
      a10-col NI = LimitStep.limit M EM NI a10-ε

------------------------------------------------------------------------
-- The final statement for S = x ∷ xs

module Final (M : OrderedDomain) (EM : Embedding M) (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ)
             (x : Vec) (xs : List Vec) (inbox : InSquare cx cy ρ (x ∷ xs))
             (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
             (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where
  open Assemble M EM cx cy ρ 0<ρ
  open OrderedDomain M using (Carrier; _≤_; _+_)

  S : List Vec
  S = x ∷ xs

  -- Non-collinear S: measured hulls and the comparison of excesses.
  record NCData (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
                (P : Price) (RS : RatHull S)
                (RB′ : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)) : Set₁ where
    open Price P
    field
      -- hulls measured in the towers K_ε
      measK : Limit.TowerMeasured M EM NI hr cx cy ρ 0<ρ S inbox RS RB′
      AM : Measured M EM RS
      measM : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured M EM (RB′ ε 0<ε)
      compare′ : ∀ ε (0<ε : 0ℚ <ℚ ε) →
        Measured.W {M} {EM} {S} {RS} AM + price (far-set cx cy ρ 0<ρ S ε 0<ε)
          ≤ Measured.W {M} {EM} {far-set cx cy ρ 0<ρ S ε 0<ε} {RB′ ε 0<ε} (measM ε 0<ε) + price S

  -- Every remaining hypothesis of A.6-A.10.
  record A10Hypotheses : Set₁ where
    field
      NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)
      hr : HasRoots M EM
      P : Price
      nc-case : (nc : NonCollinear S) → NCData NI hr P (RS nc) (RB nc)
      col-case : ¬ NonCollinear S → Col.ColData P S

  module _ (H : A10Hypotheses) where
    open A10Hypotheses H

    -- The width W_S: half perimeter of the hull, or the width of the segment.
    width′ : Dec (NonCollinear S) → Carrier
    width′ (yes nc) = Measured.W {M} {EM} {S} {RS nc} (NCData.AM (nc-case nc))
    width′ (no ¬nc) = Col.ColData.w (col-case ¬nc) S

    width : Carrier
    width = width′ (nc? S)

    a10′ : (d : Dec (NonCollinear S)) → width′ d ≤ Price.price P S
    a10′ (yes nc) = Limit.a10-measured M EM NI hr cx cy ρ 0<ρ S inbox (RS nc) (RB nc)
      (Price.price P) (Price.mono P) (Price.wire P)
      (NCData.measK (nc-case nc)) (NCData.measM (nc-case nc)) (NCData.AM (nc-case nc)) (NCData.compare′ (nc-case nc))
    a10′ (no ¬nc) = Col.Of.a10-col P S (col-case ¬nc) hr NI

    -- Lemma A.10: W_S ≤ price S.
    a10 : width ≤ Price.price P S
    a10 = a10′ (nc? S)
