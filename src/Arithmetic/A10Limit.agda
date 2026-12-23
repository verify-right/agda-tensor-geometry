{-# OPTIONS --safe --without-K #-}
-- The limit ε → 0 of A.10 in one ordered domain M.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 (far-point squeeze):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Arithmetic.A10Finite proves W_S ≤ price S + ι ε in a finite radical tower
-- K_ε that depends on ε. The limit needs one domain M that contains the price
-- and W_S and receives a monotone ι-compatible homomorphism from every K_ε.
-- M is a parameter here.
--
-- Assumptions on M.
--   * M is an ordered domain with an Embedding ι and `NoInfinitesimals`.
--   * `HasRoots M ι`: every ι q with q ≥ 0 has a nonnegative square root in M
--     ("total Euclidean lengths"). With it, `tower-hom`
--     (Arithmetic.RadicalLift) gives hom_ε : K_ε → M for every finite tower.
--     No finite radical tower has HasRoots (Arithmetic.NoLengthInTower), and
--     ℚ does not (`ℚ-not-HasRoots`). M is therefore an assumption, for
--     example the real algebraic numbers; it is not constructed here.
--     Not attempted: M as sparse sums of squarefree radicals.
--
-- Generic lemmas (no hypothesis beyond the homomorphism).
--   len-hom, per-hom, measured-hom   a monotone ι-compatible homomorphism
--                                    carries lengths, perimeters and halves.
--   W-unique                         the half perimeter in M is unique.
--
-- Results.
--   a10-ε-M    W_S ≤ price S + ι ε in M, for each rational ε > 0.
--   a10-limit  W_S ≤ price S in M.
--
-- Unconditional: the three transport lemmas, roots-from, ℚ-not-HasRoots.
-- Hypotheses of a10-ε-M and a10-limit (all explicit arguments):
--   1. HasRoots M, NoInfinitesimals M.
--   2. Rational hulls RS of S and RB_ε of S ∪ {L, R} (Arithmetic.A10Finite.RatHull)
--      and their Measured data in the tower K_ε (`meas`), and in M for S (AM).
--   3. A price in M monotone under inclusion, the wire law
--      price {L, R} = ι(2t) and the comparison price (S ∪ {L, R}) ≤ price S
--      for every ε (the comparison comes from the cutting trace,
--      Arithmetic.CutStep, and is not derived).
module Arithmetic.A10Limit where

open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; module Nest)
open import Arithmetic.A10Trace using (farT⁺; farT⁺-gap; farT⁺->; module LimitStep)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.FiniteLengthTower using (FiniteTower)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PolygonPerimeter as PP using (Per; per-unique)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.RadicalLift using (OHom; Roots; tower-hom)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Good; Pos; Level; base)
open import Arithmetic.RadicalIndepExample using (sqrt2-irrational)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.Squarefree using (sf)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

------------------------------------------------------------------------
-- HasRoots

HasRoots : (M : OrderedDomain) → Embedding M → Set
HasRoots M E = ∀ q → 0ℚ ≤ℚ q →
  Σ[ r ∈ OrderedDomain.Carrier M ] (OrderedDomain._≤_ M (OrderedDomain.0# M) r × OrderedDomain._*_ M r r ≡ Embedding.ι E q)

-- Roots of the radicands of a good list.
roots-from : ∀ {M E} → HasRoots M E → ∀ ps → Good ps → Roots M E ps
roots-from hr [] _ = tt
roots-from hr (p ∷ ps) (G , (0≤p , _) , _) = hr p 0≤p , roots-from hr ps G

-- ℚ has no root of 2: HasRoots fails for the base level, so M is not ℚ.
ℚ-not-HasRoots : ¬ HasRoots (Level.K base) (Level.embedding base)
ℚ-not-HasRoots hr with hr two (Q.nonNegative⁻¹ two {{_}})
  where two = ℕ→ℚ (sf 2 (λ ()))
... | r , _ , rr with sqrt2-irrational r 1ℚ
  (trans rr (sym (trans (cong (ℕ→ℚ (sf 2 (λ ())) *ℚ_) (Q.*-identityˡ 1ℚ)) (Q.*-identityʳ _))))
... | _ , 1≡0 = Q.<-irrefl (sym 1≡0) (Q.positive⁻¹ 1ℚ {{_}})

------------------------------------------------------------------------
-- Transport along a monotone ι-compatible homomorphism

module Transport {K M : OrderedDomain} (EK : Embedding K) (EM : Embedding M) (H : OHom K M)
  (comm : ∀ q → OHom.f H (Embedding.ι EK q) ≡ Embedding.ι EM q) where
  private
    module K = OrderedDomain K
    module M = OrderedDomain M
    module LK = Lengths K EK
    module LM = Lengths M EM
  open OHom H

  len-hom : ∀ {v a} → LK.IsLenK v a → LM.IsLenK v (f a)
  len-hom {v} {a} l = record
    { nonneg = subst (M._≤ f a) f-0 (f-≤ (LK.IsLenK.nonneg l))
    ; square = trans (sym (f-* a a)) (trans (cong f (LK.IsLenK.square l)) (comm _)) }

  per-hom : ∀ {es p} → Per LK.group LK.lengths es p → Per LM.group LM.lengths es (f p)
  per-hom PP.nil = subst (Per LM.group LM.lengths []) (sym f-0) PP.nil
  per-hom (PP.cons {a = a} {p = p} l r) =
    subst (Per LM.group LM.lengths _) (sym (f-+ a p)) (PP.cons (len-hom l) (per-hom r))

  measured-hom : ∀ {Z} {RZ : RatHull Z} → Measured K EK RZ → Measured M EM RZ
  measured-hom A = record
    { pp = f (Measured.pp A) ; W = f (Measured.W A)
    ; per = per-hom (Measured.per A)
    ; half = trans (sym (f-+ _ _)) (cong f (Measured.half A)) }

------------------------------------------------------------------------
-- Uniqueness of the half perimeter in M

module Unique (M : OrderedDomain) (EM : Embedding M) where
  open OrderedDomain M using (_≤_; _+_)
  open LimitStep M EM using (double-≤)
  open Lemmas M using (≤-antisym; ≤-reflexive)

  W-unique : ∀ {Z} {RZ : RatHull Z} (A B : Measured M EM RZ) → Measured.W A ≡ Measured.W B
  W-unique A B = ≤-antisym (double-≤ (≤-reflexive e)) (double-≤ (≤-reflexive (sym e)))
    where e = trans (Measured.half A) (trans (per-unique _ _ (Measured.per A) (Measured.per B)) (sym (Measured.half B)))
