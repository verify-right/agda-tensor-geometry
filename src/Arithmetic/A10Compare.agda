{-# OPTIONS --safe --without-K #-}
-- What A.10 needs from the cutting trace: the direction of the comparison.
--
-- Source. Eto, The Integers We Thought We Knew,
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--   e = w − δ.
--   Lemma A.6(d)  e(S ∪ {c ± tν}) ≤ πρ²/t              (far points)
--   Lemma A.8     e(Z⁺) + e(Z⁻) ≤ e(Z)                 (cutting)
--   Lemma A.9     e(Z) ≥ 0
--   Lemma A.10    e(S) ≤ 0 for finite non-collinear S.
--
-- Statement. Put S′ = S ∪ {L, R} and let Z₀ = S′, Z₁, …, Z_k be the sets of
-- the proof of A.10: Z_i is the closed half-plane side Z⁺_{i-1} of Z_{i-1}.
-- By A.8 and A.9, e(Z_i) ≤ e(Z_{i-1}) − e(Z⁻_{i-1}) ≤ e(Z_{i-1}). Also
-- S ⊆ Z_k ⊆ conv S, so w and δ agree on Z_k and S (A.6(a), A.4(c)) and
-- e(S) = e(Z_k). Hence
--
--     e(S) ≤ e(S′)                               i.e.   w S − δ S ≤ w S′ − δ S′.
--
-- A.10 does not compare δ S′ with δ S. Since S ⊆ S′, the price δ is monotone
-- and δ S ≤ δ S′, the opposite of `Price.compare : price S′ ≤ price S` in
-- Arithmetic.A10Finite. That field is false for monotone prices with
-- price {L, R} = 2t (Arithmetic.A10CompareExample). The correct comparison is
-- the comparison of excesses, `ExcessCompare`:
--
--     W_S + price S′ ≤ W_S′ + price S.
--
-- It makes `W-mono` and `Price.compare` unnecessary:
-- `a10-ε-in′ : W_S ≤ price S + ι ε`.
--
-- Results.
--   cut-step        e(Z⁺) + e(Z⁻) ≤ e(Z) and 0 ≤ e(Z⁻) give e(Z⁺) ≤ e(Z).
--   chain           iterating: e(Z_k) ≤ e(Z₀) along a chain of cuts.
--   CutTrace        the missing statement: a chain from S′ to a set with
--                   the excess of S.
--   trace⇒compare   a CutTrace gives e S ≤ e S′.
--   Over.a10-ε-in′  a10-ε-in from ExcessCompare.
--   (Arithmetic.A10CompareExample) price S′ ≤ price S fails for a monotone price.
--
-- Clients. Arithmetic.A10Hull.Excess′.a10-ε-in′ and
-- Arithmetic.A10Limit.Limit.Hyp′.a10-limit′ use `ExcessCompare` in place of
-- `Price.compare`.
--
-- Open hypothesis: `ExcessCompare` (e S ≤ e S′). Arithmetic.EdgeCutChain.edge-trace
-- derives it from a cut along each edge line of conv S (`EdgeCut`: cut geometry,
-- Lemma A.8 split, Lemma A.9 nonnegativity) and hull invariance of e. The
-- width part of the split for masks is Arithmetic.NodeGeomWidth; e on lists
-- of points is identified with e on masks by Arithmetic.MaskListBridge.
module Arithmetic.A10Compare where

open import Arithmetic.A10Finite using (RatHull; InSquare; far-set; Measured; module Nest)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.A10Trace using (farT⁺-gap)
open import Arithmetic.FiniteLengthTower using (FiniteTower)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

------------------------------------------------------------------------
-- Cutting steps and chains of cuts (Lemmas A.8, A.9)

module Excess (K : OrderedDomain) {A : Set} (e : A → OrderedDomain.Carrier K) where
  open OrderedDomain K using (Carrier; _≤_; _+_; -_; +-mono-≤; 0#)
  open Lemmas K hiding (_<_)

  -- One step of the proof of A.10: Z⁺ of a cut of Z.
  cut-step : ∀ {Z Z⁺ Z⁻} → e Z⁺ + e Z⁻ ≤ e Z → 0# ≤ e Z⁻ → e Z⁺ ≤ e Z
  cut-step {Z} {Z⁺} {Z⁻} split nonneg =
    ≤-trans (≤-trans (≤-reflexive (sym (+-identityʳ (e Z⁺)))) (+-mono-≤ ≤-refl nonneg)) split

  -- A chain Z₀ ⇒ Z₁ ⇒ … ⇒ Z_k of steps, each not increasing e.
  chain : {R : A → A → Set} → (∀ {Z Z′} → R Z Z′ → e Z′ ≤ e Z) →
          ∀ {Z₀ Z_k} → Star R Z₀ Z_k → e Z_k ≤ e Z₀
  chain step ε = ≤-refl
  chain step (r ◅ rs) = ≤-trans (chain step rs) (step r)

  -- The statement A.10 needs from the cutting trace: from S′ a chain of
  -- cuts reaches a set Z_k with the excess of S (S ⊆ Z_k ⊆ conv S).
  record CutTrace (R : A → A → Set) (S S′ : A) : Set where
    field
      Z_k : A
      cuts : Star R S′ Z_k
      same : e Z_k ≡ e S

  trace⇒compare : {R : A → A → Set} → (∀ {Z Z′} → R Z Z′ → e Z′ ≤ e Z) →
                  ∀ {S S′} → CutTrace R S S′ → e S ≤ e S′
  trace⇒compare {R} step {S} {S′} T = subst (_≤ e S′) same (chain step cuts)
    where open CutTrace T


------------------------------------------------------------------------
-- A.10 for one ε from the comparison of excesses

module Over (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
            (ε : ℚ) (0<ε : 0ℚ <ℚ ε)
            (RS : RatHull S) (RB : RatHull (far-set cx cy ρ 0<ρ S ε 0<ε))
            (T : FiniteTower (Nest.N cx cy ρ 0<ρ S inbox ε 0<ε RS RB)) where
  open Nest cx cy ρ 0<ρ S inbox ε 0<ε RS RB using (t; ρ<t)
  private
    K = Level.K (FiniteTower.level T)
    E = Level.embedding (FiniteTower.level T)
  open Nest.In cx cy ρ 0<ρ S inbox ε 0<ε RS RB T using (la; width≤hexagon)
  open OrderedDomain K using (Carrier; _≤_; _+_; -_; +-mono-≤)
  open Lemmas K hiding (_<_)
  open Embedding E using (ι)

  S′ : List Vec
  S′ = far-set cx cy ρ 0<ρ S ε 0<ε

  -- A price: monotone under inclusion, with the wire law. No comparison field.
  record PriceData : Set where
    field
      price : List Vec → Carrier
      mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′
      wire : price (L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ []) ≡ ι (t +ℚ t)

  -- Lemma A.10 as used: e S ≤ e S′ for e = W − price.
  ExcessCompare : PriceData → Measured K E RS → Measured K E RB → Set
  ExcessCompare P A B = Measured.W A + price S′ ≤ Measured.W B + price S
    where open PriceData P

  -- W_S ≤ price S + ι ε.
  a10-ε-in′ : (P : PriceData) (A : Measured K E RS) (B : Measured K E RB) →
    ExcessCompare P A B → Measured.W A ≤ PriceData.price P S + ι ε
  a10-ε-in′ P A B cmp =
    ≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ d) :+ (:- d))) refl WA Δ))
    (≤-trans (+-mono-≤ cmp ≤-refl)
    (≤-trans (≤-reflexive (solve 3 (λ b s d → ((b :+ s) :+ (:- d)) := ((b :+ (:- d)) :+ s)) refl WB ΔS Δ))
    (≤-trans (+-mono-≤ excess ≤-refl)
      (≤-reflexive (+-comm (ι ε) ΔS)))))
    where
    open S using (solve; _:+_; :-_; _:=_)
    open PriceData P
    WA = Measured.W A
    WB = Measured.W B
    ΔS = price S
    Δ = price S′
    grows = mono {L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ []} {S′}
      (λ { (here refl) → ∈-++⁺ʳ S (here refl)
         ; (there (here refl)) → ∈-++⁺ʳ S (there (here refl)) })
    excess : WB + - Δ ≤ ι ε
    excess = FPB.far-point-excess K E ρ t ε 0<ρ ρ<t (farT⁺-gap ρ ε 0<ε) la
      (width≤hexagon B) wire grows
