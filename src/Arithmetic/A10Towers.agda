{-# OPTIONS --safe --without-K #-}
-- The limit step of A.10 with finite radical towers only.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 (far-point squeeze):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Arithmetic.A10Limit takes one carrier M with square roots of all rationals
-- ≥ 0 (`HasRoots`), which no finite tower has. Here the final comparison
-- W_S ≤ price S + ι ε takes place in the tower K_S of S itself, and the
-- tower K_ε (which depends on ε through the length of (t − ρ, ρ)) is used
-- only inside a common tower K_C ⊇ K_S, K_ε for the proof.
--
-- Setting. K_S = K(qS) carries W_S and price S. For each ε the certificate
-- `Cert` gives a list qC of primes containing qS and the radicands qε of
-- K_ε, and in K_C the price Δ of S ∪ {L, R}_ε with
--   wireΔ   ι(2t) ≤ Δ                   (wire law and monotone price),
--   cmp     j W_S + Δ ≤ f W_{S′} + j(price S)
--           (comparison of excesses, W_{S′} measured in K_ε),
-- where j : K_S → K_C and f : K_ε → K_C are the monotone ι-compatible
-- homomorphisms of Arithmetic.RadicalLift. Δ and W_{S′} need not lie in K_S.
--
-- Results.
--   Sub.sub-hom        K(ps) → K(qs) for ps ⊆ qs is injective, monotone, ι-compatible
--                      (Arithmetic.RadicalLiftInjective) and order-reflecting.
--   cover              a common tower K_C for two lists of primes.
--   a10-ε-towers       W_S ≤ price S + ι ε in K_S.
--   a10-limit-towers   W_S ≤ price S in K_S, from NoInfinitesimals K_S.
-- No HasRoots hypothesis and no real-number carrier.
--
-- Limits. The price must be defined (and the cutting trace must supply `cmp`)
-- in K_C, so `price S′` for S′ = S ∪ {L, R}_ε is only required in a tower
-- containing the radicands of ε; a single price on all finite sets valued in
-- K_S is not available (see the report on A.10 limits).
module Arithmetic.A10Towers where

open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; module Nest)
open import Arithmetic.A10Limit using (module Transport)
open import Arithmetic.A10Trace using (farT⁺; farT⁺-gap; module LimitStep)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower; needs; needs-prime)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PrimeRadicands using (good-primes)
open import Arithmetic.PrimeRoots using (roots)
open import Arithmetic.PrimeSet using (Good′; Extension; extend; Collected; collect)
open import Arithmetic.RadicalLift using (OHom; Roots; tower-hom)
open import Arithmetic.RadicalLiftInjective using (Injective; reflects; tower-hom-injective)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Good; Level; tower)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
  renaming (_+_ to _+ℚ_; _<_ to _<ℚ_)
open import Data.Unit.Base using (tt)
open import Data.Nat.Base using (ℕ)
open import Arithmetic.ProjectionChain using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- The tower of a list of primes

TowerOf : ∀ qs → Good′ qs → Level (map ℕ→ℚ qs)
TowerOf qs g = tower (map ℕ→ℚ qs) (good-primes qs (proj₁ g) (proj₂ g))

------------------------------------------------------------------------
-- Sub-towers

module Sub (qs : List ℕ) (Gq : Good (map ℕ→ℚ qs)) where
  private
    L = tower (map ℕ→ℚ qs) Gq
    MK = Level.K L
    ME = Level.embedding L

  roots-sub : ∀ ps → (∀ {x} → x ∈ ps → x ∈ qs) → Roots MK ME (map ℕ→ℚ ps)
  roots-sub [] _ = tt
  roots-sub (p ∷ ps) sub = roots (map ℕ→ℚ qs) Gq (∈-map⁺ ℕ→ℚ (sub (here refl)))
    , roots-sub ps (λ m → sub (there m))

  -- K(ps) → K(qs) for ps ⊆ qs.
  sub-hom : ∀ ps (Gp : Good (map ℕ→ℚ ps)) → (∀ {x} → x ∈ ps → x ∈ qs) →
    Σ[ H ∈ OHom (Level.K (tower (map ℕ→ℚ ps) Gp)) MK ]
      (∀ q → OHom.f H (Embedding.ι (Level.embedding (tower (map ℕ→ℚ ps) Gp)) q) ≡ Embedding.ι ME q)
  sub-hom ps Gp sub = tower-hom (map ℕ→ℚ ps) Gp MK ME (roots-sub ps sub)

  sub-injective : ∀ ps (Gp : Good (map ℕ→ℚ ps)) (sub : ∀ {x} → x ∈ ps → x ∈ qs) →
    Injective (Level.K (tower (map ℕ→ℚ ps) Gp)) MK (OHom.f (proj₁ (sub-hom ps Gp sub)))
  sub-injective ps Gp sub = tower-hom-injective (map ℕ→ℚ ps) Gp MK ME (roots-sub ps sub)

  -- The embedding reflects the order.
  sub-reflects : ∀ ps (Gp : Good (map ℕ→ℚ ps)) (sub : ∀ {x} → x ∈ ps → x ∈ qs) →
    ∀ {x y} → OrderedDomain._≤_ MK (OHom.f (proj₁ (sub-hom ps Gp sub)) x) (OHom.f (proj₁ (sub-hom ps Gp sub)) y) →
    OrderedDomain._≤_ (Level.K (tower (map ℕ→ℚ ps) Gp)) x y
  sub-reflects ps Gp sub = reflects _ MK (proj₁ (sub-hom ps Gp sub)) (sub-injective ps Gp sub)

------------------------------------------------------------------------
-- A common tower for two lists of primes

cover : ∀ (qS qε : List ℕ) → Good′ qS → Good′ qε →
  Σ[ qC ∈ List ℕ ] (Good′ qC × (∀ {x} → x ∈ qS → x ∈ qC) × (∀ {x} → x ∈ qε → x ∈ qC))
cover qS qε gS gε with extend qε qS (proj₂ gε) gS
... | qC , gC , cov , m = qC , gC , m , (λ {x} h → All.lookup cov h)

-- The radicands of the tower of lengths of vs are distinct primes.
finite-tower-good′ : ∀ vs → Good′ (FiniteTower.radicands (finite-tower vs))
finite-tower-good′ vs = Collected.good (collect (needs vs) (needs-prime vs))

------------------------------------------------------------------------
-- The limit

module Limit (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
  (RS : RatHull S) (RB : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε))
  (qS : List ℕ) (gS : Good′ qS)
  (AS : Measured (Level.K (TowerOf qS gS)) (Level.embedding (TowerOf qS gS)) RS)
  (pS : OrderedDomain.Carrier (Level.K (TowerOf qS gS)))
  -- Any tower with the lengths of the nest for ε, e.g. `Nest.tower` (kept abstract
  -- so that its radicands are not computed).
  (Tε : ∀ ε (0<ε : 0ℚ <ℚ ε) → FiniteTower (Nest.N cx cy ρ 0<ρ S inbox ε 0<ε RS (RB ε 0<ε))) where

  private
    KS = Level.K (TowerOf qS gS)
    ES = Level.embedding (TowerOf qS gS)
    GS = good-primes qS (proj₁ gS) (proj₂ gS)

  qε : ∀ ε (0<ε : 0ℚ <ℚ ε) → List ℕ
  qε ε 0<ε = FiniteTower.radicands (Tε ε 0<ε)

  Kε : ∀ ε (0<ε : 0ℚ <ℚ ε) → OrderedDomain
  Kε ε 0<ε = Level.K (FiniteTower.level (Tε ε 0<ε))

  Eε : ∀ ε (0<ε : 0ℚ <ℚ ε) → Embedding (Kε ε 0<ε)
  Eε ε 0<ε = Level.embedding (FiniteTower.level (Tε ε 0<ε))

  -- Data for one ε in a common tower K_C ⊇ K_S, K_ε.
  record Cert (ε : ℚ) (0<ε : 0ℚ <ℚ ε) : Set₁ where
    field
      qC : List ℕ
      gC : Good′ qC
      subS : ∀ {x} → x ∈ qS → x ∈ qC
      subε : ∀ {x} → x ∈ qε ε 0<ε → x ∈ qC
      B : Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε)

    KC = Level.K (TowerOf qC gC)
    EC = Level.embedding (TowerOf qC gC)
    GC = good-primes qC (proj₁ gC) (proj₂ gC)

    -- j : K_S → K_C and f : K_ε → K_C.
    hS : Σ[ H ∈ OHom KS KC ] (∀ q → OHom.f H (Embedding.ι ES q) ≡ Embedding.ι EC q)
    hS = Sub.sub-hom qC GC qS GS subS

    hε : Σ[ H ∈ OHom (Kε ε 0<ε) KC ] (∀ q → OHom.f H (Embedding.ι (Eε ε 0<ε) q) ≡ Embedding.ι EC q)
    hε = tower-hom (map ℕ→ℚ (qε ε 0<ε)) (FiniteTower.good (Tε ε 0<ε)) KC EC
           (Sub.roots-sub qC GC (qε ε 0<ε) subε)

    field
      Δ : OrderedDomain.Carrier KC
      wireΔ : OrderedDomain._≤_ KC (Embedding.ι EC (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε)) Δ
      cmp : OrderedDomain._≤_ KC
        (OrderedDomain._+_ KC (OHom.f (proj₁ hS) (Measured.W AS)) Δ)
        (OrderedDomain._+_ KC (OHom.f (proj₁ hε) (Measured.W B)) (OHom.f (proj₁ hS) pS))

  module Stage (ε : ℚ) (0<ε : 0ℚ <ℚ ε) (C : Cert ε 0<ε) where
    open Cert C
    open OrderedDomain KC using (_≤_; _+_; -_; +-mono-≤)
    open Lemmas KC hiding (_<_)
    open Embedding EC using (ι)
    open Nest cx cy ρ 0<ρ S inbox ε 0<ε RS (RB ε 0<ε) using (t; ρ<t; module In)
    open In (Tε ε 0<ε) using (a; la; width≤hexagon)
    open OHom (proj₁ hε) using () renaming (f to fε; f-+ to fε-+; f-≤ to fε-≤)
    open OHom (proj₁ hS) using () renaming (f to j; f-+ to j-+)
    module TR = Transport (Eε ε 0<ε) EC (proj₁ hε) (proj₂ hε)
    open S using (solve; _:+_; :-_; _:=_)

    hexagon-C : fε (Measured.W B) ≤ ι (ρ +ℚ ρ) + (fε a + fε a)
    hexagon-C = ≤-trans (fε-≤ (width≤hexagon B))
      (≤-reflexive (trans (fε-+ _ _) (cong₂ _+_ (proj₂ hε _) (fε-+ a a))))

    excess : fε (Measured.W B) + - Δ ≤ ι ε
    excess = FPB.far-point-excess KC EC ρ t ε 0<ρ ρ<t (farT⁺-gap ρ ε 0<ε) (TR.len-hom la)
      hexagon-C refl wireΔ

    W≤C : j (Measured.W AS) ≤ j pS + ι ε
    W≤C = ≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ d) :+ (:- d))) refl (j (Measured.W AS)) Δ))
      (≤-trans (+-mono-≤ cmp ≤-refl)
        (≤-trans (≤-reflexive (solve 3 (λ b s d → ((b :+ s) :+ (:- d)) := ((b :+ (:- d)) :+ s)) refl (fε (Measured.W B)) (j pS) Δ))
          (≤-trans (+-mono-≤ excess ≤-refl)
            (≤-reflexive (+-comm (ι ε) (j pS))))))

    -- W_S ≤ price S + ι ε in K_S, reflected from K_C.
    W≤ : OrderedDomain._≤_ KS (Measured.W AS)
           (OrderedDomain._+_ KS pS (Embedding.ι ES ε))
    W≤ = Sub.sub-reflects qC GC qS GS subS
      (≤-trans W≤C (≤-reflexive (sym (trans (j-+ pS (Embedding.ι ES ε)) (cong (j pS +_) (proj₂ hS ε))))))

  a10-ε-towers : ∀ ε (0<ε : 0ℚ <ℚ ε) → Cert ε 0<ε →
    OrderedDomain._≤_ KS (Measured.W AS) (OrderedDomain._+_ KS pS (Embedding.ι ES ε))
  a10-ε-towers = Stage.W≤

  -- The limit in K_S.
  a10-limit-towers : NoInfinitesimals (Lengths.group KS ES) (Embedding.ι ES) →
    (∀ ε (0<ε : 0ℚ <ℚ ε) → Cert ε 0<ε) → OrderedDomain._≤_ KS (Measured.W AS) pS
  a10-limit-towers NI cert = LimitStep.limit KS ES NI (λ ε 0<ε → a10-ε-towers ε 0<ε (cert ε 0<ε))
