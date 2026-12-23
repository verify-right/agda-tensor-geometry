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
-- The comparison in 3 is false in general (Arithmetic.A10Compare). `Hyp′`
-- gives `a10-ε-M′` and `a10-limit′` with the comparison of excesses
--      W_S + price S′ ≤ W_S′ + price S      (in M)
-- in its place, and without monotonicity of W.
-- Superseded: `Hyp` (with `compare`) is not on the active route; use `Hyp′` via
-- Arithmetic.A6toA10.
module Arithmetic.A10Limit where

open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; module Nest)
open import Arithmetic.A10Trace using (farT⁺; farT⁺-gap; farT⁺->; module LimitStep)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower)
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

------------------------------------------------------------------------
-- The limit theorem

module Limit (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
  (RS : RatHull S) (RB : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)) where

  open OrderedDomain M using (Carrier; _≤_; _+_; -_; +-mono-≤)
  open Lemmas M hiding (_<_)
  open Embedding EM using (ι; ι-+)
  open LimitStep M EM using (limit)
  open Unique M EM using (W-unique)

  -- The construction of Arithmetic.A10Finite for each ε. The types below use
  -- `NestAt.N ε 0<ε`. Written as `Nest.N cx cy …`, the list of lengths would be
  -- evaluated whenever two of its occurrences are compared.
  module NestAt (ε : ℚ) (0<ε : 0ℚ <ℚ ε) = Nest cx cy ρ 0<ρ S inbox ε 0<ε RS (RB ε 0<ε)

  -- The finite tower K_ε that carries the lengths needed for ε.
  Tw : ∀ ε (0<ε : 0ℚ <ℚ ε) → FiniteTower (NestAt.N ε 0<ε)
  Tw ε 0<ε = finite-tower _

  Kε : ∀ ε (0<ε : 0ℚ <ℚ ε) → OrderedDomain
  Kε ε 0<ε = Level.K (FiniteTower.level (Tw ε 0<ε))

  Eε : ∀ ε (0<ε : 0ℚ <ℚ ε) → Embedding (Kε ε 0<ε)
  Eε ε 0<ε = Level.embedding (FiniteTower.level (Tw ε 0<ε))

  -- hom_ε : K_ε → M, from the roots in M of the radicands of K_ε.
  hom : ∀ ε (0<ε : 0ℚ <ℚ ε) →
    Σ[ H ∈ OHom (Kε ε 0<ε) M ] (∀ q → OHom.f H (Embedding.ι (Eε ε 0<ε) q) ≡ ι q)
  hom ε 0<ε = tower-hom (map ℕ→ℚ (FiniteTower.radicands T)) (FiniteTower.good T) M EM
    (roots-from hr _ (FiniteTower.good T))
    where T = Tw ε 0<ε

  private
    far : ∀ ε (0<ε : 0ℚ <ℚ ε) → List Vec
    far = far-set cx cy ρ 0<ρ S

  -- One ε, for any finite tower T that carries the lengths and any
  -- homomorphism H from T to M. The computed tower Tw ε enters only when the
  -- lemmas are applied, so the type checker never unfolds it here.
  module Stage (price : List Vec → Carrier)
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′)
    (ε : ℚ) (0<ε : 0ℚ <ℚ ε)
    (wire : price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε))
    (T : FiniteTower (NestAt.N ε 0<ε))
    (H : OHom (Level.K (FiniteTower.level T)) M)
    (H-ι : ∀ q → OHom.f H (Embedding.ι (Level.embedding (FiniteTower.level T)) q) ≡ ι q) where

    private
      K = Level.K (FiniteTower.level T)
      E = Level.embedding (FiniteTower.level T)
      open NestAt ε 0<ε using (t; ρ<t; module In)
      open In T using (a; la; W-mono; width≤hexagon)
      open OHom H using (f; f-+; f-≤)
      module TR = Transport E EM H H-ι
      open S using (solve; _:+_; :-_; _:=_)
      Δ = price (far ε 0<ε)

    -- The half perimeter in M is the image of the one in the tower.
    W-image : ∀ {Z} {RZ : RatHull Z} (AM : Measured M EM RZ) (A : Measured K E RZ) →
      Measured.W AM ≡ f (Measured.W A)
    W-image AM A = W-unique AM (TR.measured-hom A)

    excess : (B : Measured K E (RB ε 0<ε)) → f (Measured.W B) + - Δ ≤ ι ε
    excess B = FPB.far-point-excess M EM ρ t ε 0<ρ ρ<t (farT⁺-gap ρ ε 0<ε) (TR.len-hom la) hexagon wire grows
      where
      hexagon : f (Measured.W B) ≤ ι (ρ +ℚ ρ) + (f a + f a)
      hexagon = ≤-trans (f-≤ (width≤hexagon B))
        (≤-reflexive (trans (f-+ _ _) (cong₂ _+_ (H-ι _) (f-+ a a))))
      grows = mono (∈-++⁺ʳ S)

    bound : Measured K E RS → Measured K E (RB ε 0<ε) → (AM : Measured M EM RS) →
      Δ ≤ price S → Measured.W AM ≤ price S + ι ε
    bound A B AM compare = ≤-trans (≤-reflexive (W-image AM A))
      (≤-trans (f-≤ (W-mono A B))
        (≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ (:- d)) :+ d)) refl (f (Measured.W B)) Δ))
          (≤-trans (+-mono-≤ (excess B) compare)
            (≤-reflexive (+-comm (ι ε) (price S))))))

    bound′ : Measured K E (RB ε 0<ε) → (BM : Measured M EM (RB ε 0<ε)) (AM : Measured M EM RS) →
      Measured.W AM + Δ ≤ Measured.W BM + price S → Measured.W AM ≤ price S + ι ε
    bound′ B BM AM compare = ≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ d) :+ (:- d))) refl (Measured.W AM) Δ))
      (≤-trans (+-mono-≤ (subst (λ x → Measured.W AM + Δ ≤ x + price S) (W-image BM B) compare) ≤-refl)
        (≤-trans (≤-reflexive (solve 3 (λ b s d → ((b :+ s) :+ (:- d)) := ((b :+ (:- d)) :+ s)) refl (f (Measured.W B)) (price S) Δ))
          (≤-trans (+-mono-≤ (excess B) ≤-refl)
            (≤-reflexive (+-comm (ι ε) (price S))))))

  module Hyp
    (price : List Vec → Carrier)
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε))
    (compare : ∀ ε (0<ε : 0ℚ <ℚ ε) → price (far-set cx cy ρ 0<ρ S ε 0<ε) ≤ price S)
    (meas : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Kε ε 0<ε) (Eε ε 0<ε) RS × Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε))
    (AM : Measured M EM RS) where

    -- W_S ≤ price S + ι ε in M, for each rational ε > 0.
    a10-ε-M : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured.W AM ≤ price S + ι ε
    a10-ε-M ε 0<ε = Stage.bound price mono ε 0<ε (wire ε 0<ε) (Tw ε 0<ε) (proj₁ (hom ε 0<ε)) (proj₂ (hom ε 0<ε))
      (proj₁ (meas ε 0<ε)) (proj₂ (meas ε 0<ε)) AM (compare ε 0<ε)

    -- The limit: W_S ≤ price S in M.
    a10-limit : Measured.W AM ≤ price S
    a10-limit = limit NI a10-ε-M

  -- The same theorems with `ExcessCompare` (e S ≤ e S′, e = W − price)
  -- instead of `compare`. W_S′ is measured in M, W_S′ = hom_ε(W_S′ in K_ε).
  module Hyp′
    (price : List Vec → Carrier)
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε))
    (measK : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε))
    (measM : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured M EM (RB ε 0<ε))
    (AM : Measured M EM RS)
    (compare′ : ∀ ε (0<ε : 0ℚ <ℚ ε) →
      Measured.W AM + price (far-set cx cy ρ 0<ρ S ε 0<ε) ≤ Measured.W (measM ε 0<ε) + price S) where

    a10-ε-M′ : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured.W AM ≤ price S + ι ε
    a10-ε-M′ ε 0<ε = Stage.bound′ price mono ε 0<ε (wire ε 0<ε) (Tw ε 0<ε) (proj₁ (hom ε 0<ε)) (proj₂ (hom ε 0<ε))
      (measK ε 0<ε) (measM ε 0<ε) AM (compare′ ε 0<ε)

    a10-limit′ : Measured.W AM ≤ price S
    a10-limit′ = limit NI a10-ε-M′

  -- The hypothesis `measK` of `Hyp′` for use in a record. The positivity check
  -- evaluates the types of record fields, here the towers K_ε, and runs out of
  -- memory. An opaque type is not evaluated.
  opaque
    TowerMeasured : Set
    TowerMeasured = ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε)

    tower-measured : (∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε)) → TowerMeasured
    tower-measured m = m

    measured-at : TowerMeasured → ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Kε ε 0<ε) (Eε ε 0<ε) (RB ε 0<ε)
    measured-at m = m

  a10-measured :
    (price : List Vec → Carrier)
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε))
    (measK : TowerMeasured)
    (measM : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured M EM (RB ε 0<ε))
    (AM : Measured M EM RS)
    (compare′ : ∀ ε (0<ε : 0ℚ <ℚ ε) →
      Measured.W AM + price (far-set cx cy ρ 0<ρ S ε 0<ε) ≤ Measured.W (measM ε 0<ε) + price S) →
    Measured.W AM ≤ price S
  a10-measured price mono wire measK measM AM compare′ =
    Hyp′.a10-limit′ price mono wire (measured-at measK) measM AM compare′
