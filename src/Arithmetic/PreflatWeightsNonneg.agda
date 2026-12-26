{-# OPTIONS --safe --without-K #-}
open import Data.Product.Base using (Σ)

-- Theorem `weightsNonneg`. Every term of the finite Crofton price has a nonnegative weight.
--
-- A term of `price rk sites` comes from a sector (A , B) of `sectors sites` and two consecutive
-- sites p, q of `orderOn (A ⊞ B) sites`, and has the weight ¼·wt (q ⊟ p) A B. Then
--
--   * ⟨A⊞B, q ⊟ p⟩ ≥ 0, because the order is sorted by ⟨A⊞B, ·⟩;
--   * the sector keeps the order of the sites (`sectors-siteCompat`): ⟨A, q⊟p⟩ and ⟨B, q⊟p⟩
--     are both ≥ 0, or both ≤ 0. In the second case their sum ⟨A⊞B, q⊟p⟩ ≥ 0 forces both to be 0;
--   * 0 < cross A B for a sector (`sectors-strict`);
--   * `CroftonWeight.weight-nonneg` gives 0 ≤ weightNum, and the denominator ℓA·ℓB is ≥ 0.
--
-- No condition on the sites is needed: a repeated site gives the gap 0 and weight 0.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)

module Arithmetic.PreflatWeightsNonneg (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonArcs using (sectors-strict)
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonCyclicSum using (dot-⊟)
open import Arithmetic.CroftonOrderOn using (orderOn-↭; orderOn-sorted)
import Arithmetic.CroftonRay as CR
open import Arithmetic.CroftonSectors using (sectors; orderOn; _⊟_; _⊞_; dot-⊞; tie⇒zero-dots; Compat)
open import Arithmetic.CroftonSiteCompat using (sectors-siteCompat)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWeight as CWt
import Arithmetic.CroftonWire as CW
open import Arithmetic.FracOrderedGroup using (fracOrdered)
open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)
import Arithmetic.PreflatPriceRank as PR
open import Arithmetic.ProjectionChain using (Vec; dot; cross)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
import Data.Integer.Base as ℤ
import Data.Rational.Base
import Data.List.Relation.Unary.All.Properties as ALP
import Data.Nat.Base as ℕ
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

module KD = OrderedDomain K
module KL = Lemmas K
open KD using (Carrier; 0#; 1#; mul⁺)
open Embedding E using (ι; ι-0; ι-1; ι-≤)
open Lengths K E using (IsLenK)
open TS.WithTotal K E tl using (price; sectorTerms)
open CS.WithTotal K E tl using (wt)
open CR.WithTotal K E tl using (mkRay; φV-ray)
open CP.Frac

private
  G : OrderedAbGroup
  G = fracOrdered K E
  Frac = CP.Frac K E
  P : Frac → Set
  P = OrderedAbGroup.P G

------------------------------------------------------------------------
-- The gap between sorted sites has nonnegative projections on the sector

gap-dots : ∀ sites {A B p q} → (A , B) ∈ sectors sites → p ∈ sites → q ∈ sites →
  dot (A ⊞ B) p ≤ dot (A ⊞ B) q → (0ℚ ≤ dot A (q ⊟ p)) × (0ℚ ≤ dot B (q ⊟ p))
gap-dots sites {A} {B} {p} {q} m mp mq h = go (sectors-siteCompat sites m q p mq mp)
  where
  m≥0 : 0ℚ ≤ dot A (q ⊟ p) + dot B (q ⊟ p)
  m≥0 = subst (0ℚ ≤_) (trans (sym (dot-⊟ (A ⊞ B) q p)) (dot-⊞ A B (q ⊟ p))) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ (dot (A ⊞ B) p)))) (Q.+-monoˡ-≤ (- dot (A ⊞ B) p) h))
  go : Compat A B (q ⊟ p) → (0ℚ ≤ dot A (q ⊟ p)) × (0ℚ ≤ dot B (q ⊟ p))
  go (inj₁ c) = c
  go (inj₂ (ha , hb)) = Q.≤-reflexive (sym (proj₁ z)) , Q.≤-reflexive (sym (proj₂ z))
    where
    z = tie⇒zero-dots {A} {B} {q ⊟ p} (inj₂ (ha , hb))
      (subst (_≡ 0ℚ) (sym (dot-⊞ A B (q ⊟ p)))
        (Q.≤-antisym (Q.≤-trans (Q.+-mono-≤ ha hb) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))) m≥0))

------------------------------------------------------------------------
-- The weight of a gap with nonnegative projections

private
  0≤ι : ∀ {x} → 0ℚ ≤ x → 0# KD.≤ ι x
  0≤ι h = KL.≤-trans (KL.≤-reflexive (sym ι-0)) (ι-≤ h)

-- A vector with positive cross product with another is nonzero.
open import Arithmetic.CroftonRay using (zeroP)

cross-nz : ∀ {A B} → 0ℚ < cross A B → A ≢ zeroP
cross-nz {A} {B} h refl = Q.<-irrefl (sym (z B)) h
  where z : ∀ B → cross zeroP B ≡ 0ℚ
        z (b₁ , b₂) = go b₁ b₂
          where go : ∀ b₁ b₂ → 0ℚ * b₂ - 0ℚ * b₁ ≡ 0ℚ
                go = solve-∀

cross-nz′ : ∀ {A B} → 0ℚ < cross A B → B ≢ zeroP
cross-nz′ {A} {B} h refl = Q.<-irrefl (sym (z A)) h
  where z : ∀ A → cross A zeroP ≡ 0ℚ
        z (a₁ , a₂) = go a₁ a₂
          where go : ∀ a₁ a₂ → a₁ * 0ℚ - a₂ * 0ℚ ≡ 0ℚ
                go = solve-∀

wt-nonneg : ∀ {A B d} → 0ℚ < cross A B → 0ℚ ≤ dot A d → 0ℚ ≤ dot B d → P (wt d A B)
wt-nonneg {A} {B} {d} hc hA hB =
  OrderedAbGroup.P-cong G {sw} {wt d A B} (CP.≈-sym K E {wt d A B} {sw} wt≈sw)
    (mul⁺ (CWt.weight-nonneg K E {A} {B} {d} {len RA} {len RB} (CP.Ray.isLen RA) (CP.Ray.isLen RB) hA hB hc)
          (mul⁺ (IsLenK.nonneg (CP.Ray.isLen RA)) (IsLenK.nonneg (CP.Ray.isLen RB))))
  where
  open CP.Ray
  RA RB : CP.Ray K E
  RA = mkRay A (cross-nz {A} {B} hc)
  RB = mkRay B (cross-nz′ {A} {B} hc)
  sw : Frac
  sw = CP.sectorWeight K E d RA RB
  wt≈sw : CP._≈_ K E (wt d A B) sw
  wt≈sw = CP.⊟-cong K E {CR.WithTotal.φV K E tl d A} {CP.φ K E d RA} {CR.WithTotal.φV K E tl d B} {CP.φ K E d RB}
    (φV-ray d RA) (φV-ray d RB)

------------------------------------------------------------------------
-- The calibration 1/4 preserves nonnegativity

quarter-nonneg : ∀ {x} → P x → P (CW.quarter K E x)
quarter-nonneg {x} px = subst (0# KD.≤_) (sym e) (mul⁺ four≥0 px)
  where
  four≥0 : 0# KD.≤ CW.four K E
  four≥0 = KL.add⁺ (KL.add⁺ one≥0 one≥0) (KL.add⁺ one≥0 one≥0)
    where one≥0 : 0# KD.≤ 1#
          one≥0 = KL.≤-trans (KL.≤-reflexive (sym ι-0)) (KL.≤-trans (ι-≤ (Data.Rational.Base.*≤* (ℤ.+≤+ ℕ.z≤n))) (KL.≤-reflexive ι-1))
  e : num x KD.* (CW.four K E KD.* den x) ≡ CW.four K E KD.* (num x KD.* den x)
  e = KL.S.solve 3 (λ n f d → n KL.S.:* (f KL.S.:* d) KL.S.:= f KL.S.:* (n KL.S.:* d)) refl (num x) (CW.four K E) (den x)

------------------------------------------------------------------------
-- Lifting through cutTerms, concatMap and calibrate

cut-all : ∀ (rk : List Point → ℕ) (w : Point → Frac) (sites : List Point) (m : Vec) →
  (∀ p q → p ∈ sites → q ∈ sites → dot m p ≤ dot m q → P (w (q ⊟ p))) →
  ∀ pre L → All (_∈ sites) L → AllPairs (λ a b → dot m a ≤ dot m b) L →
  All (λ t → P (proj₂ t)) (CP.cutTerms rk w _⊟_ pre L)
cut-all rk w sites m G pre [] _ _ = All.[]
cut-all rk w sites m G pre (p ∷ []) _ _ = All.[]
cut-all rk w sites m G pre (p ∷ q ∷ ps) (mp All.∷ mq All.∷ ms) ((r All.∷ _) AP.∷ aps) =
  G p q mp mq r All.∷ cut-all rk w sites m G (pre ++ p ∷ []) (q ∷ ps) (mq All.∷ ms) aps

sector-all : ∀ rk sites {A B} → (A , B) ∈ sectors sites → 0ℚ < cross A B →
  All (λ t → P (proj₂ t)) (sectorTerms rk sites (A , B))
sector-all rk sites {A} {B} m hc =
  cut-all rk (λ d → wt d A B) sites (A ⊞ B)
    (λ p q mp mq h → let g = gap-dots sites m mp mq h in wt-nonneg {A} {B} hc (proj₁ g) (proj₂ g))
    [] (orderOn (A ⊞ B) sites)
    (All-resp-↭ (↭-sym (orderOn-↭ (A ⊞ B) sites)) (All.tabulate {xs = sites} (λ x → x)))
    (orderOn-sorted (A ⊞ B) sites)

concat-all : ∀ rk sites (ss : List (Vec × Vec)) →
  All (λ s → s ∈ sectors sites) ss → All (λ s → 0ℚ < cross (proj₁ s) (proj₂ s)) ss →
  All (λ t → P (proj₂ t)) (concatMap (sectorTerms rk sites) ss)
concat-all rk sites [] _ _ = All.[]
concat-all rk sites ((A , B) ∷ ss) (m All.∷ ms) (hc All.∷ hcs) =
  ALP.++⁺ (sector-all rk sites m hc) (concat-all rk sites ss ms hcs)

calibrate-all : ∀ {L : List (ℕ × Frac)} → All (λ t → P (proj₂ t)) L →
  All (λ t → P (proj₂ t)) (TS.calibrate K E L)
calibrate-all {[]} All.[] = All.[]
calibrate-all {t ∷ L} (px All.∷ ps) = quarter-nonneg {proj₂ t} px All.∷ calibrate-all {L} ps

-- Theorem. Every term of the Crofton price has a nonnegative weight.
weightsNonneg : PR.WeightsNonneg K E tl
weightsNonneg sites = calibrate-all
  (concat-all (λ _ → 1) sites (sectors sites) (All.tabulate {xs = sectors sites} (λ x → x)) (sectors-strict sites))
