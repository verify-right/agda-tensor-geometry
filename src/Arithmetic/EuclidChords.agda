{-# OPTIONS --safe --without-K #-}
-- Calibration weights from a sorted chain of unit vectors.
--
-- For unit vectors a₁,…,a_m of the upper half plane, sorted by angle, with a_{m+1} = −a₁, let
-- dⱼ = a_{j+1} − aⱼ and D = [(½ dⱼ, 1)]. For every edge e with e = N·aᵢ (N ≥ 0, aᵢ in the list)
--
--   cabD D e = Σⱼ |⟨½ dⱼ, e⟩| = ½ N Σⱼ |⟨dⱼ,aᵢ⟩| = N         (Arithmetic.UnitChain.chain-variation).
--
-- So D is calibrated for the Euclidean length on all edges parallel to some aᵢ.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.EuclidChords (K : OrderedDomain) (E : Embedding K) where

open OrderedDomain K
open Lemmas K hiding (_<_)
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open Operations (standard K) using (∣_∣)
private module L = Laws K (standard K)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Arithmetic.UnitChord K using (V; dotV; subV; negV; Unit)
open import Arithmetic.UnitChain K
open import Arithmetic.ZonogonWidthDir K E
open import Arithmetic.DirectionalWidthDir K E using (Dir; dotP)
import Arithmetic.ChainSpreadOver K (standard K) as C
import Arithmetic.ProjectionChainEmbed K E as Em
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (1ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

chords : V → List V → List V
chords p [] = []
chords p (q ∷ qs) = subV q p ∷ chords q qs

incs-chords : ∀ a p qs → incs a p qs ≡ map (λ d → dotV d a) (chords p qs)
incs-chords a p [] = refl
incs-chords a p (q ∷ qs) = cong (dotV (subV q p) a ∷_) (incs-chords a q qs)

mkW : V → Dir × Carrier
mkW d = (ι ½ * proj₁ d , ι ½ * proj₂ d) , 1#

-- Weights of the chords of the closed chain h ∷ rest ∷ −h.
chordsD : List V → WeightsD
chordsD [] = []
chordsD (h ∷ rest) = map mkW (chords h (rest ++ negV h ∷ []))

nonneg-map : ∀ ds → NonNegD (map mkW ds)
nonneg-map [] = []
nonneg-map (d ∷ ds) = 0≤1 ∷ nonneg-map ds

private
  abs-scale′ : ∀ {c} x → 0# ≤ c → ((0# ≤ x) ⊎ (x ≤ 0#)) → ∣ c * x ∣ ≡ c * ∣ x ∣
  abs-scale′ {c} x 0≤c (inj₁ 0≤x) = trans (L.0≤p⇒∣p∣≡p (mul⁺ 0≤c 0≤x)) (cong (c *_) (sym (L.0≤p⇒∣p∣≡p 0≤x)))
  abs-scale′ {c} x 0≤c (inj₂ x≤0) = trans (L.p≤0⇒∣p∣≡-p (L.*-nonneg-nonpos 0≤c x≤0))
    (trans (solve 2 (λ c x → (:- (c :* x)) := (c :* (:- x))) refl c x) (cong (c *_) (sym (L.p≤0⇒∣p∣≡-p x≤0))))

  abs-scale : ∀ {c x} → 0# ≤ c → ∣ c * x ∣ ≡ c * ∣ x ∣
  abs-scale {c} {x} 0≤c = abs-scale′ x 0≤c (≤-total 0# x)

-- Per-edge cost of the chord weights, for an edge e = N·b.
cab-chords : ∀ ds e b N → 0# ≤ N → N * proj₁ b ≡ ι (proj₁ e) → N * proj₂ b ≡ ι (proj₂ e) →
  cabD (map mkW ds) e ≡ (ι ½ * N) * C.absSum (map (λ d → dotV d b) ds)
cab-chords [] e b N 0≤N s₁ s₂ = sym (*-zeroʳ (ι ½ * N))
cab-chords (d ∷ ds) e b N 0≤N s₁ s₂ =
  trans (cong₂ _+_ (cong (1# *_) (trans (cong ∣_∣ dot-eq) (abs-scale (mul⁺ 0≤ι½ 0≤N)))) (cab-chords ds e b N 0≤N s₁ s₂))
    (solve 3 (λ c y r → ((con (+ 1) :* (c :* y)) :+ (c :* r)) := (c :* (y :+ r))) refl (ι ½ * N) ∣ dotV d b ∣ (C.absSum (map (λ d → dotV d b) ds)))
  where
  0≤ι½ : 0# ≤ ι ½
  0≤ι½ = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (Q.nonNegative⁻¹ ½))
  dot-eq : dotP (ι ½ * proj₁ d , ι ½ * proj₂ d) e ≡ (ι ½ * N) * dotV d b
  dot-eq = trans (cong₂ (λ x y → (ι ½ * proj₁ d) * x + (ι ½ * proj₂ d) * y) (sym s₁) (sym s₂))
             (solve 6 (λ h d₁ d₂ N b₁ b₂ → ((h :* d₁) :* (N :* b₁) :+ (h :* d₂) :* (N :* b₂)) := ((h :* N) :* (d₁ :* b₁ :+ d₂ :* b₂))) refl (ι ½) (proj₁ d) (proj₂ d) N (proj₁ b) (proj₂ b))

private
  half-N : ∀ N → (ι ½ * N) * (1# + 1#) ≡ N
  half-N N = trans (solve 2 (λ h N → ((h :* N) :* (con (+ 1) :+ con (+ 1))) := ((h :+ h) :* N)) refl (ι ½) N)
    (trans (cong (_* N) (trans (sym (ι-+ ½ ½)) (trans (cong ι (refl {x = 1ℚ})) ι-1)))
      (solve 1 (λ N → (con (+ 1) :* N) := N) refl N))

-- The chord weights of a sorted list of unit vectors are calibrated on every edge e = N·b, b in the list.
chordsD-cal : ∀ as → All Good as → AllPairs Before as → ∀ {b e N} → b ∈ as → 0# ≤ N →
  N * proj₁ b ≡ ι (proj₁ e) → N * proj₂ b ≡ ι (proj₂ e) → cabD (chordsD as) e ≡ N
chordsD-cal [] _ _ ()
chordsD-cal (h ∷ rest) gall sorted {b} b∈ 0≤N s₁ s₂ =
  trans (cab-chords (chords h cyc) _ b _ 0≤N s₁ s₂)
    (trans (cong (λ t → (ι ½ * _) * t) (trans (cong C.absSum (sym (incs-chords b h cyc))) (chain-variation h rest b b∈ (All.lookup gall b∈) gall sorted)))
      (half-N _))
  where cyc = rest ++ negV h ∷ []

nonneg-chords : ∀ as → NonNegD (chordsD as)
nonneg-chords [] = []
nonneg-chords (h ∷ rest) = nonneg-map _
