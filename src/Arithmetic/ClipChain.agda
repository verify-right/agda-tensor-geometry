{-# OPTIONS --safe --without-K #-}
-- Perimeter monotonicity of nested polygons (G4), by successive clipping.
--
-- Let P and Q be polygons whose vertex hulls satisfy Hull P ⊆ Hull Q, and let
-- the vertices Z of P be not all collinear. Clip Q successively by the closed
-- half-plane 0 ≤ orient a b · of every supporting edge a→b of Z
-- (Arithmetic.ClipStep.clip-step, one step per pair a, b ∈ Z). Each step keeps
-- the perimeter from rising and every vertex of Z inside the hull, so no
-- two-sidedness test is needed: a vertex of Z is the witness required by
-- `clip-step`. The final polygon Q′ has Hull Q′ = Hull Q ∩ ⋂ half-planes,
-- which is Hull P by Arithmetic.PlanarHullEdges.hull⇔edges. Arithmetic.PolygonHullWidth.per-hull
-- gives Per P = Per Q′ ≤ Per Q.
--
-- Theorem `per-mono`. The vectors N (edges of P and those listed by the steps)
-- depend only on P and Q. If N has lengths in an ordered domain K with an
-- embedding of ℚ, then Per P ≤ Per Q in K.
-- Theorem `per-mono-finite`. A radical tower with lengths of N exists
-- (Arithmetic.FiniteLengthTower), hence Per P ≤ Per Q there.
module Arithmetic.ClipChain where

open import Arithmetic.ClipPerimeter using (Has; per-total-rel)
open import Arithmetic.ClipStep
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PerStep
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarHullEdges using (Supports; InEdgeHalfPlanes; hull⇔edges)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.PolygonHullWidth using (per-hull)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; vertices)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Mem
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open Calc QPlane using (Conv; conv-mono; conv-idem; gen)

------------------------------------------------------------------------
-- The half-plane of an edge: 0 ≤ orient a b x ⇔ c ≤ ⟨u,x⟩.

nrm : Point → Point → Vec
nrm a b = (- (proj₂ (diff b a))) , proj₁ (diff b a)

lvl : Point → Point → ℚ
lvl a b = dot (nrm a b) a

private
  orient≡ : ∀ a b x → orient a b x ≡ dot (nrm a b) x - lvl a b
  orient≡ (a₁ , a₂) (b₁ , b₂) (x₁ , x₂) = lem a₁ a₂ b₁ b₂ x₁ x₂
    where
    lem : ∀ a₁ a₂ b₁ b₂ x₁ x₂ →
      (b₁ - a₁) * (x₂ - a₂) - (b₂ - a₂) * (x₁ - a₁) ≡
      ((- (b₂ - a₂)) * x₁ + (b₁ - a₁) * x₂) - ((- (b₂ - a₂)) * a₁ + (b₁ - a₁) * a₂)
    lem = solve-∀

  t+[s-t] : ∀ t s → t + (s - t) ≡ s
  t+[s-t] = solve-∀

  sub≥ : ∀ {s t} → 0ℚ ≤ s - t → t ≤ s
  sub≥ {s} {t} h = subst₂ _≤_ (Q.+-identityʳ t) (t+[s-t] t s) (Q.+-monoʳ-≤ t h)

  sub≤ : ∀ {s t} → t ≤ s → 0ℚ ≤ s - t
  sub≤ {s} {t} h = subst (_≤ s - t) (Q.+-inverseʳ t) (Q.+-monoˡ-≤ (- t) h)

orient→ge : ∀ {a b x} → 0ℚ ≤ orient a b x → lvl a b ≤ dot (nrm a b) x
orient→ge {a} {b} {x} h = sub≥ (subst (0ℚ ≤_) (orient≡ a b x) h)

ge→orient : ∀ {a b x} → lvl a b ≤ dot (nrm a b) x → 0ℚ ≤ orient a b x
ge→orient {a} {b} {x} h = subst (0ℚ ≤_) (sym (orient≡ a b x)) (sub≤ h)

------------------------------------------------------------------------
-- Successive clipping by the supporting edges of Z

module _ (Z : List Point) where

  -- x lies in the half-plane of every supporting edge in the list.
  Keeps : List (Point × Point) → Point → Set
  Keeps [] x = ⊤
  Keeps ((a , b) ∷ ps) x = (Supports Z a b → 0ℚ ≤ orient a b x) × Keeps ps x

  keeps-z : ∀ ps {z} → z ∈ Z → Keeps ps z
  keeps-z [] _ = tt
  keeps-z ((a , b) ∷ ps) m = (λ s → s m) , keeps-z ps m

  keeps-lookup : ∀ {ps a b x} → (a , b) ∈ ps → Keeps ps x → Supports Z a b → 0ℚ ≤ orient a b x
  keeps-lookup {(a , b) ∷ ps} (here refl) (k , _) = k
  keeps-lookup {_ ∷ ps} (there m) (_ , ks) = keeps-lookup m ks

  keeps-intro : ∀ {x} ps → (∀ {a b} → (a , b) ∈ ps → Supports Z a b → 0ℚ ≤ orient a b x) → Keeps ps x
  keeps-intro [] _ = tt
  keeps-intro ((a , b) ∷ ps) h = h (here refl) , keeps-intro ps (λ m → h (there m))

  supports? : ∀ a b → Dec (Supports Z a b)
  supports? a b with All.all? (λ z → 0ℚ Q.≤? orient a b z) Z
  ... | yes all = yes (λ m → All.lookup all m)
  ... | no ¬all = no (λ s → ¬all (All.tabulate s))

  -- One clipping step, or none when the edge does not support Z.
  record One (Q : Polygon) (q : Vec) (a b : Point) : Set₁ where
    field
      Q₁ : Polygon
      q₁ : Vec
      ⊆ : ∀ {x} → Hull Q₁ q₁ x → Hull Q q x × (Supports Z a b → 0ℚ ≤ orient a b x)
      ⊇ : ∀ {x} → Hull Q q x → (Supports Z a b → 0ℚ ≤ orient a b x) → Hull Q₁ q₁ x
      N : List Point
      per : PerStep Q₁ Q N

  one : ∀ {z₀} → z₀ ∈ Z → ∀ Q q a b → (∀ {z} → z ∈ Z → Hull Q q z) → Dec (Supports Z a b) → One Q q a b
  one z₀∈ Q q a b W (no ns) = record
    { Q₁ = Q ; q₁ = q ; ⊆ = λ h → h , (λ s → ⊥-elim (ns s)) ; ⊇ = λ h _ → h
    ; N = edges Q ; per = per-step-refl Q }
    where open import Data.Empty using (⊥-elim)
  one {z₀} z₀∈ Q q a b W (yes s) = record
    { Q₁ = C.Q ; q₁ = C.q
    ; ⊆ = λ h → proj₁ (C.⊆ h) , (λ _ → ge→orient {a} {b} (proj₂ (C.⊆ h)))
    ; ⊇ = λ h f → C.⊇ h (orient→ge {a} {b} (f s))
    ; N = C.N ; per = C.per }
    where
    module C = Clipped (clip-step Q q (nrm a b) (lvl a b) (z₀ , W z₀∈ , orient→ge {a} {b} {z₀} (s z₀∈)))
