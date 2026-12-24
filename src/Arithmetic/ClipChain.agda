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
open import Arithmetic.ClipStep using (Hull; Clipped; clip-step)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower)
open import Arithmetic.LenStr using (LenStr; euclid)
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
open import Data.Sum.Base using (inj₁; inj₂)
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

  -- Clipping by every edge of a list, in order.
  record Chain (Q : Polygon) (q : Vec) (ps : List (Point × Point)) : Set₁ where
    field
      Q′ : Polygon
      q′ : Vec
      ⊆ : ∀ {x} → Hull Q′ q′ x → Hull Q q x × Keeps ps x
      ⊇ : ∀ {x} → Hull Q q x → Keeps ps x → Hull Q′ q′ x
      N : List Point
      per : PerStep Q′ Q N

  chain : ∀ {z₀} → z₀ ∈ Z → ∀ ps Q q → (∀ {z} → z ∈ Z → Hull Q q z) → Chain Q q ps
  chain z₀∈ [] Q q W = record
    { Q′ = Q ; q′ = q ; ⊆ = λ h → h , tt ; ⊇ = λ h _ → h ; N = edges Q ; per = per-step-refl Q }
  chain z₀∈ ((a , b) ∷ ps) Q q W = go (one z₀∈ Q q a b W (supports? a b))
    where
    go : One Q q a b → Chain Q q ((a , b) ∷ ps)
    go O = record
      { Q′ = R.Q′ ; q′ = R.q′
      ; ⊆ = λ h → let r = R.⊆ h ; o = O.⊆ (proj₁ r) in proj₁ o , (proj₂ o , proj₂ r)
      ; ⊇ = λ h (k , ks) → R.⊇ (O.⊇ h k) ks
      ; N = R.N ++ O.N ; per = per-step-trans {R.Q′} {O.Q₁} {Q} {R.N} {O.N} R.per O.per }
      where
      module O = One O
      module R = Chain (chain z₀∈ ps O.Q₁ O.q₁ (λ {z} m → O.⊇ (W m) (λ s → s m)))

pairs : List Point → List Point → List (Point × Point)
pairs [] ys = []
pairs (a ∷ as) ys = map (a ,_) ys ++ pairs as ys

pairs⁺ : ∀ {as ys a b} → a ∈ as → b ∈ ys → (a , b) ∈ pairs as ys
pairs⁺ {a ∷ as} {ys} (here refl) m = Mem.∈-++⁺ˡ (Mem.∈-map⁺ (a ,_) m)
pairs⁺ {a ∷ as} {ys} (there m₁) m₂ = Mem.∈-++⁺ʳ (map (a ,_) ys) (pairs⁺ m₁ m₂)

pairs⁻ : ∀ {as ys a b} → (a , b) ∈ pairs as ys → a ∈ as × b ∈ ys
pairs⁻ {a₀ ∷ as} {ys} m with Mem.∈-++⁻ (map (a₀ ,_) ys) m
... | inj₁ m₁ = split (Mem.∈-map⁻ (a₀ ,_) m₁)
  where
  split : ∃ (λ y → y ∈ ys × _ ≡ (a₀ , y)) → _
  split (y , my , refl) = here refl , my
... | inj₂ m₂ = let r = pairs⁻ {as} m₂ in there (proj₁ r) , proj₂ r

------------------------------------------------------------------------
-- Perimeter monotonicity

module _ (P : Polygon) (p : Vec) (Q : Polygon) (q : Vec) where
  private
    Z = vertices p (edges P)
    ps = pairs Z Z

  module _ (nc : NonCollinear Z) (incl : ∀ {z} → z ∈ Z → Hull Q q z) where
    private
      z₀∈ : proj₁ nc ∈ Z
      z₀∈ = proj₁ (proj₂ (proj₂ (proj₂ nc)))

      CH : Chain Z Q q ps
      CH = chain Z z₀∈ ps Q q incl
      module CH = Chain CH

      -- the half-planes of all supporting edges hold exactly on Hull P
      keeps→edges : ∀ {x} → Keeps Z ps x → InEdgeHalfPlanes Z x
      keeps→edges ks {a} {b} ma mb s = keeps-lookup Z (pairs⁺ ma mb) ks s

      edges→keeps : ∀ {x} → InEdgeHalfPlanes Z x → Keeps Z ps x
      edges→keeps h = keeps-intro Z ps (λ {a} {b} m s → let r = pairs⁻ m in h (proj₁ r) (proj₂ r) s)

      hullP⊆ : ∀ {x} → Hull P p x → Hull Q q x
      hullP⊆ h = conv-idem (conv-mono incl h)

    -- Hull Q′ = Hull P.
    chain-⊆ : ∀ {x} → Hull CH.Q′ CH.q′ x → Hull P p x
    chain-⊆ h = let r = CH.⊆ h in hull→conv (proj₂ (hull⇔edges nc) (keeps→edges (proj₂ r)))

    chain-⊇ : ∀ {x} → Hull P p x → Hull CH.Q′ CH.q′ x
    chain-⊇ h = CH.⊇ (hullP⊆ h) (edges→keeps (proj₁ (hull⇔edges nc) (conv→hull h)))

    -- Theorem. Per P ≤ Per Q in every length structure with lengths of N.
    per-monoΛ : ∃ λ N → ∀ (Λ : LenStr) →
      All (Has (LenStr.G Λ) (LenStr.L Λ)) N →
      ∃ λ pP → ∃ λ pQ → Per (LenStr.G Λ) (LenStr.L Λ) (edges P) pP ×
        Per (LenStr.G Λ) (LenStr.L Λ) (edges Q) pQ ×
        OrderedAbelianGroup._≤_ (LenStr.G Λ) pP pQ
    per-monoΛ = (CH.N ++ edges P) , λ Λ hs → finish Λ (AllP.++⁻ CH.N hs)
      where
      finish : ∀ Λ → All (Has (LenStr.G Λ) (LenStr.L Λ)) CH.N ×
        All (Has (LenStr.G Λ) (LenStr.L Λ)) (edges P) →
        ∃ λ pP → ∃ λ pQ → Per (LenStr.G Λ) (LenStr.L Λ) (edges P) pP ×
          Per (LenStr.G Λ) (LenStr.L Λ) (edges Q) pQ ×
          OrderedAbelianGroup._≤_ (LenStr.G Λ) pP pQ
      finish Λ (h₁ , h₂) =
        let pq′ , pQ , Pq′ , PQ , le = CH.per Λ h₁
            pP , PP = per-total-rel (LenStr.G Λ) (LenStr.L Λ) h₂
        in pP , pQ , PP , PQ ,
           subst (λ z → OrderedAbelianGroup._≤_ (LenStr.G Λ) z pQ) (sym (same Λ PP Pq′)) le
        where
        -- P and Q′ have the same hull, hence the same perimeter.
        same : ∀ Λ {pP pq′} → Per (LenStr.G Λ) (LenStr.L Λ) (edges P) pP →
          Per (LenStr.G Λ) (LenStr.L Λ) (edges CH.Q′) pq′ → pP ≡ pq′
        same Λ PP Pq′ = per-hull {P} {p} {CH.Q′} {CH.q′} chain-⊆⁻ chain-⊇⁻ (LenStr.G Λ) (LenStr.L Λ)
               (LenStr.S Λ) (LenStr.H Λ) PP Pq′
          where
          chain-⊆⁻ : ∀ {x} → Hull P p x → Hull CH.Q′ CH.q′ x
          chain-⊆⁻ = chain-⊇
          chain-⊇⁻ : ∀ {x} → Hull CH.Q′ CH.q′ x → Hull P p x
          chain-⊇⁻ = chain-⊆

    -- The Euclidean case.
    per-mono : ∃ λ N → ∀ (K : OrderedDomain) (E : Embedding K) →
      All (Has (Lengths.group K E) (Lengths.lengths K E)) N →
      ∃ λ pP → ∃ λ pQ → Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pP ×
        Per (Lengths.group K E) (Lengths.lengths K E) (edges Q) pQ ×
        OrderedAbelianGroup._≤_ (Lengths.group K E) pP pQ
    per-mono = proj₁ per-monoΛ , λ K E → proj₂ per-monoΛ (euclid K E)

    -- Theorem. In one radical tower.
    per-mono-finite : Σ (FiniteTower (proj₁ per-mono)) λ T →
      ∃ λ pP → ∃ λ pQ →
        Per (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)))
            (Lengths.lengths (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) (edges P) pP ×
        Per (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)))
            (Lengths.lengths (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) (edges Q) pQ ×
        OrderedAbelianGroup._≤_ (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) pP pQ
    per-mono-finite = finite-tower (proj₁ per-mono) , in-tower (finite-tower (proj₁ per-mono))
      where
      -- Stated for any tower T, so that the constructed one is not evaluated.
      in-tower : (T : FiniteTower (proj₁ per-mono)) →
        ∃ λ pP → ∃ λ pQ →
          Per (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)))
              (Lengths.lengths (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) (edges P) pP ×
          Per (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)))
              (Lengths.lengths (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) (edges Q) pQ ×
          OrderedAbelianGroup._≤_ (Lengths.group (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T))) pP pQ
      in-tower T = proj₂ per-mono (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) (FiniteTower.lengths T)
