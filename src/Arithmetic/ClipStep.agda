{-# OPTIONS --safe --without-K #-}
-- Clipping a polygon by a half-plane: the polygon-level step.
--
-- Let P be a polygon with base point p, u a direction and c a level, and
-- suppose some point of the hull of the vertices of P satisfies c ≤ ⟨u,·⟩.
--
-- Theorem `clip-step`. There are a polygon Q with base point q and a list N
-- of vectors such that
--
--   ⊆   Hull Q q ⊆ Hull P p ∩ {c ≤ ⟨u,·⟩},
--   ⊇   Hull P p ∩ {c ≤ ⟨u,·⟩} ⊆ Hull Q q,
--   per PerStep Q P N: Per Q ≤ Per P in any tower with lengths of N.
--
-- Hull P p is the convex hull of vertices p (edges P).
--
-- Proof. Rotate the edges of P to a falling block D and a rising block U
-- (Arithmetic.ClipRotateSorted). Arithmetic.ClipDecomp.clip-cases gives three
-- cases. If all vertices satisfy c ≤ ⟨u,·⟩, Q = P. If all vertices satisfy
-- ⟨u,·⟩ < c, the maximum of ⟨u,·⟩ over the hull is below c, contradicting the
-- witness. In the cut case, Arithmetic.ClipPolygonClipped gives Q with the hull
-- of the clipped walk, Arithmetic.ClipHull describes its vertices
-- (`Gen X`), Arithmetic.ClipConvGen.clip-gen and Arithmetic.ClipSegmentIn
-- give (⊇), and the crossing points lie on edges of P (⊆). The perimeter
-- comparison is Arithmetic.ClipPerimeterFinite.clips-from, transported along
-- the rotations.
module Arithmetic.ClipStep where

open import Arithmetic.ClipConvGen using (clip-gen; conv-ge₁)
open import Arithmetic.ClipDecomp
open import Arithmetic.ClipHull using (Gen; x₁; x₂; clipped-hull)
open import Arithmetic.ClipPerimeter using (clipped; Has)
open import Arithmetic.ClipPerimeterFinite using (needed; clips-from)
open import Arithmetic.ClipPolygonClipped using (clipped-polygon; clipped-polygon-hull)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation; t-ordered-rotation)
open import Arithmetic.ClipRotationWalk
open import Arithmetic.ClipSegmentIn using (chord-in-gen)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipWalk using (start∈; walk-end∈)
open import Arithmetic.PolygonRotate using (vertices-join₁)
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PerStep
open import Arithmetic.PolygonNormalize using (dropZero; dropZero-Per)
open import Arithmetic.PolygonPerimeter using (Per; sumV)
open import Arithmetic.PolygonSum using (per-perm)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; vertices; maxProj; maxProj-bound; maxProj-attained)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L; conv-bound)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.ClipPerimeterFinite using (Clips)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.List.Relation.Unary.Any using (there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem; conv-mix)

-- The hull of the vertices of P walked from p.
Hull : Polygon → Vec → Point → Set
Hull P p = Conv (∈L (vertices p (edges P)))

record Clipped (P : Polygon) (p : Vec) (u : Vec) (c : ℚ) : Set₁ where
  field
    Q : Polygon
    q : Vec
    ⊆ : ∀ {x} → Hull Q q x → Hull P p x × c ≤ dot u x
    ⊇ : ∀ {x} → Hull P p x → c ≤ dot u x → Hull Q q x
    N : List Point
    per : PerStep Q P N

private
  -- (1−λ) a + λ b for a point a and a displacement e: a + λ e.
  mix-pt : ∀ a e l → add (scale (1ℚ - l) a) (scale l (add a e)) ≡ add a (scale l e)
  mix-pt (a₁ , a₂) (e₁ , e₂) l = cong₂ _,_ (lem a₁ e₁ l) (lem a₂ e₂ l)
    where
    lem : ∀ a e l → (1ℚ - l) * a + l * (a + e) ≡ a + l * e
    lem = solve-∀

  1-l+l : ∀ l → (1ℚ - l) + l ≡ 1ℚ
  1-l+l = solve-∀

  0≤1-l : ∀ {l} → l ≤ 1ℚ → 0ℚ ≤ 1ℚ - l
  0≤1-l {l} h = subst (_≤ 1ℚ - l) (Q.+-inverseʳ l) (Q.+-monoˡ-≤ (- l) h)

module _ (P : Polygon) (p : Vec) (u : Vec) (c : ℚ) where
  private
    T = t-ordered-rotation P u
    S = TOrderedRotation.sorted T
    R = SortedRotation.base S
    Zo = TOrderedRotation.zeros T
    D U : List Vec
    D = Rotation.D R
    U = Rotation.U R
    p₀ : Point
    p₀ = start R p

    -- vertices of P and of the rotated walk
    V⁺ : ∀ {x} → x ∈ vertices p (edges P) → x ∈ vertices p₀ (D ++ U)
    V⁺ = vertices-rotated R p
    V⁻ : ∀ {x} → x ∈ vertices p₀ (D ++ U) → x ∈ vertices p (edges P)
    V⁻ = vertices-rotated⁻ R p

    hull⁺ : ∀ {x} → Hull P p x → Conv (∈L (vertices p₀ (D ++ U))) x
    hull⁺ = conv-mono V⁺

    hull⁻ : ∀ {x} → Conv (∈L (vertices p₀ (D ++ U))) x → Hull P p x
    hull⁻ = conv-mono V⁻

  private
    G : (K : OrderedDomain) (E : Embedding K) → OrderedAbelianGroup _ _
    G K E = Lengths.group K E

  -- The cut case.
  module CutCase (X : Cut u c p₀ D U) where
    open Cut X

    join : ∀ {p′ A q′ B x} → Walk p′ A q′ → x ∈ vertices q′ B → x ∈ vertices p′ (A ++ B)
    join nil m = m
    join (cons w) m = there (join w m)

    whole : ∀ {x} → x ∈ vertices p₀ (D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃) → x ∈ vertices p₀ (D ++ U)
    whole = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq)

    q∈ : q ∈ vertices p₀ (D ++ U)
    q∈ = whole (join walk-pre (start∈ q (ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃)))

    qed∈ : add q ed ∈ vertices p₀ (D ++ U)
    qed∈ = whole (join walk-pre (there (start∈ (add q ed) _)))

    r∈ : r ∈ vertices p₀ (D ++ U)
    r∈ = whole (join walk-pre (there (vertices-join₁ (add q ed) (D₃ ++ U₁) (ed′ ∷ U₃) (walk-end∈ walk-mid))))

    red′∈ : add r ed′ ∈ vertices p₀ (D ++ U)
    red′∈ = whole (join walk-pre (there (join walk-mid (there (start∈ (add r ed′) U₃)))))

    -- a point a + l e of a segment between vertices a and a + e
    seg : ∀ {a e l} → 0ℚ ≤ l → l ≤ 1ℚ → a ∈ vertices p₀ (D ++ U) → add a e ∈ vertices p₀ (D ++ U) →
      Hull P p (add a (scale l e))
    seg {a} {e} {l} 0≤l l≤1 ma mae = subst (Hull P p) (mix-pt a e l)
      (hull⁻ (conv-mix (1ℚ - l) l (0≤1-l l≤1) 0≤l (1-l+l l) (gen ma) (gen mae)))

    x₁-in : Hull P p (x₁ X)
    x₁-in = seg t≥0 t≤1 q∈ qed∈

    x₂-in : Hull P p (x₂ X)
    x₂-in = seg s≥0 s≤1 r∈ red′∈

    gen→hull : ∀ {y} → Gen X y → Hull P p y
    gen→hull (inj₁ (m , _)) = gen (V⁻ m)
    gen→hull (inj₂ (inj₁ refl)) = x₁-in
    gen→hull (inj₂ (inj₂ refl)) = x₂-in

    gen-ge : ∀ {y} → Gen X y → c ≤ dot u y
    gen-ge (inj₁ (_ , ge)) = ge
    gen-ge (inj₂ (inj₁ refl)) = Q.≤-reflexive (sym exit-line)
    gen-ge (inj₂ (inj₂ refl)) = Q.≤-reflexive (sym entry-line)

    gen-in : ∀ {y} → ∈L (vertices p₀ (D ++ U)) y → c ≤ dot u y → Conv (Gen X) y
    gen-in m ge = gen (inj₁ (m , ge))

    cross-in : ∀ {a b s t′} → ∈L (vertices p₀ (D ++ U)) a → ∈L (vertices p₀ (D ++ U)) b → c < dot u a → dot u b < c →
      0ℚ ≤ s → 0ℚ ≤ t′ → s + t′ ≡ 1ℚ → dot u (add (scale s a) (scale t′ b)) ≡ c →
      Conv (Gen X) (add (scale s a) (scale t′ b))
    cross-in ma mb _ _ ns nt sm line =
      chord-in-gen (Rotation.falling R) (Rotation.rising R) (SortedRotation.D-sorted S) (SortedRotation.U-sorted S)
        (ZeroOrder.U-zero Zo) (ZeroOrder.D-zero Zo) X (gen ma) (gen mb) ns nt sm line

    -- transport of the perimeter comparison along the zero-edge removal and rotations
    per-from : ∀ {Q : Polygon} → edges Q ↭ dropZero (clipped X) → ∀ K E → Clips K E X →
      ∃ λ pq → ∃ λ pp → Per (G K E) (Lengths.lengths K E) (edges Q) pq ×
        Per (G K E) (Lengths.lengths K E) (edges P) pp × OrderedAbelianGroup._≤_ (G K E) pq pp
    per-from perm K E (pc , po , Pc , Po , le) =
      pc , po , per-perm (G K E) (Lengths.lengths K E) (↭-sym perm) (dropZero-Per (G K E) (Lengths.lengths K E) Pc) ,
      per-rotated R (G K E) (Lengths.lengths K E) Po , le

    finish : (∃ λ (Q : Polygon) → ∃ λ (q′ : Vec) → edges Q ↭ dropZero (clipped X) ×
        (∀ {x} → Conv (∈L (vertices p₀ (clipped X))) x → Conv (∈L (vertices q′ (edges Q))) x) ×
        (∀ {x} → Conv (∈L (vertices q′ (edges Q))) x → Conv (∈L (vertices p₀ (clipped X))) x)) →
      Clipped P p u c
    finish (Q , q′ , perm , h⊆ , h⊇) = record
      { Q = Q ; q = q′
      ; ⊆ = λ h → let cg = proj₁ (clipped-hull X) (h⊇ h) in
          conv-idem (conv-mono gen→hull cg) , conv-ge₁ u c cg gen-ge
      ; ⊇ = λ hx ge → h⊆ (proj₂ (clipped-hull X) (clip-gen u c gen-in cross-in (hull⁺ hx) ge))
      ; N = needed X
      ; per = λ K E hs → per-from {Q} perm K E (clips-from K E X hs)
      }

  cut-case : Cut u c p₀ D U → Clipped P p u c
  cut-case X = CutCase.finish X (clipped-polygon-hull T X)

  -- Contradiction in the outside case.
  outside-case : (∀ {x} → x ∈ vertices p₀ (D ++ U) → dot u x < c) → (∃ λ x → Hull P p x × c ≤ dot u x) → Clipped P p u c
  outside-case all (x , hx , ge) = ⊥-elim (absurd (maxProj-attained P u p))
    where
    ub : dot u x ≤ maxProj P u p
    ub = conv-bound u (λ {w} m → All.lookup (maxProj-bound P u p) m) hx
    absurd : (∃ λ v → v ∈ vertices p (edges P) × dot u v ≡ maxProj P u p) → _
    absurd (v , m , eq) = Q.<-irrefl refl
      (Q.<-≤-trans (Q.≤-<-trans (subst (dot u x ≤_) (sym eq) ub) (all (V⁺ m))) ge)

  inside-case : (∀ {x} → x ∈ vertices p₀ (D ++ U) → c ≤ dot u x) → Clipped P p u c
  inside-case all = record
    { Q = P ; q = p
    ; ⊆ = λ h → h , conv-ge₁ u c h (λ m → all (V⁺ m))
    ; ⊇ = λ h _ → h
    ; N = edges P ; per = per-step-refl P }

  go : ClipCases u c p₀ D U → (∃ λ x → Hull P p x × c ≤ dot u x) → Clipped P p u c
  go (inside _ all) _ = inside-case all
  go (outside _ all) w = outside-case all w
  go (cut _ X) _ = cut-case X

  clip-step : (∃ λ x → Hull P p x × c ≤ dot u x) → Clipped P p u c
  clip-step = go (clip-cases u c p₀ D U (rotated-walk R p) (Rotation.falling R) (Rotation.rising R))
