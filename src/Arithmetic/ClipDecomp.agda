{-# OPTIONS --safe --without-K #-}
-- Decomposition of a falling-then-rising closed walk cut by a half-plane.
--
-- Let the closed walk from p₀ have edges D ++ U, with ⟨u,e⟩ ≤ 0 on D and
-- ⟨u,e⟩ ≥ 0 on U (Arithmetic.ClipRotate). Let c be a level. Exactly one
-- of the following holds (`clip-cases`).
--
--   `inside`   ⟨u,p₀⟩ ≥ c and every vertex has ⟨u,·⟩ ≥ c;
--   `outside`  ⟨u,p₀⟩ < c and every vertex has ⟨u,·⟩ < c;
--   `cut`      ⟨u,p₀⟩ ≥ c and D ++ U = D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃ where
--               * the vertices on D₁ (including q) have ⟨u,·⟩ ≥ c,
--               * the edge ed leaves the half-plane: ed = t·ed + (1−t)·ed
--                 with ⟨u, q + t·ed⟩ = c,
--               * all vertices on D₃ ++ U₁, from q + ed to r, have ⟨u,·⟩ < c,
--               * the edge ed′ re-enters: ed′ = s·ed′ + (1−s)·ed′ with
--                 ⟨u, r + s·ed′⟩ = c,
--               * the vertices on U₃ have ⟨u,·⟩ ≥ c.
--
-- Proof. The first exit of the walk D from ⟨u,·⟩ ≥ c (Arithmetic.ClipExit)
-- cuts D = D₁ ++ ed ∷ D₃. Projections do not rise along D₃, so they stay
-- below c, also at the endpoint of D. From there the first entry of U
-- (Arithmetic.ClipEntry) exists, because U ends at p₀ with ⟨u,p₀⟩ ≥ c. It cuts
-- U = U₁ ++ ed′ ∷ U₃, and projections do not fall along U₃.
module Arithmetic.ClipDecomp where

open import Arithmetic.ClipEntry
open import Arithmetic.ClipExit
open import Arithmetic.ClipWalk
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Mem
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _-_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

record Cut (u : Vec) (c : ℚ) (p₀ : Point) (D U : List Vec) : Set where
  field
    D₁ D₃ U₁ U₃ : List Vec
    ed ed′ : Vec
    q r : Point
    t s : ℚ
    edges-eq  : D ++ U ≡ D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃
    -- the part kept before the cut
    walk-pre  : Walk p₀ D₁ q
    pre-in    : All (c ≤_) (map (dot u) (vertices p₀ D₁))
    q-in      : c ≤ dot u q
    -- the exit edge
    t≥0       : 0ℚ ≤ t
    t≤1       : t ≤ 1ℚ
    exit-line : dot u (add q (scale t ed)) ≡ c
    exit-pieces : add (scale t ed) (scale (1ℚ - t) ed) ≡ ed
    -- the part cut off
    walk-mid  : Walk (add q ed) (D₃ ++ U₁) r
    mid-out   : ∀ {x} → x ∈ vertices (add q ed) (D₃ ++ U₁) → dot u x < c
    -- the entry edge
    r-out     : dot u r < c
    r-in      : c ≤ dot u (add r ed′)
    s≥0       : 0ℚ ≤ s
    s≤1       : s ≤ 1ℚ
    entry-line : dot u (add r (scale s ed′)) ≡ c
    entry-pieces : add (scale s ed′) (scale (1ℚ - s) ed′) ≡ ed′
    -- the part kept after the cut
    walk-post : Walk (add r ed′) U₃ p₀
    post-in   : ∀ {x} → x ∈ vertices (add r ed′) U₃ → c ≤ dot u x

data ClipCases (u : Vec) (c : ℚ) (p₀ : Point) (D U : List Vec) : Set where
  inside  : c ≤ dot u p₀ → (∀ {x} → x ∈ vertices p₀ (D ++ U) → c ≤ dot u x) → ClipCases u c p₀ D U
  outside : dot u p₀ < c → (∀ {x} → x ∈ vertices p₀ (D ++ U) → dot u x < c) → ClipCases u c p₀ D U
  cut     : c ≤ dot u p₀ → Cut u c p₀ D U → ClipCases u c p₀ D U

private
  -- A vertex list entry satisfies a predicate on the mapped list.
  lookup-map : ∀ {P : ℚ → Set} u {p E x} → All P (map (dot u) (vertices p E)) → x ∈ vertices p E → P (dot u x)
  lookup-map {P} u all m = All.lookup all (Mem.∈-map⁺ (dot u) m)

  edges-assoc : ∀ (D₁ D₃ U₁ U₃ : List Vec) ed ed′ →
    (D₁ ++ ed ∷ D₃) ++ (U₁ ++ ed′ ∷ U₃) ≡ D₁ ++ ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃
  edges-assoc [] D₃ U₁ U₃ ed ed′ = cong (ed ∷_) (sym (++-assoc D₃ U₁ (ed′ ∷ U₃)))
  edges-assoc (x ∷ D₁) D₃ U₁ U₃ ed ed′ = cong (x ∷_) (edges-assoc D₁ D₃ U₁ U₃ ed ed′)

  -- the second half, once the first exit of D is known
  finish : ∀ u c p₀ D U q₂ (X : Crossing u c p₀ D) →
    Walk q₂ U p₀ →
    All (λ e → 0ℚ ≤ dot u e) U → All (λ e → dot u e ≤ 0ℚ) D → c ≤ dot u p₀ →
    (∃ λ q′ → Walk p₀ (Crossing.E₁ X) q′ × Walk q′ (Crossing.ed X ∷ Crossing.E₃ X) q₂) →
    Cut u c p₀ D U
  finish u c p₀ D U q₂ X W₂ rise fall c≤p₀ (q′ , Wpre , cons {e = ed₀} W₃′) = go (first-entry u c q₂ U q₂<c)
    where
    open Crossing X using (E₁; E₃; ed; q) renaming (split to D-split; walk to Xwalk)
    q≡ : q ≡ q′
    q≡ = walk-unique Xwalk Wpre
    W₃ : Walk (add q ed) E₃ q₂
    W₃ = subst (λ z → Walk (add z ed) E₃ q₂) (sym q≡) W₃′
    fall₃ : All (λ e → dot u e ≤ 0ℚ) E₃
    fall₃ with All.++⁻ E₁ (subst (All (λ e → dot u e ≤ 0ℚ)) D-split fall)
    ... | _ , _ ∷ f = f
    below₃ : ∀ {x} → x ∈ vertices (add q ed) E₃ → dot u x < c
    below₃ = fall-below u c (add q ed) E₃ fall₃ (Crossing.outside X)
    q₂<c : dot u q₂ < c
    q₂<c = below₃ (walk-end∈ W₃)
    go : Entry u c q₂ U → Cut u c p₀ D U
    go (stays-below all) = contradiction (lookup-map u all (walk-end∈ W₂)) (Q.≤⇒≯ c≤p₀)
    go (enters Y) = record
      { D₁ = E₁ ; D₃ = E₃ ; U₁ = Y₁ ; U₃ = Y₃ ; ed = ed ; ed′ = ed′ ; q = q ; r = r
      ; t = Crossing.t X ; s = Entering.s Y
      ; edges-eq = trans (cong₂′ D-split (Entering.split Y)) (edges-assoc E₁ E₃ Y₁ Y₃ ed ed′)
      ; walk-pre = Xwalk ; pre-in = Crossing.before X ; q-in = Crossing.inside X
      ; t≥0 = Crossing.t≥0 X ; t≤1 = Crossing.t≤1 X
      ; exit-line = Crossing.on-line X ; exit-pieces = Crossing.pieces X
      ; walk-mid = walk-++ W₃ (Entering.walk Y)
      ; mid-out = mid
      ; r-out = Entering.outside Y ; r-in = Entering.inside Y
      ; s≥0 = Entering.s≥0 Y ; s≤1 = Entering.s≤1 Y
      ; entry-line = Entering.on-line Y ; entry-pieces = Entering.pieces Y
      ; walk-post = W₅
      ; post-in = rise-above u c (add r ed′) Y₃ rise₃ (Entering.inside Y)
      }
      where
      open Entering Y using () renaming (E₁ to Y₁; E₃ to Y₃; ed to ed′; q to r)
      cong₂′ : ∀ {a a′ b b′ : List Vec} → a ≡ a′ → b ≡ b′ → a ++ b ≡ a′ ++ b′
      cong₂′ refl refl = refl
      parts₂ : ∃ λ r′ → Walk q₂ Y₁ r′ × Walk r′ (ed′ ∷ Y₃) p₀
      parts₂ = walk-split Y₁ (subst (λ l → Walk q₂ l p₀) (Entering.split Y) W₂)
      W₅ : Walk (add r ed′) Y₃ p₀
      W₅ with parts₂
      ... | r′ , Wr , cons W₅′ = subst (λ z → Walk (add z ed′) Y₃ p₀) (sym (walk-unique (Entering.walk Y) Wr)) W₅′
      rise₃ : All (λ e → 0ℚ ≤ dot u e) Y₃
      rise₃ with All.++⁻ Y₁ (subst (All (λ e → 0ℚ ≤ dot u e)) (Entering.split Y) rise)
      ... | _ , _ ∷ f = f
      mid : ∀ {x} → x ∈ vertices (add q ed) (E₃ ++ Y₁) → dot u x < c
      mid m with vertices-++ W₃ m
      ... | inj₁ m′ = below₃ m′
      ... | inj₂ m′ = lookup-map u (Entering.before Y) m′

-- Theorem. A closed walk, falling then rising, is inside, outside or cut.
clip-cases : ∀ u c p₀ D U → Walk p₀ (D ++ U) p₀ →
  All (λ e → dot u e ≤ 0ℚ) D → All (λ e → 0ℚ ≤ dot u e) U → ClipCases u c p₀ D U
clip-cases u c p₀ D U W fall rise with walk-split D W
... | q₂ , W₁ , W₂ with c Q.≤? dot u p₀
...   | no ¬c≤ = outside (Q.≰⇒> ¬c≤) all-below
  where
  p₀<c = Q.≰⇒> ¬c≤
  q₂<c : dot u q₂ < c
  q₂<c = fall-below u c p₀ D fall p₀<c (walk-end∈ W₁)
  all-below : ∀ {x} → x ∈ vertices p₀ (D ++ U) → dot u x < c
  all-below m with vertices-++ W₁ m
  ... | inj₁ m′ = fall-below u c p₀ D fall p₀<c m′
  ... | inj₂ m′ = Q.≤-<-trans (rise-below u rise W₂ m′) p₀<c
...   | yes c≤p₀ with first-exit u c p₀ D c≤p₀
...     | exits X = cut c≤p₀ (finish u c p₀ D U q₂ X W₂ rise fall c≤p₀ (walk-split (Crossing.E₁ X)
            (subst (λ l → Walk p₀ l q₂) (Crossing.split X) W₁)))
...     | stays all = inside c≤p₀ all-above
  where
  q₂≥c : c ≤ dot u q₂
  q₂≥c = lookup-map u all (walk-end∈ W₁)
  all-above : ∀ {x} → x ∈ vertices p₀ (D ++ U) → c ≤ dot u x
  all-above m with vertices-++ W₁ m
  ... | inj₁ m′ = lookup-map u all m′
  ... | inj₂ m′ = rise-above u c q₂ U rise q₂≥c m′
