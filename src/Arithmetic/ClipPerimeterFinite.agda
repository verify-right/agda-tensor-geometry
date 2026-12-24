{-# OPTIONS --safe --without-K #-}
-- Clipping a polygon by finitely many half-planes in one radical tower.
--
-- For a cut X of the closed walk D ++ U (Arithmetic.ClipDecomp) the lengths
-- needed by Arithmetic.ClipPerimeter.clip-perimeter-rel are those of
--
--   * the edges of D₁, D₃ ++ U₁ and U₃, and the edges ed and ed′;
--   * the suffix sums of the cut-off run (the edge pieces
--     t·ed, (1−t)·ed, s·ed′, (1−s)·ed′ follow from homogeneity).
--
-- `needed X` lists these vectors. By Arithmetic.FiniteLengthTower there is a
-- radical tower K = ℚ[√p₁]…[√pₖ] with lengths of all of them, hence
-- `clip-perimeter-finite`: clipping by X does not increase the perimeter of
-- the polygon, with every length an element of K.
--
-- For a list of cuts of the same polygon, `clip-perimeters-finite` uses one
-- tower for all of them. The tower depends on the polygon and on the cuts. No
-- fixed tower serves every rational cut.
module Arithmetic.ClipPerimeterFinite where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.LenStr using (LenStr; euclid)
open import Arithmetic.FiniteLengthTower using (FiniteTower; HasLength; finite-tower)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Level; tower)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Rational.Base using (ℚ)

-- Suffix sums e + Σ es of a walk.
suffixes : List Point → List Point
suffixes [] = []
suffixes (e ∷ es) = add e (sumV es) ∷ suffixes es

-- The vectors whose lengths the cut X needs.
needed : ∀ {u c p₀ D U} → Cut u c p₀ D U → List Point
needed X = Cut.D₁ X ++ (Cut.D₃ X ++ Cut.U₁ X) ++ Cut.U₃ X ++ Cut.ed X ∷ Cut.ed′ X ∷ suffixes (run X)

-- The clipped perimeter is at most the original one in the length structure Λ.
ClipsΛ : ∀ (Λ : LenStr) {u c p₀ D U} → Cut u c p₀ D U → Set
ClipsΛ Λ {D = D} {U = U} X =
  ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (D ++ U) po × OrderedAbelianGroup._≤_ G pc po
  where open LenStr Λ using (G; L)

-- The same with the Euclidean lengths of Arithmetic.OrderedDomainLength.
Clips : ∀ (K : OrderedDomain) (E : Embedding K) {u c p₀ D U} → Cut u c p₀ D U → Set
Clips K E = ClipsΛ (euclid K E)

module _ (Λ : LenStr) where
  private
    open LenStr Λ
    Hs : Point → Set
    Hs = Has G L

  sufs-fromΛ : ∀ es → All Hs (suffixes es) → Sufs G L es
  sufs-fromΛ [] [] = tt
  sufs-fromΛ (e ∷ es) (h ∷ hs) = h , sufs-fromΛ es hs

  -- Lengths of the vectors in `needed X` give a clipping.
  clips-fromΛ : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → All Hs (needed X) → ClipsΛ Λ X
  clips-fromΛ X hs with AllP.++⁻ (Cut.D₁ X) hs
  ... | pre , hs₁ with AllP.++⁻ (Cut.D₃ X ++ Cut.U₁ X) hs₁
  ... | mid , hs₂ with AllP.++⁻ (Cut.U₃ X) hs₂
  ... | post , (ed-h ∷ ed′-h ∷ sf) =
    clip-perimeter-rel G L S H X
      (closed-from-edges G L S H X pre mid post ed-h ed′-h (sufs-fromΛ (run X) sf))

module _ (K : OrderedDomain) (E : Embedding K) where
  clips-from : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
    All (Has (Lengths.group K E) (Lengths.lengths K E)) (needed X) → Clips K E X
  clips-from = clips-fromΛ (euclid K E)

-- One tower for the cut X.
clip-perimeter-finite : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
  Σ (FiniteTower (needed X)) λ T →
    Clips (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) X
clip-perimeter-finite X = T , clips-from (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) X (FiniteTower.lengths T)
  where T = finite-tower (needed X)

-- Cuts of one polygon p₀, D ++ U by finitely many half-planes.
record AnyCut (p₀ : Point) (D U : List Vec) : Set where
  field
    u : Vec
    c : ℚ
    cut : Cut u c p₀ D U

neededAll : ∀ {p₀ D U} → List (AnyCut p₀ D U) → List Point
neededAll [] = []
neededAll (x ∷ xs) = needed (AnyCut.cut x) ++ neededAll xs

-- Every cut of the list clips within one tower.
All-Clips : ∀ (K : OrderedDomain) (E : Embedding K) {p₀ D U} → List (AnyCut p₀ D U) → Set
All-Clips K E xs = All (λ x → Clips K E (AnyCut.cut x)) xs

clips-all : ∀ (K : OrderedDomain) (E : Embedding K) {p₀ D U} (xs : List (AnyCut p₀ D U)) →
  All (Has (Lengths.group K E) (Lengths.lengths K E)) (neededAll xs) → All-Clips K E xs
clips-all K E [] [] = []
clips-all K E (x ∷ xs) hs with AllP.++⁻ (needed (AnyCut.cut x)) hs
... | h₁ , h₂ = clips-from K E (AnyCut.cut x) h₁ ∷ clips-all K E xs h₂

clip-perimeters-finite : ∀ {p₀ D U} (xs : List (AnyCut p₀ D U)) →
  Σ (FiniteTower (neededAll xs)) λ T →
    All-Clips (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) xs
clip-perimeters-finite xs = T , clips-all (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) xs (FiniteTower.lengths T)
  where T = finite-tower (neededAll xs)
