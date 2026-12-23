{-# OPTIONS --safe --without-K #-}
-- Polygonization of the clipped walk.
--
-- Theorem `polygonize`. Let u be a direction with ⟨u,u⟩ > 0, D′ a falling and
-- U′ a rising list of edges, and ch an edge along the cut line with
-- ⟨v,ch⟩ ≥ 0 for v = (u₂,−u₁). Suppose D′ and U′ are pairwise `Sorted`, D′ is
-- `DOrd` and U′ is `UOrd` (Arithmetic.ClipZeroOrder), D′ precedes ch and ch
-- precedes U′ in the sorted order, and D′ ++ ch ∷ U′ is closed. Then, after
-- removing zero edges, D′ ++ ch ∷ U′ is a rotation of the edge list of a polygon:
--
--     edges Q ≡ c ++ d   and   dropZero (D′ ++ ch ∷ U′) ≡ d ++ c.
--
-- Proof. Zero edges are removed first (`dropZero` is a sublist, so all
-- hypotheses survive). The remaining edges are upper or lower, and
-- Arithmetic.ClipArcs splits the window into cyclic arcs and builds Q.
module Arithmetic.ClipPolygonize where

open import Arithmetic.ClipArcs
open import Arithmetic.ClipArcsArith using (PA; chord-not-upper)
open import Arithmetic.ClipChordPosition using (along)
open import Arithmetic.ClipZeroOrder using (vd; Lower; UOrd; DOrd)
open import Arithmetic.PolygonBody using (classify)
open import Arithmetic.PolygonNormalize using (isZero; dropZero; dropZero-sumV)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; dot; cross; neg; Polygon; edges)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (yes; no)

------------------------------------------------------------------------
-- Removing zero edges

private
  Zero : Vec → Set
  Zero e = e ≡ (0ℚ , 0ℚ)

  dz-all : ∀ {P : Vec → Set} E → All P E → All P (dropZero E)
  dz-all [] [] = []
  dz-all (e ∷ E) (p ∷ ps) with isZero e
  ... | yes _ = dz-all E ps
  ... | no _ = p ∷ dz-all E ps

  dz-ap : ∀ {R : Vec → Vec → Set} E → AllPairs R E → AllPairs R (dropZero E)
  dz-ap [] [] = []
  dz-ap (e ∷ E) (h ∷ hs) with isZero e
  ... | yes _ = dz-ap E hs
  ... | no _ = dz-all E h ∷ dz-ap E hs

  dz-nz : ∀ E → All (λ e → Zero e → ⊥) (dropZero E)
  dz-nz [] = []
  dz-nz (e ∷ E) with isZero e
  ... | yes _ = dz-nz E
  ... | no nz = nz ∷ dz-nz E

  dz-++ : ∀ xs ys → dropZero (xs ++ ys) ≡ dropZero xs ++ dropZero ys
  dz-++ [] ys = refl
  dz-++ (x ∷ xs) ys with isZero x
  ... | yes _ = dz-++ xs ys
  ... | no _ = cong (x ∷_) (dz-++ xs ys)

  dz-cons : ∀ ch U → (Zero ch × dropZero (ch ∷ U) ≡ dropZero U) ⊎ ((Zero ch → ⊥) × dropZero (ch ∷ U) ≡ ch ∷ dropZero U)
  dz-cons ch U with isZero ch
  ... | yes z = inj₁ (z , refl)
  ... | no nz = inj₂ (nz , refl)

  kind : ∀ {e} → (Zero e → ⊥) → Upper e ⊎ Lower e
  kind {e} nz with classify e
  ... | inj₁ ue = inj₁ ue
  ... | inj₂ (inj₁ le) = inj₂ le
  ... | inj₂ (inj₂ z) = ⊥-elim (nz z)

private
  along≡vd : ∀ u x → along u x ≡ vd u x
  along≡vd (u₁ , u₂) (x₁ , x₂) = refl

-- Theorem. The clipped window is a rotation of a polygon.
polygonize : ∀ u D′ U′ ch → 0ℚ < dot u u →
  All (λ x → dot u x ≤ 0ℚ) D′ → All (λ x → 0ℚ ≤ dot u x) U′ → dot u ch ≡ 0ℚ → 0ℚ ≤ along u ch →
  AllPairs Sorted D′ → AllPairs (DOrd u) D′ → AllPairs Sorted U′ → AllPairs (UOrd u) U′ →
  All (λ x → Sorted x ch) D′ → All (Sorted ch) U′ → sumV (D′ ++ ch ∷ U′) ≡ (0ℚ , 0ℚ) →
  ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × dropZero (D′ ++ ch ∷ U′) ≡ d ++ c
polygonize u D′ U′ ch 0<n fD rU dch hch sD oD sU oU dC Cu cl = go (dz-cons ch U′)
  where
  D″ U″ : List Vec
  D″ = dropZero D′
  U″ = dropZero U′

  fD″ : All (λ x → dot u x ≤ 0ℚ) D″
  fD″ = dz-all D′ fD
  rU″ : All (λ x → 0ℚ ≤ dot u x) U″
  rU″ = dz-all U′ rU
  cD : All (λ e → Upper e ⊎ Lower e) D″
  cD = All.map kind (dz-nz D′)
  cU : All (λ e → Upper e ⊎ Lower e) U″
  cU = All.map kind (dz-nz U′)
  sD″ : AllPairs Sorted D″
  sD″ = dz-ap D′ sD
  oD″ : AllPairs (DOrd u) D″
  oD″ = dz-ap D′ oD
  sU″ : AllPairs Sorted U″
  sU″ = dz-ap U′ sU
  oU″ : AllPairs (UOrd u) U″
  oU″ = dz-ap U′ oU
  cl″ : sumV (dropZero (D′ ++ ch ∷ U′)) ≡ (0ℚ , 0ℚ)
  cl″ = trans (dropZero-sumV (D′ ++ ch ∷ U′)) cl

  Result : Set
  Result = ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × dropZero (D′ ++ ch ∷ U′) ≡ d ++ c

  finish : ∀ M → dropZero (D′ ++ ch ∷ U′) ≡ D″ ++ M ++ U″ → (PA u → All Lower M) → (PB u → All Upper M) →
    AllPairs Sorted M → All (λ x → All (Sorted x) M) D″ → All (λ m → All (Sorted m) U″) M → Result
  finish M eq lA uB sM dM mU = pick (pa-or-pb u 0<n)
    where
    pick : PA u ⊎ PB u → Result
    pick (inj₁ pa) = polygon-U (subst WrapU (sym eq)
      (arcs-A pa 0<n fD″ rU″ cD cU sD″ oD″ sU″ oU″ (lA pa) sM dM mU)) cl″
    pick (inj₂ pb) = polygon-L (subst WrapL (sym eq)
      (arcs-B pb 0<n fD″ rU″ cD cU sD″ oD″ sU″ oU″ (uB pb) sM dM mU)) cl″

  go : (Zero ch × dropZero (ch ∷ U′) ≡ dropZero U′) ⊎ ((Zero ch → ⊥) × dropZero (ch ∷ U′) ≡ ch ∷ dropZero U′) → Result
  go (inj₁ (_ , e0)) = finish [] (trans (dz-++ D′ (ch ∷ U′)) (cong (D″ ++_) e0)) (λ _ → []) (λ _ → [])
    [] (All.universal (λ _ → []) D″) []
  go (inj₂ (nz , e1)) = finish (ch ∷ []) (trans (dz-++ D′ (ch ∷ U′)) (cong (D″ ++_) e1))
    (λ pa → chord-lower pa 0<n (kind nz) dch hch′ ∷ []) (λ pb → chord-upper pb 0<n (kind nz) dch hch′ ∷ [])
    ([] ∷ []) (All.map (λ s → s ∷ []) (dz-all D′ dC)) (dz-all U′ Cu ∷ [])
    where
    hch′ : 0ℚ ≤ vd u ch
    hch′ = subst (0ℚ ≤_) (along≡vd u ch) hch
