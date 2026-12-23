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
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; dot; cross; neg; Polygon; edges)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injectiveˡ; ∷-injectiveʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _-_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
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

------------------------------------------------------------------------
-- Windows without a chord

private
  zero-dot : ∀ u → dot u (0ℚ , 0ℚ) ≡ 0ℚ
  zero-dot (u₁ , u₂) = trans (cong₂ _+_ (Q.*-zeroʳ u₁) (Q.*-zeroʳ u₂)) refl

  zero-vd : ∀ u → vd u (0ℚ , 0ℚ) ≡ 0ℚ
  zero-vd (u₁ , u₂) = trans (cong₂ _-_ (Q.*-zeroʳ u₂) (Q.*-zeroʳ u₁)) refl

  zero-cross-r : ∀ x → cross x (0ℚ , 0ℚ) ≡ 0ℚ
  zero-cross-r (x₁ , x₂) = trans (cong₂ _-_ (Q.*-zeroʳ x₁) (Q.*-zeroʳ x₂)) refl

  zero-cross-l : ∀ y → cross (0ℚ , 0ℚ) y ≡ 0ℚ
  zero-cross-l (y₁ , y₂) = trans (cong₂ _-_ (Q.*-zeroˡ y₂) (Q.*-zeroˡ y₁)) refl

  add-zero : ∀ v → add (0ℚ , 0ℚ) v ≡ v
  add-zero (a , b) = cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b)

  dz-zero : ∀ xs ys → dropZero (xs ++ (0ℚ , 0ℚ) ∷ ys) ≡ dropZero (xs ++ ys)
  dz-zero xs ys = trans (dz-++ xs ((0ℚ , 0ℚ) ∷ ys)) (trans (cong (dropZero xs ++_) e) (sym (dz-++ xs ys)))
    where
    e : dropZero ((0ℚ , 0ℚ) ∷ ys) ≡ dropZero ys
    e with dz-cons (0ℚ , 0ℚ) ys
    ... | inj₁ (_ , eq) = eq
    ... | inj₂ (nz , _) = ⊥-elim (nz refl)

  sum-zero : ∀ xs ys → sumV (xs ++ (0ℚ , 0ℚ) ∷ ys) ≡ sumV (xs ++ ys)
  sum-zero xs ys = trans (sumV-++ xs ((0ℚ , 0ℚ) ∷ ys))
    (trans (cong (add (sumV xs)) (add-zero (sumV ys))) (sym (sumV-++ xs ys)))

-- Theorem. As `polygonize`, for a closed window D′ ++ U′ without chord.
polygonize₀ : ∀ u D′ U′ → 0ℚ < dot u u →
  All (λ x → dot u x ≤ 0ℚ) D′ → All (λ x → 0ℚ ≤ dot u x) U′ →
  AllPairs Sorted D′ → AllPairs (DOrd u) D′ → AllPairs Sorted U′ → AllPairs (UOrd u) U′ →
  sumV (D′ ++ U′) ≡ (0ℚ , 0ℚ) →
  ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × dropZero (D′ ++ U′) ≡ d ++ c
polygonize₀ u D′ U′ 0<n fD rU sD oD sU oU cl with
  polygonize u D′ U′ (0ℚ , 0ℚ) 0<n fD rU (zero-dot u) (subst (0ℚ ≤_) (sym (trans (along≡vd u (0ℚ , 0ℚ)) (zero-vd u))) Q.≤-refl)
    sD oD sU oU (All.universal (λ x → subst (0ℚ ≤_) (sym (zero-cross-r x)) Q.≤-refl) D′)
    (All.universal (λ y → subst (0ℚ ≤_) (sym (zero-cross-l y)) Q.≤-refl) U′) (trans (sum-zero D′ U′) cl)
... | Q , c , d , e₁ , e₂ = Q , c , d , e₁ , trans (sym (dz-zero D′ U′)) e₂

------------------------------------------------------------------------
-- Moving the first edge to the end of a rotation

private
  rot-cons : ∀ x R c d → x ∷ dropZero R ≡ d ++ c →
    ∃ λ c′ → ∃ λ d′ → c ++ d ≡ c′ ++ d′ × dropZero R ++ x ∷ [] ≡ d′ ++ c′
  rot-cons x R c [] e = x ∷ [] , dropZero R , trans (++-identityʳ c) (sym e) , refl
  rot-cons x R c (y ∷ d) e = c ++ x ∷ [] , d ,
    trans (cong (λ z → c ++ z ∷ d) (sym (∷-injectiveˡ e))) (sym (++-assoc c (x ∷ []) d)) ,
    trans (cong (_++ x ∷ []) (∷-injectiveʳ e)) (++-assoc d c (x ∷ []))

  rot-go : ∀ x R c d → dropZero (x ∷ R) ≡ d ++ c →
    (Zero x × dropZero (x ∷ R) ≡ dropZero R) ⊎ ((Zero x → ⊥) × dropZero (x ∷ R) ≡ x ∷ dropZero R) →
    (Zero x × dropZero (x ∷ []) ≡ []) ⊎ ((Zero x → ⊥) × dropZero (x ∷ []) ≡ x ∷ []) →
    ∃ λ c′ → ∃ λ d′ → c ++ d ≡ c′ ++ d′ × dropZero (R ++ x ∷ []) ≡ d′ ++ c′
  rot-go x R c d e (inj₁ (_ , e0)) (inj₁ (_ , z)) = c , d , refl ,
    trans (dz-++ R (x ∷ [])) (trans (cong (dropZero R ++_) z) (trans (++-identityʳ _) (trans (sym e0) e)))
  rot-go x R c d e (inj₁ (z , _)) (inj₂ (nz , _)) = ⊥-elim (nz z)
  rot-go x R c d e (inj₂ (nz , _)) (inj₁ (z , _)) = ⊥-elim (nz z)
  rot-go x R c d e (inj₂ (_ , e1)) (inj₂ (_ , o)) with rot-cons x R c d (trans (sym e1) e)
  ... | c′ , d′ , e₁ , e₂ = c′ , d′ , e₁ , trans (dz-++ R (x ∷ [])) (trans (cong (dropZero R ++_) o) e₂)

-- Theorem. If x ∷ R is a rotation of Q (up to zero edges), so is R ++ x ∷ [].
rotate-front : ∀ x R c d → dropZero (x ∷ R) ≡ d ++ c →
  ∃ λ c′ → ∃ λ d′ → c ++ d ≡ c′ ++ d′ × dropZero (R ++ x ∷ []) ≡ d′ ++ c′
rotate-front x R c d e = rot-go x R c d e (dz-cons x R) (dz-cons x [])
