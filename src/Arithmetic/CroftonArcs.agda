{-# OPTIONS --safe --without-K #-}
-- The closed sector list as two arcs between the perpendiculars of a gap e.
--
-- Let e ≠ 0 be a pair difference of the sites and J the quarter turn. The
-- circle is the union of the arc from −J e to J e, where ⟨u,e⟩ ≥ 0, and the arc
-- from J e to −J e, where ⟨u,e⟩ ≤ 0.
--
-- `Arcs e ps` states this for a list ps of sectors: ps is a permutation of
-- adj (y ∷ P) ++ adj (x ∷ N), where x = c·J e and y = −x with c > 0, the
-- chain y ∷ P ends at x and has ⟨·,e⟩ ≥ 0, and the chain x ∷ N ends at y and has
-- ⟨·,e⟩ ≤ 0.
--
-- Theorem `sectors-arcs`. Arcs e (sectors sites) for every nonzero
-- e ∈ pairDiffs sites. The runs are those of Arithmetic.CroftonCircleList at the
-- merged ray m of ±J e; the permutation joins the last run to the first.
-- Theorem `sectors-strict`. Every sector (A , B) has 0 < cross A B.
module Arithmetic.CroftonArcs where

open import Arithmetic.ClipArcsArith using (dot-neg; neg-neg-v)
open import Arithmetic.ConvexSplit using (scale)
open import Arithmetic.CroftonCircleList
open import Arithmetic.CroftonComplete
  using (cross-J; le0⁻; ge0⁻; J-nz; cover-ray; toUpper-Upper; upRays-upper; upRays-sorted)
open import Arithmetic.CroftonSectors
  using (J; 0v; adj; cyc; isUpperᵇ; toUpper; pairDiffs; upRays; sectors)
open import Arithmetic.CroftonSorted using (SE)
open import Arithmetic.CroftonStrict
  using (SP; par-scale⁺; se-zero; upRays-strict; upRays-two; circle-strict; strict-head-last)
open import Arithmetic.ProjectionChain using (Vec; cross; dot; neg; Upper; Sorted)
open import Arithmetic.UpperGeometry using (Strict)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; ∃₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Every sector is strictly counterclockwise

sectors-strict : ∀ sites → All SP (sectors sites)
sectors-strict sites = go (upRays sites) (upRays-strict sites) (upRays-two sites)
  where
  go : ∀ U → AllPairs Strict U → (∃₂ λ x y → x ∈ U × y ∈ U × Strict x y) → All SP (cyc (U ++ map neg U))
  go []       _  (_ , _ , () , _)
  go (f ∷ us) ap (x , y , mx , my , s) = circle-strict f us ap (strict-head-last f us {x} {y} ap mx my s)

------------------------------------------------------------------------
-- Two arcs

record Arcs (e : Vec) (ps : List (Vec × Vec)) : Set where
  field
    c        : ℚ
    0<c      : 0ℚ < c
    x y      : Vec
    x-dir    : scale c (J e) ≡ x
    y-dir    : scale c (J (neg e)) ≡ y
    P N      : List Vec
    P-end    : lastV y P ≡ x
    N-end    : lastV x N ≡ y
    P-sign   : All (λ v → 0ℚ ≤ dot v e) (y ∷ P)
    N-sign   : All (λ v → dot v e ≤ 0ℚ) (x ∷ N)
    pairs    : ps ↭ adj (y ∷ P) ++ adj (x ∷ N)

-- The run from −m to m through the first ray, and the run from m to −m.
tailZX tailY : List Vec → Vec → List Vec → List Vec
tailZX U₁ m U₂ = map neg U₂ ++ runX U₁ m
tailY  U₁ m U₂ = (U₂ ++ map neg U₁) ++ neg m ∷ []

private
  headX : ∀ U₁ (m : Vec) → ∃₂ λ (f : Vec) (X′ : List Vec) → U₁ ++ m ∷ [] ≡ f ∷ X′
  headX []       m = m , [] , refl
  headX (a ∷ U₁) m = a , U₁ ++ m ∷ [] , refl

  -- X ++ (Y ++ Z) is a permutation of Y ++ (Z ++ X)
  rot : ∀ (X Y Z : List (Vec × Vec)) → X ++ (Y ++ Z) ↭ Y ++ (Z ++ X)
  rot X Y Z = ↭-trans (++-comm X (Y ++ Z)) (↭-reflexive (++-assoc Y Z X))

circle-rot : ∀ U₁ m U₂ → cyc ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂))
  ↭ adj (m ∷ tailY U₁ m U₂) ++ adj (neg m ∷ tailZX U₁ m U₂)
circle-rot U₁ m U₂ = go (headX U₁ m)
  where
  go : (∃₂ λ (f : Vec) (X′ : List Vec) → U₁ ++ m ∷ [] ≡ f ∷ X′) →
    cyc ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂)) ↭ adj (m ∷ tailY U₁ m U₂) ++ adj (neg m ∷ tailZX U₁ m U₂)
  go (f , X′ , eq) =
    ↭-trans (↭-reflexive (circle-pairs U₁ m U₂ f X′ eq))
      (↭-trans (rot (adj (runX U₁ m)) (adj (runY U₁ m U₂)) (adj (runZ f m U₂)))
        (↭-reflexive (cong (adj (runY U₁ m U₂) ++_) (glue U₁ m U₂ f X′ eq))))

lastY : ∀ U₁ m U₂ → lastV m (tailY U₁ m U₂) ≡ neg m
lastY U₁ m U₂ = lastV-snoc m (U₂ ++ map neg U₁) (neg m)

lastZX : ∀ U₁ m U₂ → lastV (neg m) (tailZX U₁ m U₂) ≡ m
lastZX U₁ m U₂ = trans (cong (lastV (neg m)) (sym (++-assoc (map neg U₂) U₁ (m ∷ []))))
  (lastV-snoc (neg m) (map neg U₂ ++ U₁) m)

signs-ZX : ∀ {U₁ m U₂} → AllPairs Sorted (U₁ ++ m ∷ U₂) → All (S⁻ m) (neg m ∷ tailZX U₁ m U₂)
signs-ZX {U₁} {m} {U₂} ap = Q.≤-reflexive (neg-m m) ∷
  ++⁺′ {S⁻ m} {map neg U₂} {runX U₁ m} (all-neg⁺ {m} {U₂} (proj₂ (split-sorted U₁ ap))) (signs-X {U₁} {m} {U₂} ap)

------------------------------------------------------------------------
-- Signs of ⟨·,g⟩ from the signs of cross m, for m covering J g

dot≥0 : ∀ {g m} → SE (J g) m → ∀ {v} → S⁻ m v → 0ℚ ≤ dot v g
dot≥0 {g} {m} se {v} h = ge0⁻ (subst (_≤ 0ℚ) (cross-J g v) (proj₂ (se v) h))

dot≤0 : ∀ {g m} → SE (J g) m → ∀ {v} → S⁺ m v → dot v g ≤ 0ℚ
dot≤0 {g} {m} se {v} h = le0⁻ (subst (0ℚ ≤_) (cross-J g v) (proj₁ (se v) h))

neg-scale : ∀ c v → scale c (neg v) ≡ neg (scale c v)
neg-scale c (v₁ , v₂) = cong₂ _,_ (go c v₁) (go c v₂)
  where go : ∀ c a → c * (- a) ≡ - (c * a)
        go = solve-∀

-- m is parallel to J e: the arc with ⟨·,e⟩ ≥ 0 runs from −m to m.
arcs⁺ : ∀ {e c} U₁ m U₂ → AllPairs Sorted (U₁ ++ m ∷ U₂) → SE (J e) m → 0ℚ < c → scale c (J e) ≡ m →
  Arcs e (cyc ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂)))
arcs⁺ {e} {c} U₁ m U₂ ap se 0<c eq = record
  { c = c ; 0<c = 0<c ; x = m ; y = neg m
  ; x-dir = eq
  ; y-dir = trans (neg-scale c (J e)) (cong neg eq)
  ; P = tailZX U₁ m U₂ ; N = tailY U₁ m U₂
  ; P-end = lastZX U₁ m U₂ ; N-end = lastY U₁ m U₂
  ; P-sign = All.map (λ {v} → dot≥0 {e} {m} se {v}) (signs-ZX {U₁} {m} {U₂} ap)
  ; N-sign = All.map (λ {v} → dot≤0 {e} {m} se {v}) (signs-Y {U₁} {m} {U₂} ap)
  ; pairs = ↭-trans (circle-rot U₁ m U₂) (++-comm (adj (m ∷ tailY U₁ m U₂)) (adj (neg m ∷ tailZX U₁ m U₂)))
  }

-- m is parallel to −J e: the arc with ⟨·,e⟩ ≥ 0 runs from m to −m.
arcs⁻ : ∀ {e c} U₁ m U₂ → AllPairs Sorted (U₁ ++ m ∷ U₂) → SE (J (neg e)) m → 0ℚ < c → scale c (J (neg e)) ≡ m →
  Arcs e (cyc ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂)))
arcs⁻ {e} {c} U₁ m U₂ ap se 0<c eq = record
  { c = c ; 0<c = 0<c ; x = neg m ; y = m
  ; x-dir = trans (cong (λ v → scale c (J v)) (sym (neg-neg-v e))) (trans (neg-scale c (J (neg e))) (cong neg eq))
  ; y-dir = eq
  ; P = tailY U₁ m U₂ ; N = tailZX U₁ m U₂
  ; P-end = lastY U₁ m U₂ ; N-end = lastZX U₁ m U₂
  ; P-sign = All.map (λ {v} h → ge0⁻ (subst (_≤ 0ℚ) (dot-neg v e) (dot≤0 {neg e} {m} se {v} h))) (signs-Y {U₁} {m} {U₂} ap)
  ; N-sign = All.map (λ {v} h → le0⁻ (subst (0ℚ ≤_) (dot-neg v e) (dot≥0 {neg e} {m} se {v} h))) (signs-ZX {U₁} {m} {U₂} ap)
  ; pairs = circle-rot U₁ m U₂
  }

------------------------------------------------------------------------
-- The sectors of the sites

private
  Circle : List Vec → List (Vec × Vec)
  Circle U = cyc (U ++ map neg U)

  -- b is the Boolean isUpperᵇ (J e); neg (J e) is J (neg e) by computation.
  by-side : ∀ {e m} (b : Bool) U₁ U₂ → AllPairs Sorted (U₁ ++ m ∷ U₂) → Upper m →
    Upper (if b then J e else neg (J e)) → SE (if b then J e else neg (J e)) m → Arcs e (Circle (U₁ ++ m ∷ U₂))
  by-side {e} {m} true U₁ U₂ ap um uj se = go (par-scale⁺ uj um (se-zero {J e} {m} se))
    where
    go : (∃ λ c → 0ℚ < c × scale c (J e) ≡ m) → Arcs e (Circle (U₁ ++ m ∷ U₂))
    go (c , 0<c , eq) = arcs⁺ {e} {c} U₁ m U₂ ap se 0<c eq
  by-side {e} {m} false U₁ U₂ ap um uj se = go (par-scale⁺ uj um (se-zero {J (neg e)} {m} se))
    where
    go : (∃ λ c → 0ℚ < c × scale c (J (neg e)) ≡ m) → Arcs e (Circle (U₁ ++ m ∷ U₂))
    go (c , 0<c , eq) = arcs⁻ {e} {c} U₁ m U₂ ap se 0<c eq

  split-at : ∀ {e m} U → AllPairs Sorted U → Upper m → Upper (toUpper (J e)) → SE (toUpper (J e)) m →
    (∃₂ λ U₁ U₂ → U ≡ U₁ ++ m ∷ U₂) → Arcs e (Circle U)
  split-at {e} {m} U ap um uj se (U₁ , U₂ , eq) =
    subst (λ V → Arcs e (Circle V)) (sym eq)
      (by-side {e} {m} (isUpperᵇ (J e)) U₁ U₂ (subst (AllPairs Sorted) eq ap) um uj se)

sectors-arcs : ∀ sites {e : Vec} → e ∈ pairDiffs sites → e ≢ 0v → Arcs e (sectors sites)
sectors-arcs sites {e} mem nz = go (cover-ray sites {e} mem nz)
  where
  go : (∃ λ m → m ∈ upRays sites × SE (toUpper (J e)) m) → Arcs e (sectors sites)
  go (m , mU , se) = split-at {e} {m} (upRays sites) (upRays-sorted sites) (All.lookup (upRays-upper sites) mU)
    (toUpper-Upper (proj₁ (J e)) (proj₂ (J e)) (J-nz nz)) se (∈-∃++ mU)
