{-# OPTIONS --safe --without-K #-}
-- Rotation of a polygon's edge list to a falling block followed by a rising
-- block.
--
-- For a direction u the projections ⟨u,eᵢ⟩ of the edges of a polygon form a
-- unimodal chain (Arithmetic.ProjectionChain.unimodal-edges): three blocks of
-- signs + − + or − + −. Rotating the closed edge list to start where the
-- last block ends gives
--
--     d ++ c  =  D ++ U,   edges P = c ++ d,
--
-- with ⟨u,·⟩ ≤ 0 on D and ≥ 0 on U. The walk from the start of d ++ c
-- (Arithmetic.PolygonRotate.rotate-closed) first descends along D, then
-- ascends along U, and returns to its start. The start is a vertex where
-- ⟨u,·⟩ is maximal; this is not needed below.
module Arithmetic.ClipRotate where

open import Arithmetic.ChainSpread using (Unimodal; pnp; npn)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; unimodal-edges)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

record Rotation (P : Polygon) (u : Vec) : Set where
  field
    c d D U : List Vec
    split   : edges P ≡ c ++ d
    rot     : d ++ c ≡ D ++ U
    falling : All (λ e → dot u e ≤ 0ℚ) D
    rising  : All (λ e → 0ℚ ≤ dot u e) U

private
  cons-inj : ∀ {a b : ℚ} {as bs : List ℚ} → a ∷ as ≡ b ∷ bs → a ≡ b × as ≡ bs
  cons-inj refl = refl , refl

  -- A list whose image splits is itself split compatibly.
  split-map : ∀ (f : Vec → ℚ) E {X Y} → map f E ≡ X ++ Y →
    ∃ λ EX → ∃ λ EY → E ≡ EX ++ EY × map f EX ≡ X × map f EY ≡ Y
  split-map f E {[]} {Y} h = [] , E , refl , refl , h
  split-map f [] {x ∷ X} ()
  split-map f (e ∷ E) {x ∷ X} {Y} h = step (cons-inj h)
    where
    step : f e ≡ x × map f E ≡ X ++ Y →
      ∃ λ EX → ∃ λ EY → e ∷ E ≡ EX ++ EY × map f EX ≡ x ∷ X × map f EY ≡ Y
    step (hx , ht) with split-map f E ht
    ... | EX , EY , eq , hX , hY = e ∷ EX , EY , cong (e ∷_) eq , cong₂ _∷_ hx hX , hY

  split3 : ∀ (f : Vec → ℚ) E {X Y Z} → map f E ≡ X ++ Y ++ Z →
    ∃ λ EX → ∃ λ EY → ∃ λ EZ → E ≡ EX ++ EY ++ EZ × map f EX ≡ X × map f EY ≡ Y × map f EZ ≡ Z
  split3 f E h with split-map f E h
  ... | EX , EYZ , eq₁ , hX , hYZ with split-map f EYZ hYZ
  ...   | EY , EZ , eq₂ , hY , hZ = EX , EY , EZ , trans eq₁ (cong (EX ++_) eq₂) , hX , hY , hZ

  ++-assoc′ : ∀ {A : Set} (a b c : List A) → (a ++ b) ++ c ≡ a ++ b ++ c
  ++-assoc′ [] b c = refl
  ++-assoc′ (x ∷ a) b c = cong (x ∷_) (++-assoc′ a b c)

  all-map : ∀ {X : List ℚ} {Q : ℚ → Set} (f : Vec → ℚ) {E} → map f E ≡ X → All Q X → All (λ e → Q (f e)) E
  all-map f refl h = All.map⁻ h

  go : ∀ (P : Polygon) (u : Vec) l → Unimodal l → l ≡ map (dot u) (edges P) → Rotation P u
  go P u _ (pnp {X} {Y} {Z} hX hY hZ) eq with split3 (dot u) (edges P) (sym eq)
  ... | EX , EY , EZ , esplit , mX , mY , mZ = record
    { c = EX ; d = EY ++ EZ ; D = EY ; U = EZ ++ EX
    ; split = esplit
    ; rot = ++-assoc′ EY EZ EX
    ; falling = all-map (dot u) mY hY
    ; rising = All.++⁺ (all-map (dot u) mZ hZ) (all-map (dot u) mX hX)
    }
  go P u _ (npn {X} {Y} {Z} hX hY hZ) eq with split3 (dot u) (edges P) (sym eq)
  ... | EX , EY , EZ , esplit , mX , mY , mZ = record
    { c = EX ++ EY ; d = EZ ; D = EZ ++ EX ; U = EY
    ; split = trans esplit (sym (++-assoc′ EX EY EZ))
    ; rot = sym (++-assoc′ EZ EX EY)
    ; falling = All.++⁺ (all-map (dot u) mZ hZ) (all-map (dot u) mX hX)
    ; rising = all-map (dot u) mY hY
    }

rotation : (P : Polygon) (u : Vec) → Rotation P u
rotation P u = go P u _ (unimodal-edges P u) refl
