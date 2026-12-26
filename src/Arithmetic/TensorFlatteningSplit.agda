{-# OPTIONS --safe --without-K #-}
-- Flattening rank under leg refinement, and unit legs at interior positions.
--
-- (1) A leg of dimension 1 may be a row or a column at any position:
--       rk (ds₁ ++ˢ (true , cs)) T ≡ rk (ds₁ ++ˢ (false , cs)) T      for T : Tensor (ds₁ ++ 1 ∷ ds₂)   (`rk-unit-leg-at`),
--     by induction on the legs before the unit leg, lifting `CutMaps` through a leading leg.
--
-- (2) Leg refinement.  `Fin (a * b) ≃ Fin a × Fin b` (`combine`, `remQuot`) splits one leg of dimension a·b into
--     legs of dimensions a and b.  The refined tensor is `split T = T ∘ unsplit` with
--       unsplit (i , j , x) = (combine i j , x).
--     A cut of the refined shape that puts both new legs on the same side is a cut of T:
--       rk (c , c , cs) (split T) ≡ rk (c , cs) T                                                   (`rk-split`).
--     This is the inverse direction of the `group` move of `Arithmetic.TensorFlatteningRegroup`.
-- (3) Moving the b leg across the cut gives r′ ≤ b·r and r ≤ b·r′ (rk-split-separating).
--     Both bounds are sharp. See examples/agda/Arithmetic/SeparatingSharpExample.agda.
module Arithmetic.TensorFlatteningSplit where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.TensorFlatteningSeparating using (Bounds; bounds-sym; Move; front; under; rk-move)
open import Arithmetic.TensorFlatteningReindex
open import Tensor.Finite QS using (Tensor)

------------------------------------------------------------------------
-- Unit leg at an interior position

infixr 5 _++ˢ_
_++ˢ_ : ∀ {ds es} → Sel ds → Sel es → Sel (ds ++ es)
_++ˢ_ {[]} _ cs = cs
_++ˢ_ {d ∷ ds} (b , bs) cs = b , bs ++ˢ cs

-- Lifting the identity cut through a leading leg, as a row or as a column.
liftRow : ∀ {d ds} {bs cs : Sel ds} → CutMaps {ds} {ds} id bs cs →
  CutMaps {d ∷ ds} {d ∷ ds} id (true , bs) (true , cs)
liftRow M = record
  { ρ′ = λ { (i , r) → i , ρ′ M r } ; γ′ = γ′ M
  ; ρ = λ { (i , r) → i , ρ M r } ; γ = γ M
  ; ρ′ρ = λ { (i , r) → cong (i ,_) (ρ′ρ M r) } ; γ′γ = γ′γ M
  ; law = λ { (i , r) c → cong (i ,_) (law M r c) } }

liftCol : ∀ {d ds} {bs cs : Sel ds} → CutMaps {ds} {ds} id bs cs →
  CutMaps {d ∷ ds} {d ∷ ds} id (false , bs) (false , cs)
liftCol M = record
  { ρ′ = ρ′ M ; γ′ = λ { (j , c) → j , γ′ M c }
  ; ρ = ρ M ; γ = λ { (j , c) → j , γ M c }
  ; ρ′ρ = ρ′ρ M ; γ′γ = λ { (j , c) → cong (j ,_) (γ′γ M c) }
  ; law = λ { r (j , c) → cong (j ,_) (law M r c) } }

unit-cut-at : ∀ ds₁ {ds₂} (b : Sel ds₁) (cs : Sel ds₂) →
  CutMaps {ds₁ ++ 1 ∷ ds₂} {ds₁ ++ 1 ∷ ds₂} id (b ++ˢ (false , cs)) (b ++ˢ (true , cs))
unit-cut-at [] _ cs = record
  { ρ′ = λ { (_ , r) → r } ; γ′ = λ c → zero , c
  ; ρ = λ r → zero , r ; γ = λ { (_ , c) → c }
  ; ρ′ρ = λ _ → refl ; γ′γ = λ { (zero , c) → refl }
  ; law = λ { (zero , r) c → refl } }
unit-cut-at (d ∷ ds₁) (true , b) cs = liftRow (unit-cut-at ds₁ b cs)
unit-cut-at (d ∷ ds₁) (false , b) cs = liftCol (unit-cut-at ds₁ b cs)

rk-unit-leg-at : ∀ ds₁ {ds₂} (b : Sel ds₁) (cs : Sel ds₂) (T : Tensor (ds₁ ++ 1 ∷ ds₂)) →
  rk (b ++ˢ (true , cs)) T ≡ rk (b ++ˢ (false , cs)) T
rk-unit-leg-at ds₁ b cs T = rk-cut (unit-cut-at ds₁ b cs) T

------------------------------------------------------------------------
-- Leg refinement a·b ↦ a, b

unsplit : ∀ a b {ds} → Index (a ∷ b ∷ ds) → Index (a ×ₙ b ∷ ds)
unsplit a b (i , j , x) = combine i j , x

split : ∀ a b {ds} → Tensor (a ×ₙ b ∷ ds) → Tensor (a ∷ b ∷ ds)
split a b T = T ∘ unsplit a b

split-cut : ∀ a b {ds} (c : Bool) (cs : Sel ds) → CutMaps (unsplit a b {ds}) (c , cs) (c , c , cs)
split-cut a b true cs = record
  { ρ′ = λ { (i , j , r) → combine i j , r } ; γ′ = id
  ; ρ = λ { (k , r) → proj₁ (remQuot {a} b k) , proj₂ (remQuot {a} b k) , r } ; γ = id
  ; ρ′ρ = λ { (k , r) → cong (_, r) (combine-remQuot {a} b k) } ; γ′γ = λ _ → refl
  ; law = λ { (i , j , r) c → refl } }
split-cut a b false cs = record
  { ρ′ = id ; γ′ = λ { (i , j , c) → combine i j , c }
  ; ρ = id ; γ = λ { (k , c) → proj₁ (remQuot {a} b k) , proj₂ (remQuot {a} b k) , c }
  ; ρ′ρ = λ _ → refl ; γ′γ = λ { (k , c) → cong (_, c) (combine-remQuot {a} b k) }
  ; law = λ { r (i , j , c) → refl } }

rk-split : ∀ a b {ds} (c : Bool) (cs : Sel ds) (T : Tensor (a ×ₙ b ∷ ds)) →
  rk (c , c , cs) (split a b T) ≡ rk (c , cs) T
rk-split a b c cs T = rk-cut (split-cut a b c cs) T

-- Move the leg immediately following a common prefix of the two cuts.
move-at : ∀ b ds₁ {ds₂} (bs : Sel ds₁) (cs : Sel ds₂) →
  Move b {ds₁ ++ b ∷ ds₂} (bs ++ˢ (false , cs)) (bs ++ˢ (true , cs))
move-at b [] _ cs = front cs
move-at b (d ∷ ds) (c , bs) cs = under d c (move-at b ds bs cs)

rk-move-at : ∀ b ds₁ {ds₂} (bs : Sel ds₁) (cs : Sel ds₂) (T : Tensor (ds₁ ++ b ∷ ds₂)) →
  Bounds b (rk (bs ++ˢ (false , cs)) T) (rk (bs ++ˢ (true , cs)) T)
rk-move-at b ds₁ bs cs T = rk-move (move-at b ds₁ bs cs) T

-- The original a·b leg stays on side c, except for its b component.
rk-split-separating : ∀ a b {ds} c (cs : Sel ds) (T : Tensor (a ×ₙ b ∷ ds)) →
  Bounds b (rk (c , cs) T) (rk (c , not c , cs) (split a b T))
rk-split-separating a b true cs T =
  subst (λ r → Bounds b r (rk (true , false , cs) (split a b T)))
    (rk-split a b true cs T) (bounds-sym {b} (rk-move (under a true (front cs)) (split a b T)))
rk-split-separating a b false cs T =
  subst (λ r → Bounds b r (rk (false , true , cs) (split a b T)))
    (rk-split a b false cs T) (rk-move (under a false (front cs)) (split a b T))
