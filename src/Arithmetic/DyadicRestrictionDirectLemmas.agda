{-# OPTIONS --safe --without-K #-}
-- Direct-sum laws as restrictions by selectors (height 0):
--     direct z S T  ⪰  direct z′ T S           (commutativity)
-- The leg map  Fin (e + d) → Fin (d + e)  swaps the two blocks.  Entries of a direct sum are
-- `direct-entry`: the sum of the left and right partial lookups, so the proof is an index computation
-- on each leg followed by commutativity of +.
module Arithmetic.DyadicRestrictionDirectLemmas where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionPowerDirect using (direct-entry; Dist; zG; zH; zS)
open import Arithmetic.DyadicRestrictionCopiesKron using (gL; gR; gLleg; gRleg; gLleg-↑ˡ; gLleg-↑ʳ; gRleg-↑ˡ; gRleg-↑ʳ)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; kron; left; right)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (zkOf; kron-direct-sel′; direct-kron-sel′)
open import Arithmetic.DyadicRestrictionKronComm using (SelRestricts-kron-comm)
open import Arithmetic.DyadicRestrictionAssoc using (SelRestricts-assoc)
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (zipAB; zipPre; left-0; right-0)

------------------------------------------------------------------------
-- Commutativity

-- One leg: swap the blocks.
swp : ∀ d e → Fin (e +ₙ d) → Fin (d +ₙ e)
swp d e y = [ (λ j → d ↑ʳ j) , (λ i → i ↑ˡ e) ]′ (splitAt e y)

swp-↑ˡ : ∀ d e (j : Fin e) → swp d e (j ↑ˡ d) ≡ d ↑ʳ j
swp-↑ˡ d e j rewrite FP.splitAt-↑ˡ e j d = refl

swp-↑ʳ : ∀ d e (i : Fin d) → swp d e (e ↑ʳ i) ≡ i ↑ˡ e
swp-↑ʳ d e i rewrite FP.splitAt-↑ʳ e d i = refl

swpL : ∀ d e (y : Fin (e +ₙ d)) → gLleg d e (swp d e y) ≡ gRleg e d y
swpL d e = fin-cases e d (λ y → gLleg d e (swp d e y) ≡ gRleg e d y)
  (λ j → trans (cong (gLleg d e) (swp-↑ˡ d e j)) (trans (gLleg-↑ʳ d e j) (sym (gRleg-↑ˡ e d j))))
  (λ i → trans (cong (gLleg d e) (swp-↑ʳ d e i)) (trans (gLleg-↑ˡ d e i) (sym (gRleg-↑ʳ e d i))))

swpR : ∀ d e (y : Fin (e +ₙ d)) → gRleg d e (swp d e y) ≡ gLleg e d y
swpR d e = fin-cases e d (λ y → gRleg d e (swp d e y) ≡ gLleg e d y)
  (λ j → trans (cong (gRleg d e) (swp-↑ˡ d e j)) (trans (gRleg-↑ʳ d e j) (sym (gLleg-↑ˡ e d j))))
  (λ i → trans (cong (gRleg d e) (swp-↑ʳ d e i)) (trans (gRleg-↑ˡ d e i) (sym (gLleg-↑ʳ e d i))))

-- All legs.
swpI : ∀ {ds es fs fs′} → Zip _+ₙ_ ds es fs → Zip _+ₙ_ es ds fs′ → Index fs′ → Index fs
swpI end end tt = tt
swpI (leg {d} {e} z) (leg z′) (y , ys) = swp d e y , swpI z z′ ys

pfSwp : ∀ {ds es fs fs′} → Zip _+ₙ_ ds es fs → Zip _+ₙ_ es ds fs′ → Pf fs′ fs
pfSwp end end = []
pfSwp (leg {d} {e} z) (leg z′) = (λ y → just (swp d e y)) ∷ pfSwp z z′

gapp-pfSwp : ∀ {ds es fs fs′} (z : Zip _+ₙ_ ds es fs) (z′ : Zip _+ₙ_ es ds fs′) (y : Index fs′) →
  gapp (pfSwp z z′) y ≡ just (swpI z z′ y)
gapp-pfSwp end end tt = refl
gapp-pfSwp (leg z) (leg z′) (y , ys) rewrite gapp-pfSwp z z′ ys = refl

gL-swp : ∀ {ds es fs fs′} (z : Zip _+ₙ_ ds es fs) (z′ : Zip _+ₙ_ es ds fs′) (y : Index fs′) →
  gapp (gL z) (swpI z z′ y) ≡ gapp (gR z′) y
gL-swp end end tt = refl
gL-swp (leg {d} {e} z) (leg z′) (y , ys) = cong₂ consM (swpL d e y) (gL-swp z z′ ys)

gR-swp : ∀ {ds es fs fs′} (z : Zip _+ₙ_ ds es fs) (z′ : Zip _+ₙ_ es ds fs′) (y : Index fs′) →
  gapp (gR z) (swpI z z′ y) ≡ gapp (gL z′) y
gR-swp end end tt = refl
gR-swp (leg {d} {e} z) (leg z′) (y , ys) = cong₂ consM (swpR d e y) (gR-swp z z′ ys)

SelRestricts-direct-comm : ∀ {ds es fs fs′} (z : Zip _+ₙ_ ds es fs) (z′ : Zip _+ₙ_ es ds fs′)
  (S : Tensor ds) (T : Tensor es) → SelRestricts (direct z S T) (direct z′ T S)
SelRestricts-direct-comm z z′ S T =
  restricts (selMaps (pfSwp z z′)) wit , SelMaps-selMaps (pfSwp z z′)
  where
  wit : act (selMaps (pfSwp z z′)) (direct z S T) ≈ᵗ direct z′ T S
  wit y =
    trans (act-sel (pfSwp z z′) (direct z S T) y)
    (trans (cong (maybe′ (direct z S T) 0ℚ) (gapp-pfSwp z z′ y))
    (trans (direct-entry z S T (swpI z z′ y))
    (trans (cong₂ ℚ._+_ (cong (maybe′ S 0ℚ) (gL-swp z z′ y)) (cong (maybe′ T 0ℚ) (gR-swp z z′ y)))
    (trans (QP.+-comm (maybe′ S 0ℚ (gapp (gR z′) y)) (maybe′ T 0ℚ (gapp (gL z′) y)))
           (sym (direct-entry z′ T S y))))))

------------------------------------------------------------------------
-- ⊗ distributes over ⊕ in the right factor:  X ⊗ (A ⊕ B)  ≅  (X ⊗ A) ⊕ (X ⊗ B).
-- Commute the factors, distribute on the left (`kron-direct-sel′`), commute back inside the sum.
-- `D` carries the leg sizes of A, B, X.

SelRestricts-kron-direct-right : ∀ {ds es ps fs kx g₁ g₂ g₃} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs)
  (zx : Zip _×ₙ_ ps fs kx) (z₁ : Zip _×ₙ_ ps ds g₁) (z₂ : Zip _×ₙ_ ps es g₂) (z₃ : Zip _+ₙ_ g₁ g₂ g₃)
  (X : Tensor ps) (A : Tensor ds) (B : Tensor es) →
  SelRestricts (kron zx X (direct z A B)) (direct z₃ (kron z₁ X A) (kron z₂ X B))
SelRestricts-kron-direct-right D z zx z₁ z₂ z₃ X A B =
  SelRestricts-trans (SelRestricts-kron-comm zx (zkOf z D) X (direct z A B))
  (SelRestricts-trans (kron-direct-sel′ D z (zkOf z D) A B X)
    (SelRestricts-direct (zS D) z₃ (SelRestricts-kron-comm (zG D) z₁ A X) (SelRestricts-kron-comm (zH D) z₂ B X)))

SelRestricts-direct-kron-right : ∀ {ds es ps fs kx g₁ g₂ g₃} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs)
  (zx : Zip _×ₙ_ ps fs kx) (z₁ : Zip _×ₙ_ ps ds g₁) (z₂ : Zip _×ₙ_ ps es g₂) (z₃ : Zip _+ₙ_ g₁ g₂ g₃)
  (X : Tensor ps) (A : Tensor ds) (B : Tensor es) →
  SelRestricts (direct z₃ (kron z₁ X A) (kron z₂ X B)) (kron zx X (direct z A B))
SelRestricts-direct-kron-right D z zx z₁ z₂ z₃ X A B =
  SelRestricts-trans
    (SelRestricts-direct z₃ (zS D) (SelRestricts-kron-comm z₁ (zG D) X A) (SelRestricts-kron-comm z₂ (zH D) X B))
  (SelRestricts-trans (direct-kron-sel′ D z (zkOf z D) A B X)
    (SelRestricts-kron-comm (zkOf z D) zx (direct z A B) X))

------------------------------------------------------------------------
-- Associativity, left bracketing to right bracketing (the converse of `SelRestricts-assoc`).
-- Derived from the forward law by commutativity:
--     (S ⊕ T) ⊕ U ≅ U ⊕ (S ⊕ T) ≅ U ⊕ (T ⊕ S) ⪰ (U ⊕ T) ⊕ S ≅ S ⊕ (U ⊕ T) ≅ S ⊕ (T ⊕ U).
-- The intermediate leg sizes are computed from the zips of the source.

swSh : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Shape
swSh end = []
swSh (leg {d} {e} z) = (e +ₙ d) ∷ swSh z

swZ : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Zip _+ₙ_ es ds (swSh z)
swZ end = end
swZ (leg z) = leg (swZ z)

-- U ⊕ (T ⊕ S):  gs with (e + d)
sh3 : ∀ {ds es fs gs hs} → Zip _+ₙ_ fs gs hs → Zip _+ₙ_ ds es fs → Shape
sh3 end end = []
sh3 (leg {_} {g} z₂) (leg {d} {e} z₁) = (g +ₙ (e +ₙ d)) ∷ sh3 z₂ z₁

z3 : ∀ {ds es fs gs hs} (z₂ : Zip _+ₙ_ fs gs hs) (z₁ : Zip _+ₙ_ ds es fs) → Zip _+ₙ_ gs (swSh z₁) (sh3 z₂ z₁)
z3 end end = end
z3 (leg z₂) (leg z₁) = leg (z3 z₂ z₁)

-- U ⊕ T, then (U ⊕ T) ⊕ S
sh4 : ∀ {ds es fs gs hs} → Zip _+ₙ_ fs gs hs → Zip _+ₙ_ ds es fs → Shape
sh4 end end = []
sh4 (leg {_} {g} z₂) (leg {d} {e} z₁) = (g +ₙ e) ∷ sh4 z₂ z₁

z4 : ∀ {ds es fs gs hs} (z₂ : Zip _+ₙ_ fs gs hs) (z₁ : Zip _+ₙ_ ds es fs) → Zip _+ₙ_ gs es (sh4 z₂ z₁)
z4 end end = end
z4 (leg z₂) (leg z₁) = leg (z4 z₂ z₁)

sh5 : ∀ {ds es fs gs hs} → Zip _+ₙ_ fs gs hs → Zip _+ₙ_ ds es fs → Shape
sh5 end end = []
sh5 (leg {_} {g} z₂) (leg {d} {e} z₁) = ((g +ₙ e) +ₙ d) ∷ sh5 z₂ z₁

z5 : ∀ {ds es fs gs hs} (z₂ : Zip _+ₙ_ fs gs hs) (z₁ : Zip _+ₙ_ ds es fs) → Zip _+ₙ_ (sh4 z₂ z₁) ds (sh5 z₂ z₁)
z5 end end = end
z5 (leg z₂) (leg z₁) = leg (z5 z₂ z₁)

SelRestricts-assoc-rev : ∀ {ds es gs fs hs is js} (z₁ : Zip _+ₙ_ ds es fs) (z₂ : Zip _+ₙ_ fs gs hs)
  (w₁ : Zip _+ₙ_ es gs is) (w₂ : Zip _+ₙ_ ds is js) (S : Tensor ds) (T : Tensor es) (U : Tensor gs) →
  SelRestricts (direct z₂ (direct z₁ S T) U) (direct w₂ S (direct w₁ T U))
SelRestricts-assoc-rev z₁ z₂ w₁ w₂ S T U =
  SelRestricts-trans (SelRestricts-direct-comm z₂ (swZ z₂) (direct z₁ S T) U)
  (SelRestricts-trans (SelRestricts-direct (swZ z₂) (z3 z₂ z₁) (SelRestricts-refl U) (SelRestricts-direct-comm z₁ (swZ z₁) S T))
  (SelRestricts-trans (SelRestricts-assoc (z4 z₂ z₁) (z5 z₂ z₁) (swZ z₁) (z3 z₂ z₁) U T S)
  (SelRestricts-trans (SelRestricts-direct-comm (z5 z₂ z₁) (swZ (z5 z₂ z₁)) (direct (z4 z₂ z₁) U T) S)
    (SelRestricts-direct (swZ (z5 z₂ z₁)) w₂ (SelRestricts-refl S) (SelRestricts-direct-comm (z4 z₂ z₁) w₁ U T)))))

------------------------------------------------------------------------
-- The converse of `copies-add`:  direct (copies a Z) (copies b Z) ⪰ copies (a + b) Z.

private variable
  ds : Shape

copies-unit-rev : ∀ b (Z : Tensor ds) →
  SelRestricts (direct (zipAB (0 ×ₙ_) (b ×ₙ_) ds) (copies 0 Z) (copies b Z)) (copies b Z)
copies-unit-rev {ds} b Z = restricts (idMaps _) eq , SelMaps-id _
  where
  eq : ∀ x → act (idMaps _) (direct (zipAB (0 ×ₙ_) (b ×ₙ_) ds) (copies 0 Z) (copies b Z)) x ≡ copies b Z x
  eq x = trans (act-id _ _ x)
    (trans (cong₂ ℚ._+_ (left-0 b ds (copies 0 Z) (λ _ → refl) x)
             (trans (act-cong {As = right (zipAB (0 ×ₙ_) (b ×ₙ_) ds)} (right-0 b ds) (λ _ → refl) x) (act-id _ (copies b Z) x)))
           (QP.+-identityˡ _))

copies-add-rev : ∀ a b (Z : Tensor ds) →
  SelRestricts (direct (zipAB (a ×ₙ_) (b ×ₙ_) _) (copies a Z) (copies b Z)) (copies (a +ₙ b) Z)
copies-add-rev zero    b Z = copies-unit-rev b Z
copies-add-rev {ds} (suc a) b Z =
  SelRestricts-trans
    (SelRestricts-assoc-rev (zipSuc ds a) (zipAB (suc a ×ₙ_) (b ×ₙ_) ds) (zipAB (a ×ₙ_) (b ×ₙ_) ds)
      (zipPre (λ d → a ×ₙ d +ₙ b ×ₙ d) ds) Z (copies a Z) (copies b Z))
    (SelRestricts-direct (zipPre (λ d → a ×ₙ d +ₙ b ×ₙ d) ds) (zipSuc ds (a +ₙ b)) (SelRestricts-refl Z) (copies-add-rev a b Z))
