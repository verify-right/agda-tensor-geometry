{-# OPTIONS --safe --without-K #-}
-- The width wList of the hull polygon of a list as a `ListPrice`.
--
-- Arithmetic.ListPrice.ListPrice has four laws: hull-inv, point, grows, sub.
-- For δL = wList (half the perimeter of the hull polygon, Arithmetic.WidthMask),
--   hull-inv and point hold for all length laws (this module);
--   grows reduces to the one-point step  `AddPoint`:  wList A ≤ wList (x ∷ A);
--   sub is hypothesis `Sub`, the submodularity of the perimeter of convex hulls.
-- Both hypotheses are true for the Euclidean, ℓ¹ and ℓ^∞ lengths (random test over ℚ
-- point sets with collinear, coincident and empty-intersection cases; the script is
-- reports/fan-listprice-test.py). They are not proved here: conv A is in general an
-- iterated clip, not a single clip, of conv (x ∷ A), and the cyclic angular order of a
-- clipped walk is not formalised (Arithmetic.ClipWidthCut, assumption (A)).
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.WListPrice
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.ConvexSplit using (diff)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.ListPrice G using (ListPrice)
import Arithmetic.ListPriceFromStep G as FS
import Arithmetic.SubFromDiminishing G as SD
open import Arithmetic.PlanarHull using (InHull; hull-point; hull-empty)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.WalkTelescope using (QPlane)
import Arithmetic.WidthMask as WM
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (zero)
open import Data.Fin.Subset using (⁅_⁆)
open import Data.Fin.Subset.Properties using (x∈⁅x⁆)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst)

open Calc QPlane using (conv-mono)
open OrderedAbelianGroup G using (_≤_; _+_; 0#; ≤-refl; ≤-trans) renaming (Carrier to V)

private module W0 = WM {0} (λ ())

wL : List Point → V
wL = W0.wList G L S D H ℓ isℓ

-- Lists with the same hull have the same width.
wL-hull : ∀ {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wL A ≡ wL B
wL-hull {[]} {[]} f g = refl
wL-hull {[]} {y ∷ B} f g = ⊥-elim (hull-empty (g (hull-point (here refl))))
wL-hull {x ∷ A} {[]} f g = ⊥-elim (hull-empty (f (hull-point (here refl))))
wL-hull {x ∷ A} {y ∷ B} f g = W0.wList-cong G L S D H ℓ isℓ (λ c → hull→conv (f (conv→hull c))) (λ c → hull→conv (g (conv→hull c)))

wL-members : ∀ {A B} → (∀ {y} → y ∈ A → y ∈ B) → (∀ {y} → y ∈ B → y ∈ A) → wL A ≡ wL B
wL-members f g = wL-hull (hull-sub f) (hull-sub g)

-- A single point has width 0 (its hull is the segment [x,x]).
wL-point : ∀ x → wL (x ∷ []) ≡ 0#
wL-point x = WM1.wMask-flat G L S D H ℓ isℓ {⁅ zero ⁆} (zero , x∈⁅x⁆ zero) x x
  (conv-mono (λ { (j , j∈ , refl) → here refl }))
  (conv-mono (λ { (here refl) → zero , x∈⁅x⁆ zero , refl ; (there (here refl)) → zero , x∈⁅x⁆ zero , refl })) len
  where
  module WM1 = WM {1} (λ _ → x)
  len : LengthLaws.IsLen L (diff x x) 0#
  len = subst (λ v → LengthLaws.IsLen L v 0#) (sym (diff-self x)) (LengthLaws.len-zero L)
    where diff-self : ∀ a → diff a a ≡ (0ℚ , 0ℚ)
          diff-self (a₁ , a₂) = cong₂ _,_ (Q.+-inverseʳ a₁) (Q.+-inverseʳ a₂)

-- Hypotheses on the width of hulls, instantiated at wL.
AddPoint : Set
AddPoint = FS.AddPoint wL wL-hull wL-point

Sub : Set
Sub = FS.Sub wL wL-hull wL-point

wList-ListPrice : AddPoint → Sub → ListPrice wL
wList-ListPrice = FS.step-ListPrice wL wL-hull wL-point

-- Diminishing returns of wL (the increment by one point is anti-monotone in the base list)
-- replaces Sub.
Diminishing : Set
Diminishing = SD.Diminishing wL wL-members

wList-ListPrice-dim : AddPoint → Diminishing → ListPrice wL
wList-ListPrice-dim ap dim = wList-ListPrice ap (SD.sub-from-diminishing wL wL-members dim)
