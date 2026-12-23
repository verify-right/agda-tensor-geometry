{-# OPTIONS --safe --without-K #-}
-- The sign link and the seam sites of a cut, constructed.
--
-- Eto, The Integers We Thought We Knew, Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Sites pts : Vec Point n, a direction u and a level c. The signs of the cut
-- are those of the affine form f p = ⟨u,p⟩ − c, computed by
-- Arithmetic.CutSeamSites.signOf (Q.<-cmp).
--
--   `signLink`        ClipSideHulls.SignLink for ss = map (signOf f) pts:
--                     membership in H⁺ (H⁻) is c ≤ ⟨u,pts i⟩ (⟨u,pts i⟩ ≤ c).
--   `addCrossings`    appending the crossings x₁ x₂ of two edges to pts gives the
--                     new-site mask C with MaskSites (hence SeamSites) for x₁ x₂;
--                     the extended signs are the old signs followed by 0s, 0s
--                     (CutSeamSites.seam-signs).
module Arithmetic.SignLinkCut where

open import Arithmetic.ClipSideHulls using (SignLink; MaskSites; module SeamSites)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; H⁺; H⁻; side⁺; side⁻)
open import Arithmetic.CutSeamSites using (signOf; seam-signs; seam-mask; located-seam; located-seam⁻¹; Located)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.ProjectionChain using (dot) renaming (Vec to Dir)
open import Arithmetic.SeamCrossings using (form; Crossing)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; Side; inside; outside; _∈_)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; -_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map; _++_)
import Data.Vec.Properties as V
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Data.Fin.Subset.Properties

open Calc QPlane using (gen)

private
  ≤-to : ∀ {c d} → c ≤ d → 0ℚ ≤ d +ℚ - c
  ≤-to {c} {d} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ c))) (Q.+-monoˡ-≤ (- c) h)

  ≤-from : ∀ {c d} → 0ℚ ≤ d +ℚ - c → c ≤ d
  ≤-from {c} {d} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ c)))
    (Q.≤-trans (Q.+-monoˡ-≤ c h) (Q.≤-reflexive (go d c)))
    where
    go : ∀ d c → (d +ℚ - c) +ℚ c ≡ d
    go = solve-∀

  ≥-to : ∀ {c d} → d ≤ c → d +ℚ - c ≤ 0ℚ
  ≥-to {c} {d} h = Q.≤-trans (Q.+-monoˡ-≤ (- c) h) (Q.≤-reflexive (Q.+-inverseʳ c))

  ≥-from : ∀ {c d} → d +ℚ - c ≤ 0ℚ → d ≤ c
  ≥-from {c} {d} h = Q.≤-trans (Q.≤-reflexive (sym (go d c)))
    (Q.≤-trans (Q.+-monoˡ-≤ c h) (Q.≤-reflexive (Q.+-identityˡ c)))
    where
    go : ∀ d c → (d +ℚ - c) +ℚ c ≡ d
    go = solve-∀

  -- side⁺ (signOf f x) is inside exactly when 0 ≤ f x.
  plus-of : ∀ f x → side⁺ (signOf f x) ≡ inside → 0ℚ ≤ AffineForm.eval f x
  plus-of f x h with Q.<-cmp 0ℚ (AffineForm.eval f x)
  ... | tri< lt _ _ = Q.<⇒≤ lt
  ... | tri≈ _ eq _ = Q.≤-reflexive eq
  plus-of f x () | tri> _ _ _

  plus-to : ∀ f x → 0ℚ ≤ AffineForm.eval f x → side⁺ (signOf f x) ≡ inside
  plus-to f x h with Q.<-cmp 0ℚ (AffineForm.eval f x)
  ... | tri< _ _ _ = refl
  ... | tri≈ _ _ _ = refl
  ... | tri> _ _ gt = Data.Empty.⊥-elim (Q.≤⇒≯ h gt)
    where open import Data.Empty

  minus-of : ∀ f x → side⁻ (signOf f x) ≡ inside → AffineForm.eval f x ≤ 0ℚ
  minus-of f x h with Q.<-cmp 0ℚ (AffineForm.eval f x)
  ... | tri< _ _ _ with () ← h
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  minus-to : ∀ f x → AffineForm.eval f x ≤ 0ℚ → side⁻ (signOf f x) ≡ inside
  minus-to f x h with Q.<-cmp 0ℚ (AffineForm.eval f x)
  ... | tri< lt _ _ = Data.Empty.⊥-elim (Q.≤⇒≯ h lt)
    where open import Data.Empty
  ... | tri≈ _ _ _ = refl
  ... | tri> _ _ _ = refl

  -- membership in the mapped masks
  H⁺-lookup : ∀ {n} (ss : Vec Sign n) i → lookup (H⁺ ss) i ≡ side⁺ (lookup ss i)
  H⁺-lookup ss i = V.lookup-map i side⁺ ss
  H⁻-lookup : ∀ {n} (ss : Vec Sign n) i → lookup (H⁻ ss) i ≡ side⁻ (lookup ss i)
  H⁻-lookup ss i = V.lookup-map i side⁻ ss

module _ {n : ℕ} (pts : Vec Point n) (u : Dir) (c : ℚ) where

  private
    f = form u c
    ss = map (signOf f) pts
    sgn : ∀ i → lookup ss i ≡ signOf f (lookup pts i)
    sgn i = V.lookup-map i (signOf f) pts

  signLink : SignLink (lookup pts) u c ss
  signLink = record
    { plus   = λ {i} m → ≤-from (plus-of f (lookup pts i) (trans (cong side⁺ (sym (sgn i))) (trans (sym (H⁺-lookup ss i)) (V.[]=⇒lookup m))))
    ; plus⁻  = λ {i} h → V.lookup⇒[]= i (H⁺ ss) (trans (H⁺-lookup ss i) (trans (cong side⁺ (sgn i)) (plus-to f (lookup pts i) (≤-to h))))
    ; minus  = λ {i} m → ≥-from (minus-of f (lookup pts i) (trans (cong side⁻ (sym (sgn i))) (trans (sym (H⁻-lookup ss i)) (V.[]=⇒lookup m))))
    ; minus⁻ = λ {i} h → V.lookup⇒[]= i (H⁻ ss) (trans (H⁻-lookup ss i) (trans (cong side⁻ (sgn i)) (minus-to f (lookup pts i) (≥-to h))))
    }

-- Adding the two crossings as new sites.
module _ {n : ℕ} (pts : Vec Point n) (u : Dir) (c : ℚ) (x₁ x₂ : Point)
         (on₁ : dot u x₁ ≡ c) (on₂ : dot u x₂ ≡ c) where

  -- Sites of the extended universe and the mask of the two new sites.
  addCrossings : Vec Point (n + 2)
  addCrossings = pts ++ (x₁ ∷ x₂ ∷ [])

  crossingMask : Subset (n + 2)
  crossingMask = seam-mask pts (x₁ ∷ x₂ ∷ [])

  crossing-maskSites : ∀ ss → MaskSites (lookup addCrossings) u c ss crossingMask x₁ x₂
  crossing-maskSites ss = record
    { on-line = λ {z} m → on z (located-seam⁻¹ pts (x₁ ∷ x₂ ∷ []) (z , V.[]=⇒lookup m , refl))
    ; cross₁ = gen (located-site zero)
    ; cross₂ = gen (located-site (suc zero)) }
    where
    on : ∀ z → ∃ (λ j → lookup (x₁ ∷ x₂ ∷ []) j ≡ lookup addCrossings z) → dot u (lookup addCrossings z) ≡ c
    on z (zero , e) = trans (cong (dot u) (sym e)) on₁
    on z (suc zero , e) = trans (cong (dot u) (sym e)) on₂
    located-site : ∀ j → ∃ λ i → i ∈ crossingMask × lookup addCrossings i ≡ lookup (x₁ ∷ x₂ ∷ []) j
    located-site j with located-seam pts (x₁ ∷ x₂ ∷ []) j
    ... | i , m , e = i , V.lookup⇒[]= i crossingMask m , e
