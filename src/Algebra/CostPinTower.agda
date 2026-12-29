{-# OPTIONS --safe --without-K #-}
-- Iterated pin extension: pinning every bounded class of a finite family.
--
-- Start from a cost relation R0 with a supplied cost for every class and the unit bounded
-- below by 0 in its saturation.  A `Tower R' xs` records that the cost relation R' extends R0
-- (C0 ⊆ C', rules valid for all catalysts in R0 stay valid), that the unit is bounded below by
-- 0 in the saturation H' of R', and that each class of xs is either unbounded below in H' or
-- has a lower bound and is pinned in H'.
--   `pin-step`   adjoining a class a with an H'-lower bound: P-saturation (CostPinExtension) of
--                H' is a cost relation whose saturation keeps all of the above and pins a.
--                Lower bounds of old classes are preserved by `Algebra.CostPinPersist.lb-old`,
--                pins by `pinned-persist`, lifted back by `Algebra.CostSatLift`.
--   `pin-all`    under ¬¬, for any finite list of classes, case split (Algebra.CostFiniteTable
--                .dichotomy) in the current relation and `pin-step` in the bounded case.
-- Hp changes at each step, so later brackets are taken in the final relation.  Only ¬¬ monad
-- and decidable ≤ on ℚ are used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts, "Pin D first").
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinTower {c ℓ p} (M : CommutativeMonoid c ℓ) (R0 : CostRelation M p) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open CommutativeMonoid M using (Carrier; _∙_; ε)
open CostRelation R0 using () renaming (C to C0)
import Algebra.CostSatLift as SL
import Algebra.CostPinPersist as PP
import Algebra.CostPSaturation as PS
import Algebra.CostFiniteTable as FT

record Tower {q} (R' : CostRelation M q) (xs : List Carrier) : Set (c ⊔ˡ p ⊔ˡ q) where
  open CostRelation R' using () renaming (C to C')
  open Saturation M R' using () renaming (H to H'; LowerBound to LB'; Pinned to Pin')
  field
    cont  : ∀ {x r} → C0 x r → C' x r
    valid : ∀ {k x r} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → SL.Valid M R0 {k} x r ys ss → SL.Valid M R' {k} x r ys ss
    ulb   : LB' ε 0ℚ
    pins  : ∀ {x} → x ∈ xs → (∀ r → H' x r) ⊎ Σ ℚ (λ s → LB' x s × Pin' x)

-- The trivial tower: R0 itself, with the unit bounded below by 0.
base : Saturation.LowerBound M R0 ε 0ℚ → Tower R0 []
base ulb = record { cont = λ c → c ; valid = λ v → v ; ulb = ulb ; pins = λ () }

module _ {q} (R' : CostRelation M q) where
  open CostRelation R' using () renaming (C to C')
  open Saturation M R' using () renaming (H to H'; LowerBound to LB'; Pinned to Pin'; C⇒H to C⇒H'; unit-pinned to unit-pinned')

  -- Adjoin a with an H'-lower bound s0 and a cost u0 in R'.
  pin-step : ∀ {xs a s0 u0} → Tower R' xs → (lb0 : LB' a s0) → (cu0 : C' a u0)
           → Tower (PS.PSat.saturationP M R' lb0 cu0) (a ∷ xs)
  pin-step {xs} {a} {s0} {u0} T lb0 cu0 = record
    { cont = λ {x} {r} c → H⊆Hp {x} {r} (C⇒H' {x} {r} (Tower.cont T c))
    ; valid = λ {k} {x} {r} {ys} {ss} v → valid'' {k} {x} {r} {ys} {ss} v
    ; ulb = ulb''
    ; pins = pins''
    }
    where
      open PS.PSat M R' lb0 cu0
      module S'' = Saturation M (saturationP)
      open import Algebra.CostSatLift M saturationP using (lb-lift; pinned-lift)
      valid'' : ∀ {k x r} {ys : Fin k → Carrier} {ss : Fin k → ℚ} → SL.Valid M R0 {k} x r ys ss
              → SL.Valid M saturationP {k} x r ys ss
      valid'' {k} {x} {r} {ys} {ss} v =
        PP.valid-P M R' lb0 cu0 {k} {x} {r} {ys} {ss}
          (SL.valid-sat M R' {k} {x} {r} {ys} {ss} (Tower.valid T {x = x} {r = r} {ys = ys} {ss = ss} v))
      ulb'' : S''.LowerBound ε 0ℚ
      ulb'' = lb-lift (PP.lb-old M R' lb0 cu0 (Tower.ulb T) (unit-pinned') (Tower.ulb T))
      pins'' : ∀ {x} → x ∈ (a ∷ xs) → (∀ r → S''.H x r) ⊎ Σ ℚ (λ s → S''.LowerBound x s × S''.Pinned x)
      pins'' (here refl) = inj₂ (s0 , lb-lift (lb-persist lb0) , pinned-lift pinned-new)
      pins'' {x} (there m) with Tower.pins T m
      ... | inj₁ un = inj₁ (λ r → S''.C⇒H {x} {r} (H⊆Hp {x} {r} (un r)))
      ... | inj₂ (s , lb , pn) = inj₂ (s , lb-lift (PP.lb-old M R' lb0 cu0 (Tower.ulb T) pn lb) , pinned-lift (pinned-persist pn))

-- Pinning under ¬¬.  After the first step every relation of the tower has level c ⊔ p.
module _ (cost0 : ∀ x → Σ ℚ (C0 x)) where

  -- The first step pins the unit (lower bound 0, cost 0); it lifts R0 to level c ⊔ p.
  init : (ulb : Saturation.LowerBound M R0 ε 0ℚ)
       → Tower (PS.PSat.saturationP M R0 ulb (CostRelation.unit R0)) (ε ∷ [])
  init ulb = pin-step R0 (base ulb) ulb (CostRelation.unit R0)

  -- Pin one class a: unbounded below, or bounded and pinned in the extended relation.
  pin-class : ∀ (R' : CostRelation M (c ⊔ˡ p)) {xs} → Tower R' xs → ∀ a
            → ¬¬ Σ (CostRelation M (c ⊔ˡ p)) (λ R'' → Tower R'' (a ∷ xs))
  pin-class R' {xs} T a = ¬¬-bind (FT.dichotomy M R' a) go
    where
      go : FT.Dich M R' a → ¬¬ Σ (CostRelation M (c ⊔ˡ p)) (λ R'' → Tower R'' (a ∷ xs))
      go (inj₁ un) = ¬¬-return (R' , record
        { cont = λ {x} {r} c → Tower.cont T {x} {r} c
        ; valid = λ {k} {x} {r} {ys} {ss} v → Tower.valid T {k} {x} {r} {ys} {ss} v ; ulb = Tower.ulb T
        ; pins = λ { (here refl) → inj₁ un ; (there m) → Tower.pins T m } })
      go (inj₂ (s0 , lb)) = ¬¬-return (_ , pin-step R' T lb (Tower.cont T (proj₂ (cost0 a))))

  -- Pin every class of a finite list.
  pin-list : ∀ (R' : CostRelation M (c ⊔ˡ p)) {xs} → Tower R' xs → ∀ ys
           → ¬¬ Σ (CostRelation M (c ⊔ˡ p)) (λ R'' → Tower R'' (ys ++ xs))
  pin-list R' T [] = ¬¬-return (R' , T)
  pin-list R' {xs} T (y ∷ ys) =
    ¬¬-bind (pin-list R' T ys) (λ { (R'' , T'') → pin-class R'' T'' y })
