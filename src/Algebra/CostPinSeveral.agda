{-# OPTIONS --safe --without-K #-}
-- Several distinguished lower bounds, each pinned by one use of `pin-step-req`.
--
-- Algebra.CostPinTable pins one distinguished class, then the unit, then the
-- remaining classes with no required bound.  Here a finite list of classes is
-- given, each with a lower bound s0 and an exhibited upper cost u0 in the cost
-- relation current at that step.  Recursion on `Algebra.CostPinTower.pin-step-req`,
-- starting from a Tower, produces a Tower in which every such pair (a , s0) is
-- required, so a is pinned at s0.  Bisection, P-saturation and the rational row
-- system are not re-proved.  The result is the Tower, not a pin table.
--
-- `pin-step-req` indexes the extended tower by `(a ∷ xs)` and `((a , s0) ∷ req)`.
-- A class already present is accepted as another list entry, not as an update of
-- the old bound.  Equality of classes is not decidable, so a repeated class is
-- not removed and the two lower bounds are not combined.  Pass each class once.
--
-- One `pin-step-req` on a relation of level p returns a relation of level c ⊔ p,
-- and further steps stay there, as in `pin-list`.  `pin-several` iterates at
-- that level.  `pin-several-from` takes the first class in a tower of level p
-- and continues with `pin-several`.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinSeveral {c ℓ p} (M : CommutativeMonoid c ℓ) (R0 : CostRelation M p) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Level using () renaming (_⊔_ to _⊔ˡ_; suc to lsuc)

open CommutativeMonoid M using (Carrier)
import Algebra.CostPinTower as PT
import Algebra.CostPSaturation as PS

open PT M R0 using (Tower; pin-step-req)

-- A distinguished class in the current relation: lower bound s0, upper cost u0.
record Dist {q} (R' : CostRelation M q) : Set (c ⊔ˡ q) where
  constructor dist
  field
    class : Carrier
    s0    : ℚ
    u0    : ℚ
    lb    : Saturation.LowerBound M R' class s0
    cu    : CostRelation.C R' class u0

-- Tail classes are stated in the relation after `pin-step-req` of the head.
data Dists (R' : CostRelation M (c ⊔ˡ p)) : Set (c ⊔ˡ ℓ ⊔ˡ lsuc (c ⊔ˡ p)) where
  []  : Dists R'
  _∷_ : (d : Dist R')
      → Dists (PS.PSat.saturationP M R' (Dist.lb d) (Dist.cu d))
      → Dists R'

pairs : ∀ {R'} → Dists R' → List (Carrier × ℚ)
pairs [] = []
pairs (d ∷ ds) = (Dist.class d , Dist.s0 d) ∷ pairs ds

-- A tower in which every pair of ds is required, and every old requirement remains.
record Several (R' : CostRelation M (c ⊔ˡ p)) (xs : List Carrier) (req : List (Carrier × ℚ))
               (ds : Dists R') : Set (c ⊔ˡ ℓ ⊔ˡ lsuc (c ⊔ˡ p)) where
  field
    rel   : CostRelation M (c ⊔ˡ p)
    cls   : List Carrier
    rq    : List (Carrier × ℚ)
    tower : Tower rel cls rq
    kept  : ∀ {z t} → (z , t) ∈ req → (z , t) ∈ rq
    added : ∀ {z t} → (z , t) ∈ pairs ds → (z , t) ∈ rq

-- Pin every class of ds.  The empty list leaves the tower unchanged.
pin-several : ∀ {R' xs req} → Tower R' xs req → (ds : Dists R') → Several R' xs req ds
pin-several {R'} {xs} {req} T [] = record
  { rel = R'
  ; cls = xs
  ; rq = req
  ; tower = T
  ; kept = λ m → m
  ; added = λ ()
  }
pin-several {R'} {xs} {req} T (d ∷ ds) = record
  { rel = Several.rel P
  ; cls = Several.cls P
  ; rq = Several.rq P
  ; tower = Several.tower P
  ; kept = λ m → Several.kept P (there m)
  ; added = add
  }
  where
    a : Carrier
    a = Dist.class d
    s0 : ℚ
    s0 = Dist.s0 d
    R1 : CostRelation M (c ⊔ˡ p)
    R1 = PS.PSat.saturationP M R' (Dist.lb d) (Dist.cu d)
    T1 : Tower R1 (a ∷ xs) ((a , s0) ∷ req)
    T1 = pin-step-req R' T (Dist.lb d) (Dist.cu d)
    P : Several R1 (a ∷ xs) ((a , s0) ∷ req) ds
    P = pin-several T1 ds
    add : ∀ {z t} → (z , t) ∈ pairs (d ∷ ds) → (z , t) ∈ Several.rq P
    add (here e) = Several.kept P (here e)
    add (there m) = Several.added P m

-- Each listed class is pinned at its supplied lower bound.
pinned-lower : ∀ {R' xs req} (T : Tower R' xs req) (ds : Dists R') {z t}
             → (z , t) ∈ pairs ds
             → Saturation.LowerBound M (Several.rel (pin-several T ds)) z t
             × Saturation.Pinned M (Several.rel (pin-several T ds)) z
pinned-lower T ds m =
  let S = pin-several T ds
  in Tower.lbs (Several.tower S) (Several.added S m)
   , Tower.reqpin (Several.tower S) (Several.added S m)

-- The first class may lie in a tower of level p.  Its `pin-step-req` is the
-- relation in which the remaining list is stated.
pin-several-from : ∀ {R' : CostRelation M p} {xs req}
                 → (T : Tower R' xs req)
                 → (d : Dist R')
                 → (ds : Dists (PS.PSat.saturationP M R' (Dist.lb d) (Dist.cu d)))
                 → Several (PS.PSat.saturationP M R' (Dist.lb d) (Dist.cu d))
                           (Dist.class d ∷ xs) ((Dist.class d , Dist.s0 d) ∷ req) ds
pin-several-from {R' = R'} T d ds =
  pin-several (pin-step-req R' T (Dist.lb d) (Dist.cu d)) ds

-- The head pair and every pair of the tail are pinned at the supplied bounds.
pinned-lower-from : ∀ {R' : CostRelation M p} {xs req}
                  → (T : Tower R' xs req)
                  → (d : Dist R')
                  → (ds : Dists (PS.PSat.saturationP M R' (Dist.lb d) (Dist.cu d)))
                  → ∀ {z t} → (z , t) ∈ ((Dist.class d , Dist.s0 d) ∷ pairs ds)
                  → let S = pin-several-from T d ds in
                    Saturation.LowerBound M (Several.rel S) z t
                  × Saturation.Pinned M (Several.rel S) z
pinned-lower-from T d ds (here e) =
  let S = pin-several-from T d ds
  in Tower.lbs (Several.tower S) (Several.kept S (here e))
   , Tower.reqpin (Several.tower S) (Several.kept S (here e))
pinned-lower-from T d ds (there m) =
  let S = pin-several-from T d ds
  in Tower.lbs (Several.tower S) (Several.added S m)
   , Tower.reqpin (Several.tower S) (Several.added S m)
