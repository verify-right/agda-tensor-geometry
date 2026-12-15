{-# OPTIONS --safe --without-K #-}
-- A Boolean checker for difunctionality, with its soundness, and worked examples.
--
-- Examples (rows × columns):
--   S3 = block matrix with two rectangles {0,1}×{0,1} and {2}×{2}: difunctional, n = 2.
--   EmptyR = the empty relation: difunctional, n = 0.
--   [[1,1],[1,0]] is NOT difunctional: (0,0),(1,0),(1,... ) — rows 0 and 1 share column 0 but have
--       different supports; the checker rejects it.
--   Two rectangles of different sizes, 1×1 and 2×2: supported rows 3, supported columns 3, 5 pairs,
--       n = 2, and |X₀||Y₀| = 9 ≠ n·|C| = 10, so the cardinality identity of the subgroup case
--       needs equal-size classes (a subgroup's classes are cosets of the same kernel).
module Relation.DifunctionalCheck where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false; _∧_; not; _∨_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Difunctional

allFin : ∀ {m} → (Fin m → Bool) → Bool
allFin {zero}  f = true
allFin {suc m} f = f fz ∧ allFin (λ y → f (fs y))

allFin-sound : ∀ {m} (f : Fin m → Bool) → allFin f ≡ true → ∀ y → f y ≡ true
allFin-sound {suc m} f h fz with f fz | h
... | true | _ = refl
allFin-sound {suc m} f h (fs y) with f fz | h
... | true | h′ = allFin-sound (λ y → f (fs y)) h′ y

imp : Bool → Bool → Bool
imp p q = not p ∨ q

imp-sound : ∀ {p q} → imp p q ≡ true → p ≡ true → q ≡ true
imp-sound {true}  {true}  _ _ = refl
imp-sound {true}  {false} ()
imp-sound {false} {_}     _ ()

and3 : ∀ {p q r} → p ≡ true → q ≡ true → r ≡ true → (p ∧ (q ∧ r)) ≡ true
and3 refl refl refl = refl

module _ {a b : ℕ} (R : Fin a → Fin b → Bool) where

  check : Bool
  check = allFin λ x → allFin λ x′ → allFin λ y → allFin λ y′ →
            imp (R x y ∧ (R x′ y ∧ R x′ y′)) (R x y′)

  check-sound : check ≡ true → Difunctional R
  check-sound h {x} {x′} {y} {y′} p q r =
    imp-sound (allFin-sound _ (allFin-sound _ (allFin-sound _ (allFin-sound _ h x) x′) y) y′) (and3 p q r)

------------------------------------------------------------------------
-- Examples

S3 : Fin 3 → Fin 3 → Bool
S3 fz fz = true
S3 fz (fs fz) = true
S3 (fs fz) fz = true
S3 (fs fz) (fs fz) = true
S3 (fs (fs fz)) (fs (fs fz)) = true
S3 _ _ = false

S3-difunctional : Difunctional S3
S3-difunctional = check-sound S3 refl

S3-classes : Classes S3
S3-classes = classes S3 S3-difunctional

-- Two classes.
S3-n : Classes.n S3-classes ≡ 2
S3-n = refl

-- Not difunctional: [[1,1],[1,0]].
Bad : Fin 2 → Fin 2 → Bool
Bad fz fz = true
Bad fz (fs fz) = true
Bad (fs fz) fz = true
Bad (fs fz) (fs fz) = false

Bad-rejected : check Bad ≡ false
Bad-rejected = refl

-- Different-size rectangles: 1×1 at (0,0) and 2×2 on {1,2}×{1,2}.
Uneven : Fin 3 → Fin 3 → Bool
Uneven fz fz = true
Uneven (fs fz) (fs fz) = true
Uneven (fs fz) (fs (fs fz)) = true
Uneven (fs (fs fz)) (fs fz) = true
Uneven (fs (fs fz)) (fs (fs fz)) = true
Uneven _ _ = false

Uneven-D : Difunctional Uneven
Uneven-D = check-sound Uneven refl

Uneven-n : Classes.n (classes Uneven Uneven-D) ≡ 2
Uneven-n = refl

EmptyR : Fin 3 → Fin 3 → Bool
EmptyR _ _ = false

-- The constant relation is difunctional for a trivial reason: no pair is related.
EmptyR-D : Difunctional {3} {3} EmptyR
EmptyR-D p _ _ = p

EmptyR-cl : Classes {3} {3} EmptyR
EmptyR-cl = classes {3} {3} EmptyR (λ {x} {x′} {y} {y′} → EmptyR-D {x} {x′} {y} {y′})

EmptyR-n : Classes.n EmptyR-cl ≡ 0
EmptyR-n = refl
