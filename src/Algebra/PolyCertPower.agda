{-# OPTIONS --safe --without-K #-}
-- Powers and monomial evaluations are nonnegative of value 1.
--
-- The variables are the coordinates of a point ρ, indexed by Fin n through
-- Vec.lookup.  `pow x 0` is 1#.  natCast sends 1 to 1# + 0#, which equals 1#
-- by the right unit of addition, so that power is the natural constant 1.
-- A later power is the product of the same variable with the preceding power.
-- The variable and that power are each Nn of value 1, and 1 · 1 = 1 in ℕ, so
-- the value stays 1.  A monomial is the product of one such power per
-- coordinate, and the empty product is 1#, so the monomial is Nn of value 1.
-- `tele` places the monomial minus nat 1 in the cone when every coordinate
-- minus 1 is a row.
module Algebra.PolyCertPower where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolyCertCone using (Cone; Nn; nn-add; nn-mul; nn-nat; nn-resp; nn-var; tele)
open import Algebra.PolyCertSyntax using (Mon; monEv)
open import Algebra.StrassenPreorder using (natCast; pow)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)

module _ {c ℓ} (K : CommutativeRing c ℓ) where
  open CommutativeRing K

  private
    -- A coordinate of the tail is a coordinate of the longer point, via suc.
    lift-suc : ∀ {n a} {y : Carrier} {ys : Vec Carrier n} {D} →
               Nn K (Vec.lookup ys) D a →
               Nn K (Vec.lookup (y ∷ ys)) D a
    lift-suc (nn-nat k) = nn-nat k
    lift-suc (nn-var i) = nn-var (fsuc i)
    lift-suc (nn-add p q) = nn-add (lift-suc p) (lift-suc q)
    lift-suc (nn-mul p q) = nn-mul (lift-suc p) (lift-suc q)
    lift-suc (nn-resp e p) = nn-resp e (lift-suc p)

  -- pow (ρ i) k is Nn of value 1.
  pow-nn : ∀ {n} (ρ : Vec Carrier n) (i : Fin n) (k : ℕ) →
           Nn K (Vec.lookup ρ) (pow commutativeSemiring (Vec.lookup ρ i) k) 1
  pow-nn ρ i zero = nn-resp (+-identityʳ 1#) (nn-nat 1)
  pow-nn ρ i (suc k) = nn-mul (nn-var i) (pow-nn ρ i k)

  -- monEv e ρ is Nn of value 1.
  mon-nn : ∀ {n} (e : Mon n) (ρ : Vec Carrier n) →
           Nn K (Vec.lookup ρ) (monEv commutativeSemiring e ρ) 1
  mon-nn [] [] = nn-resp (+-identityʳ 1#) (nn-nat 1)
  mon-nn (k ∷ e) (y ∷ ρ) =
    nn-mul (pow-nn (y ∷ ρ) fzero k) (lift-suc (mon-nn e ρ))

  -- Subtract nat 1 by the telescope.  The Nn value is already 1.
  mon-gap : ∀ {n Γ} (e : Mon n) (ρ : Vec Carrier n) →
            (∀ i → Cone K (Vec.lookup ρ) Γ (Vec.lookup ρ i - 1#)) →
            Cone K (Vec.lookup ρ) Γ
              (monEv commutativeSemiring e ρ - natCast commutativeSemiring 1)
  mon-gap e ρ low = tele K (Vec.lookup ρ) low (mon-nn e ρ)
