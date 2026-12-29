{-# OPTIONS --safe --without-K #-}
-- One variable.  If x − 1# lies in the cone, then so does pow x k − nat 1.
--
-- The index is Fin 1 and the variable map is Vec.lookup (x ∷ []).  `pow-nn`
-- says that this power is Nn of value 1, and `PolyCertCone.tele` subtracts
-- nat 1.  The only index is fzero, where the lookup is x.  A length-1 monomial
-- evaluation is that power times the empty product 1#, so the power itself is
-- the direct call.
module Algebra.PolyCertPowerOne where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolyCertCone using (Cone; tele)
open import Algebra.PolyCertPower using (pow-nn)
open import Algebra.StrassenPreorder using (natCast; pow)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)

module _ {c ℓ} (K : CommutativeRing c ℓ) (x : CommutativeRing.Carrier K) where
  open CommutativeRing K

  private
    ρ : Vec Carrier 1
    ρ = x ∷ []
    xv : Fin 1 → Carrier
    xv = Vec.lookup ρ
    nat = natCast commutativeSemiring

  -- pow x k − nat 1 lies in the cone whenever x − 1# does.
  one-gap : ∀ {Γ} → Cone K xv Γ (x - 1#) →
            ∀ k → Cone K xv Γ (pow commutativeSemiring x k - nat 1)
  one-gap {Γ} hyp k = tele K xv low (pow-nn K ρ fzero k)
    where
      low : ∀ i → Cone K xv Γ (xv i - 1#)
      low fzero = hyp
      low (fsuc ())
