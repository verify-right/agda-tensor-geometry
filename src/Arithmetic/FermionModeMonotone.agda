{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionModeMonotone where

-- The state count is monotone in the number of modes:
--
--   `D-mono-n` : m ≤ n → D m H ≤ D n H.
--
-- A state on m modes is padded by n−m empty modes: padding is injective
-- and preserves energy (an empty mode costs nothing), so it embeds the
-- states of energy ≤ H on m modes into those on n modes.
--
-- `Dstar H = D (suc H) H` counts the states of energy ≤ H on H+1 modes; it
-- is monotone in H.  Statements about `Dstar` follow from statements at any
-- larger mode count and need no mode count themselves
-- (Arithmetic.FermionDstar).

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (weightFrom; energy; enumerate; complete; sound)
open import Arithmetic.FermionStateCount using (D; D-mono; Unique-enumerate)
open import Arithmetic.ListCardinality using (length-inj)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n; ≤-trans)
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; []; _++_; replicate)
open import Data.Vec.Properties using (++-injectiveˡ)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)

private
  weight-replicate : ∀ e p → weightFrom p (replicate e false) ≡ 0
  weight-replicate zero    p = refl
  weight-replicate (suc e) p = weight-replicate e (suc p)

  weight-pad : ∀ {m} e p (x : State m) → weightFrom p (x ++ replicate e false) ≡ weightFrom p x
  weight-pad e p []            = weight-replicate e p
  weight-pad e p (false ∷ x) = weight-pad e (suc p) x
  weight-pad e p (true ∷ x)  = cong ((2 * p + 1) +_) (weight-pad e (suc p) x)

  pad : ∀ {m} e → State m → State (m + e)
  pad e x = x ++ replicate e false

  D-pad : ∀ m e H → D m H ≤ D (m + e) H
  D-pad m e H = length-inj {f = pad e} (λ {x} {y} eq → ++-injectiveˡ x y eq)
    (Unique-enumerate m H) sub
    where
    sub : ∀ {z} → z ∈ enumerate {m} H → pad e z ∈ enumerate {m + e} H
    sub {z} z∈ = complete {m + e} H (pad e z)
      (subst (_≤ H) (sym (weight-pad e 0 z)) (sound {m} H z z∈))

-- More modes never lose states.
D-mono-n : ∀ {m n} H → m ≤ n → D m H ≤ D n H
D-mono-n {m} H m≤n with m≤n⇒∃[o]m+o≡n m≤n
... | e , refl = D-pad m e H

-- States of energy ≤ H on H+1 modes: independent of any choice of mode count.
Dstar : ℕ → ℕ
Dstar H = D (suc H) H

Dstar-mono : ∀ {H H'} → H ≤ H' → Dstar H ≤ Dstar H'
Dstar-mono {H} {H'} h = ≤-trans (D-mono (suc H) h) (D-mono-n H' (s≤s' h))
  where
  s≤s' : H ≤ H' → suc H ≤ suc H'
  s≤s' = Data.Nat.Base.s≤s
