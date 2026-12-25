{-# OPTIONS --safe --without-K #-}
-- Modes beyond H cost more than H, so extra modes add no state of energy ≤ H:
--
--   `D-saturated` : H < n → D n H ≤ Dstar H        (Dstar H = D (H+1) H).
--
-- Together with Arithmetic.FermionModeMonotone this says D n H = Dstar H for n > H.
module Arithmetic.FermionModeSaturation where

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (weightFrom; energy; enumerate; complete; sound)
open import Arithmetic.FermionStateCount using (D; Unique-enumerate)
open import Arithmetic.FermionModeMonotone using (Dstar)
open import Arithmetic.ListCardinality using (length-⊆)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; m≤n⇒∃[o]m+o≡n; ≤-trans; ≤-reflexive; <⇒≱; +-assoc; +-suc; +-identityʳ; <-≤-trans; n≤1+n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; _×_)
open import Data.List.Base using (map; length)
open import Data.List.Properties using (length-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate; take; drop)
open import Data.Vec.Properties using (take++drop≡id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)

private
  wf-++ : ∀ p {a b} (x : State a) (y : State b) → weightFrom p (x ++ y) ≡ weightFrom p x + weightFrom (p + a) y
  wf-++ p {zero}  []          y = cong (λ q → weightFrom q y) (sym (+-identityʳ p))
  wf-++ p {suc a} (false ∷ x) y = trans (wf-++ (suc p) x y) (cong (λ q → weightFrom (suc p) x + weightFrom q y) (sym (+-suc p a)))
  wf-++ p {suc a} (true ∷ x)  y = trans (cong ((2 * p + 1) +_) (wf-++ (suc p) x y))
    (trans (sym (+-assoc (2 * p + 1) (weightFrom (suc p) x) _))
      (cong (λ q → (2 * p + 1) + weightFrom (suc p) x + weightFrom q y) (sym (+-suc p a))))

  a≤2a+1 : ∀ a → a ≤ 2 * a + 1
  a≤2a+1 a = ≤-trans (m≤m+n a (a + 1)) (≤-reflexive (e a))
    where e : ∀ a → a + (a + 1) ≡ 2 * a + 1
          e = solve-∀

  -- from mode H+1 on, every occupied mode costs more than H
  all-false : ∀ {b} a H (z : State b) → H < a → weightFrom a z ≤ H → z ≡ replicate b false
  all-false a H []          _   _ = refl
  all-false a H (false ∷ z) H<a w = cong (false ∷_) (all-false (suc a) H z (≤-trans H<a (n≤1+n a)) w)
  all-false a H (true ∷ z)  H<a w =
    ⊥-elim (<⇒≱ (<-≤-trans H<a (≤-trans (a≤2a+1 a) (m≤m+n _ (weightFrom (suc a) z)))) w)

  pad : ∀ {a} b → State a → State (a + b)
  pad b x = x ++ replicate b false

  -- a state of energy ≤ H on (H+1)+b modes is a padded state on H+1 modes
  padded : ∀ H b (z : State (suc H + b)) → energy z ≤ H →
    z ≡ pad b (take (suc H) z) × (energy (take (suc H) z) ≤ H)
  padded H b z e =
    trans (sym (take++drop≡id (suc H) z)) (cong (take (suc H) z ++_) (all-false (suc H) H (drop (suc H) z) (s≤s (≤-reflexive refl)) w2))
    , ≤-trans (m≤m+n _ _) (≤-trans (≤-reflexive (sym split)) e)
    where
    split : energy z ≡ energy (take (suc H) z) + weightFrom (0 + suc H) (drop (suc H) z)
    split = trans (cong energy (sym (take++drop≡id (suc H) z))) (wf-++ 0 (take (suc H) z) (drop (suc H) z))
    w2 : weightFrom (suc H) (drop (suc H) z) ≤ H
    w2 = ≤-trans (m≤n+m _ _) (≤-trans (≤-reflexive (sym split)) e)

D-padded : ∀ H b → D (suc H + b) H ≤ D (suc H) H
D-padded H b =
  subst (D (suc H + b) H ≤_) (length-map (pad b) (enumerate {suc H} H))
    (length-⊆ (Unique-enumerate (suc H + b) H) sub)
  where
  sub : ∀ {z} → z ∈ enumerate {suc H + b} H → z ∈ map (pad b) (enumerate {suc H} H)
  sub {z} z∈ with padded H b z (sound {suc H + b} H z z∈)
  ... | eq , e = subst (_∈ map (pad b) (enumerate {suc H} H)) (sym eq)
                   (∈-map⁺ (pad b) (complete {suc H} H (take (suc H) z) e))

D-saturated : ∀ {n H} → suc H ≤ n → D n H ≤ Dstar H
D-saturated {n} {H} h with m≤n⇒∃[o]m+o≡n h
... | b , refl = D-padded H b
