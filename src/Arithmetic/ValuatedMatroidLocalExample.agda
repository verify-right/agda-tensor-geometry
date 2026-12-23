{-# OPTIONS --safe --without-K #-}
-- Local optimality on U_{1,3} with weights (5, 2, 7): the singleton {1} is locally optimal under the
-- two exchanges {1} → {0}, {1} → {2}, hence globally optimal among all singletons.
module Arithmetic.ValuatedMatroidLocalExample where

open import Data.Nat.Base as ℕ using (z≤n; s≤s)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (true; false)
open import Data.Integer.Base as ℤ using (ℤ; +≤+)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Arithmetic.ValuatedMatroidLocal
open import Arithmetic.ValuatedMatroidWeights
open import Arithmetic.ValuatedMatroidUniform

weights : Fin 3 → ℤ
weights fz = ℤ.+ 5
weights (fs fz) = ℤ.+ 2
weights (fs (fs fz)) = ℤ.+ 7

-- Objective 0·v + wt on U_{1,3}.
X : Exchange Singleton (λ B → ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 B weights)
X = weighted uniform 0 weights

best : Subset 3
best = ind (fs fz)

local-best : Local X best
local-best i j Bi Bj bB = go (ind-true {k = i} {a = fs fz} Bi) j Bj
  where
  go : i ≡ fs fz → ∀ j → best j ≡ false →
    ℤ._≤_ (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 best weights) (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 (swap best i j) weights)
  go refl fz Bj = +≤+ (s≤s (s≤s z≤n))
  go refl (fs fz) ()
  go refl (fs (fs fz)) Bj = +≤+ (s≤s (s≤s z≤n))

-- No singleton is lighter than {1}.
global-best : ∀ C → Singleton C → ℤ._≤_ (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 best weights) (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 C weights)
global-best C bC = local⇒global′ X best C ((fs fz) , λ k → refl) local-best bC
