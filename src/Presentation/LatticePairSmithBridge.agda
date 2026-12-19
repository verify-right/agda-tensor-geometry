{-# OPTIONS --safe --without-K #-}
-- From the chain-ring Smith form to the relative position of a lattice pair over F₂[t]/(t³).
--
-- `Algebra.TruncatedPolynomialSmithExample` (agda-linear-algebra) computes the Smith form D of M = [[t, t²], [0, t]]
-- over R = F₂[t]/(t³). The valuation `v` reads each diagonal entry t^e as its exponent e (v 0 = 3, the
-- precision n). The exponent vector (v D₀₀, v D₁₁) = (1, 1) is the diagonal lattice of the column span of M,
-- and `Arithmetic.TruncatedLatticePair` gives the pair (R², M R²) the relative position (1, 1) and the Hodge
-- degree total − total = 2 = the length of R²/M R², the lengths of R/(t) twice.
-- Scope: the valuation is tabulated on the 8 elements; that D is Smith-equivalent to M is the content of
-- `Algebra.ChainSmith`, and the identification with module length is by the definition of `total`, not proved.
module Presentation.LatticePairSmithBridge where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin using (#_)
open import Data.Integer.Base using (+_; _-_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.TruncatedPolynomialSmithExample as T
open import Algebra.SmithShape T.R using (Result)
open import Algebra.ChainSmith T.R T.zero?ᴿ T.totalᴿ using (smith)
open import Lattice.ExponentVectors 0 using (total)
open import Arithmetic.TruncatedLatticePair using (rel; stotal; rel-total; hodge-bounded)

-- exponent of t in the element encoded as a₀ + 2a₁ + 4a₂ (3 for 0, the precision)
v : Fin 8 → ℕ
v x = tab x
  where
  tab : Fin 8 → ℕ
  tab zero = 3
  tab (suc zero) = 0
  tab (suc (suc zero)) = 1
  tab (suc (suc (suc zero))) = 0
  tab (suc (suc (suc (suc zero)))) = 2
  tab (suc (suc (suc (suc (suc zero))))) = 0
  tab (suc (suc (suc (suc (suc (suc zero)))))) = 1
  tab (suc (suc (suc (suc (suc (suc (suc zero))))))) = 0

-- exponent vector of the Smith diagonal and of the standard lattice
exps : Fin 2 → ℕ
exps i = v (Result.D (smith T.M) i i)

std : Fin 2 → ℕ
std _ = 0

exps-value : (exps zero ≡ 1) × (exps (suc zero) ≡ 1)
exps-value = refl , refl

degree : stotal {2} (rel {2} std exps) ≡ (+ total exps) - (+ total std)
degree = rel-total {2} std exps

length : total exps ≡ 2
length = refl
