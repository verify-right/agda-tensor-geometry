{-# OPTIONS --safe --without-K #-}
-- Computing `Arithmetic.SnakeCounting.layerStep` and `layers↔` on concrete elements.
--
-- Over p = 2, d = e = 2: ℤ/16 has the subgroup 4ℤ/16ℤ ≅ ℤ/4 (order 4) with quotient ℤ/4 (order 4). `remQuot`
-- writes N ∈ Fin (p ^ d * p ^ e) as (N div p^e, N mod p^e), so `layerStep`'s two factors (Fin (p ^ d), Fin (p ^ e))
-- hold the quotient digit first and the remainder digit second. For N = 6 and p^e = 4, 6 = 4·1 + 2, giving the pair
-- (1, 2). Both directions compute by `refl`.
--
-- A three-layer chain (1 ∷ 1 ∷ 1 ∷ []) splits ℤ/8 into three binary digits, most significant first: the element
-- 5 = 101₂ unpacks into (1, (0, (1, tt))).
module Arithmetic.SnakeCountingExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SnakeCounting using (layerStep; layers↔)

-- 6 = 4·1 + 2, as (quotient, remainder) = (1, 2) in Fin 4 × Fin 4.
to-example : Inverse.to (layerStep 2 2 2)
               (suc (suc (suc (suc (suc (suc zero))))))
           ≡ (suc zero , suc (suc zero))
to-example = refl

-- The inverse direction recovers 6.
from-example : Inverse.from (layerStep 2 2 2) (suc zero , suc (suc zero))
             ≡ suc (suc (suc (suc (suc (suc zero)))))
from-example = refl

-- The three-layer chain over p = 2: ℤ/8 = Fin (2 ^ (1+1+1)), element 5 = 101₂.
chain-example : Inverse.to (layers↔ 2 (1 ∷ 1 ∷ 1 ∷ []))
                  (suc (suc (suc (suc (suc zero)))))
              ≡ (suc zero , zero , suc zero , tt)
chain-example = refl
