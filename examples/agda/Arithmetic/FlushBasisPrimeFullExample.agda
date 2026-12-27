{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.FlushBasisPrime.prime-flush-invertible` on the two-block fixture of `Arithmetic.FlushFixture`
-- over 𝔽₅ (d = 2, ranks 1 and 1, c₊ = 2 < 5). The hypotheses are discharged by the fixture and the conclusion is the
-- theorem's statement instantiated: no computation of the flush is run.
module Arithmetic.FlushBasisPrimeFullExample where

open import Data.Nat.Base using (s≤s; z≤n; _<_)
open import Data.Fin.Base using (zero; Fin)
open import Data.Product.Base using (proj₁)
import Data.Fin.Properties as FinP
open import Arithmetic.FlushFixture
import Arithmetic.FlushBasisPrime 3 prime5 as P5

c₊<5 : c₊B < 5
c₊<5 = s≤s (s≤s (s≤s z≤n))

-- U is invertible: the completed columns ds are independent, number d = 2, span 𝔽₅², and every Mᵢ v is in the
-- span of their images.
import Arithmetic.FinPrimeField 3 prime5 as FP
import Arithmetic.FlushBasis P5.𝔽 2 A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as FB
import Arithmetic.GreedyFlushSharp P5.𝔽 FB.V A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as GFS
-- `Factorization` does not depend on the greedy blocks `bf`, so Agda cannot infer them; they are the blocks of the run.
import Arithmetic.GreedyFlush P5.𝔽 FB.V A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as GFl
import Arithmetic.GreedyStepList P5.𝔽 FB.V FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as GS

σ = P5.prime-supply 2 A c₊<5 GS.ray

bf = λ j → proj₁ (GFl.columns B (GFS.uniform-scal B σ) 1 (λ _ → s≤s z≤n) j)

full-flush = P5.prime-flush-invertible 2 A B c₊<5 zero (λ _ → s≤s z≤n) M LM
  (factorization {bf})
