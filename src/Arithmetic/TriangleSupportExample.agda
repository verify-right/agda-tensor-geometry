{-# OPTIONS --safe --without-K #-}
-- The corner tests on two small step sets.
--
-- B₁₂ = {1, 2} is progression-free. The progression (1, 3, 5), with start 1
-- and step 2, survives, and each of its three pairs determines it. The
-- triple (1, 2, 4) passes both step tests but fails the half-gap test.
--
-- B₁₂₃ = {1, 2, 3} contains the progression 1, 2, 3. The triple (1, 2, 5)
-- passes all three tests with steps 1, 3 and half gap 2, yet is not a
-- progression. For each pair there are two surviving triples through it.
module Arithmetic.TriangleSupportExample where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Arithmetic.TriangleSupport

------------------------------------------------------------------------
-- A progression-free step set

data B₁₂ : ℕ → Set where
  one : B₁₂ 1
  two : B₁₂ 2

progression-free : ProgressionFree B₁₂
progression-free one one one _ = refl , refl
progression-free two two two _ = refl , refl
progression-free one one two ()
progression-free one two one ()
progression-free one two two ()
progression-free two one one ()
progression-free two one two ()
progression-free two two one ()

-- Start 1, step 2.
start-one-step-two : Survives B₁₂ 1 3 5
start-one-step-two = survivor 1 two

-- Each pair of (1, 3, 5) determines the third label.
from-first : ∀ {k} → Survives B₁₂ 1 3 k → k ≡ 5
from-first s = survivor-first progression-free s start-one-step-two

from-second : ∀ {i} → Survives B₁₂ i 3 5 → i ≡ 1
from-second s = survivor-second progression-free s start-one-step-two

from-outer : ∀ {j} → Survives B₁₂ 1 j 5 → j ≡ 3
from-outer s = survivor-outer progression-free s start-one-step-two

-- Steps 1 and 2 pass, but 4 - 1 = 3 is odd, so the half-gap test rejects.
half-gap-rejects : ¬ Survives B₁₂ 1 2 4
half-gap-rejects (_ , _ , (_ , one , ()))
half-gap-rejects (_ , _ , (_ , two , ()))

------------------------------------------------------------------------
-- Dropping the hypothesis

data B₁₂₃ : ℕ → Set where
  one   : B₁₂₃ 1
  two   : B₁₂₃ 2
  three : B₁₂₃ 3

-- Steps 1, 3 and half gap 2 pass all three tests.
unequal-steps : Survives B₁₂₃ 1 2 5
unequal-steps = (1 , one , refl) , (3 , three , refl) , (2 , two , refl)

not-progression : ¬ Progression B₁₂₃ 1 2 5
not-progression (_ , one   , _  , ())
not-progression (_ , two   , () , _)
not-progression (_ , three , () , _)

-- The contrapositive of `survives⇒progression`.
not-progression-free : ¬ ProgressionFree B₁₂₃
not-progression-free pf = not-progression (survives⇒progression pf unequal-steps)

-- Two surviving triples through each pair.
first-ambiguous : Survives B₁₂₃ 1 2 3 × Survives B₁₂₃ 1 2 5
first-ambiguous = survivor 1 one , unequal-steps

second-ambiguous : Survives B₁₂₃ 3 4 5 × Survives B₁₂₃ 1 4 5
second-ambiguous = survivor 3 one , ((3 , three , refl) , (1 , one , refl) , (2 , two , refl))

outer-ambiguous : Survives B₁₂₃ 1 3 5 × Survives B₁₂₃ 1 2 5
outer-ambiguous = survivor 1 two , unequal-steps
