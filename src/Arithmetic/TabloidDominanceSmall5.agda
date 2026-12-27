{-# OPTIONS --safe --without-K #-}

-- `KeyLemma` (James Lemma 8.3, Arithmetic.TabloidDominance) for the shapes (3,2) and
-- (2,2,1) on five entries, by the exhaustive decision of
-- Arithmetic.TabloidDominanceSmall.  Checking takes about nine minutes (3125 functions
-- per column-standard filling), so these shapes are kept apart.

module Arithmetic.TabloidDominanceSmall5 where

open import Arithmetic.TabloidDominance
open import Arithmetic.TabloidDominanceSmall using (module Check)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc; zero)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary.Decidable using (toWitness)

private
  a0 a1 : ∀ {k} → Fin (suc (suc k))
  a0 = zero
  a1 = suc zero
  a2 : ∀ {k} → Fin (suc (suc (suc k)))
  a2 = suc (suc zero)

rows32 : Vec (Fin 2) 5
rows32 = a0 ∷ a0 ∷ a0 ∷ a1 ∷ a1 ∷ []
cols32 : Vec ℕ 5
cols32 = 0 ∷ 1 ∷ 2 ∷ 0 ∷ 1 ∷ []

shape-32 : Check.Shape rows32 cols32
shape-32 = toWitness {a? = Check.decide rows32 cols32} tt

rows221 : Vec (Fin 3) 5
rows221 = a0 ∷ a0 ∷ a1 ∷ a1 ∷ a2 ∷ []
cols221 : Vec ℕ 5
cols221 = 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []

shape-221 : Check.Shape rows221 cols221
shape-221 = toWitness {a? = Check.decide rows221 cols221} tt
