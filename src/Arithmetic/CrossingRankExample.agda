{-# OPTIONS --safe --without-K #-}
-- A one-channel crossing over F₂: `flatten f` is the 4×4 "both-diagonal" matrix with entry 1 at
-- (combine i i, combine j j) and 0 elsewhere. `Arithmetic.CrossingRank.bound` gives rank ≤ 1
-- without computing the rank; `rank-is-one` checks the bound is tight here, by computation.
module Arithmetic.CrossingRankExample where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Ring.FiniteTable using (modular; laws?; ring)

F₂ : CommutativeRing 0ℓ 0ℓ
F₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing F₂ using (isCommutativeRing) renaming (_*_ to _⊗_; 1# to 𝟙; 0# to 𝟘)

inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse fz ¬z = ⊥-elim (¬z refl)
inverse (fs fz) _ = fs fz , refl

nontrivial : 𝟙 ≢ 𝟘
nontrivial ()

open import Arithmetic.Crossing (CommutativeRing.commutativeSemiring F₂) using (Cut; cut)
open import Arithmetic.CrossingRank isCommutativeRing inverse nontrivial using (flatten; channels; bound)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (module Solve)

-- One channel; both factors are the Kronecker delta on Fin 2.
delta : Fin 2 → Fin 2 → Fin 2
delta fz fz = 𝟙
delta fz (fs fz) = 𝟘
delta (fs fz) fz = 𝟘
delta (fs fz) (fs fz) = 𝟙

f : Cut 2 2 1
f = cut (λ i y _ → delta i y) (λ j z _ → delta j z)

rank≤channels : Solve.rank (flatten f) ≤ channels f
rank≤channels = bound f

rank-is-one : Solve.rank (flatten f) ≡ 1
rank-is-one = refl
