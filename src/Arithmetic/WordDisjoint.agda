{-# OPTIONS --safe --without-K #-}
-- The images of emb w and emb w' on one leg are disjoint: w ≢ w' implies
-- emb w x ≢ emb w' x' for every block index. Corollary of emb-word,
-- wordLeg n (emb w x) ≡ w. Equal images would be equal words.
--
-- Source. The binomial decomposition (S ⊕ T)^{⊗n} = ⊕_k ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}
-- is standard in Strassen's theory (V. Strassen, The asymptotic spectrum of tensors,
-- J. Reine Angew. Math. 384 (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102;
-- Christandl, Vrana, Zuiddam, "Universal points in the asymptotic spectrum of tensors",
-- J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851). Elementary
-- corollary of Arithmetic.GroupedWordProjection.emb-word, not a new formal port.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordDisjoint {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Arithmetic.GroupedWordProjection R using (emb; wordLeg; emb-word)

disjoint : ∀ {d e n} {w w' : Vec Bool n} {x x'} → w ≢ w' → emb {d} {e} w x ≢ emb {d} {e} w' x'
disjoint {n = n} {w} {w'} {x} {x'} ne eq =
  ne (P.trans (P.sym (emb-word w x)) (P.trans (P.cong (wordLeg n) eq) (emb-word w' x')))
