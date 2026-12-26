{-# OPTIONS --safe --without-K #-}
-- Functionals that are monotone under restriction do not see the order of the factors,
-- and bound a product by the bounds of its blocks.
--
-- Setting (see `Tensor.FactorPermutation`).  `G : Item → ℕ` is a functional on tensors
-- with n legs, written multiplicatively (values like ranks).  The record `Functional`
-- states the hypotheses as fields:
--   * monotone   x ≥ᴵ y  ⇒  G y ≤ G x          (G does not increase under restriction);
--   * G-mul      G (x ⊗ᴵ y) ≤ G x * G y         (submultiplicativity under Kronecker product);
--   * G-unit     G 𝟏 ≤ 1.
-- Compare `Tensor.AdmissibleFunctional`: `mul` and `unit-F` are its axioms (ii) and
-- normalisation.  That interface is graded by n-th powers of one fixed space and has no
-- notion of restriction between tensors of different shapes, so it does not supply
-- `monotone`; here the functional lives on the concrete tensors of `Tensor.Finite`.
-- No instance of `Functional` is constructed here.
--
-- Results.
--  * `G-↭`          xs ↭ ys  ⇒  G (prod xs) ≡ G (prod ys): reordering the factors does
--                   not change G.
--  * `G-term-perm`  for a word w : Fin n → Fin m and a permutation σ of the positions,
--                   G (S_{w₁}⊗…⊗S_{wₙ}) ≡ G (S_{σw₁}⊗…⊗S_{σwₙ}).
--  * `G-++`         G (prod (xs ++ ys)) ≤ G (prod xs) * G (prod ys).
--  * `block-bound`  if xs ↭ blk bs, i.e. the factors can be sorted into blocks
--                   x^{⊗k₁} ⊗ … , then G (prod xs) ≤ ∏ G (x_i^{⊗kᵢ}).
--  * `term-block-bound`  the same for the term of a word.
-- Not proved: that every word is a permutation of a block form (the sorting
-- permutation).  It is the hypothesis `sorted` of `term-block-bound`.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _*_)
import Level
import Data.Fin.Base as Fin
module Tensor.FactorPermutationBound {c ℓ} (R : CommutativeSemiring c ℓ) (n : ℕ) where

open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-antisym; *-mono-≤; ≤-reflexive)
open import Data.Fin.Base using (Fin; punchIn)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_; remove; insert-remove; insert-punchIn)
open import Data.List.Base using (List; []; _∷_; _++_; tabulate; replicate; foldr)
open import Data.List.Properties using (tabulate-cong)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-sym)
open import Data.Product.Base using (_×_; _,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong; subst)
import Relation.Binary.PropositionalEquality as ≡
open import Tensor.FactorPermutation R n

------------------------------------------------------------------------
-- A permutation of the positions of a tabulated list is a ↭ (generic in the entries)

private
  ↭-punchIn : ∀ {a} {A : Set a} {k} (f : Fin (suc k) → A) (j : Fin (suc k)) →
    tabulate f ↭ f j ∷ tabulate (f ∘ punchIn j)
  ↭-punchIn f Fin.zero = refl
  ↭-punchIn {k = suc k} f (Fin.suc j) =
    trans (prep (f Fin.zero) (↭-punchIn (f ∘ Fin.suc) j)) (swap (f Fin.zero) (f (Fin.suc j)) refl)

↭-bijection : ∀ {a} {A : Set a} {k} (f : Fin k → A) (σ : Permutation′ k) →
  tabulate f ↭ tabulate (f ∘ (σ ⟨$⟩ʳ_))
↭-bijection {k = zero} f σ = refl
↭-bijection {k = suc k} f σ = trans (↭-punchIn f j)
  (subst (f j ∷ tabulate (f ∘ punchIn j) ↭_) eq (prep (f j) (↭-bijection (f ∘ punchIn j) σ′)))
  where
    j = σ ⟨$⟩ʳ Fin.zero
    σ′ = remove Fin.zero σ
    tail : ∀ i → f (punchIn j (σ′ ⟨$⟩ʳ i)) ≡ f (σ ⟨$⟩ʳ Fin.suc i)
    tail i = cong f (sym (≡.trans (sym (insert-remove Fin.zero σ (Fin.suc i))) (insert-punchIn Fin.zero j σ′ i)))
    eq : f j ∷ tabulate (f ∘ punchIn j ∘ (σ′ ⟨$⟩ʳ_)) ≡ tabulate (f ∘ (σ ⟨$⟩ʳ_))
    eq = cong (f j ∷_) (tabulate-cong tail)

------------------------------------------------------------------------
-- Functionals monotone under restriction

record Functional : Set (c Level.⊔ ℓ) where
  field
    G        : Item → ℕ
    monotone : ∀ {x y} → x ≥ᴵ y → G y ≤ G x
    G-mul    : ∀ x y → G (x ⊗ᴵ y) ≤ G x * G y
    G-unit   : G unitᴵ ≤ 1

module _ (Φ : Functional) where
  open Functional Φ

  -- Reordering the factors does not change G.
  G-↭ : ∀ {xs ys} → xs ↭ ys → G (prod xs) ≡ G (prod ys)
  G-↭ p = ≤-antisym (monotone (prod-↭ (↭-sym p))) (monotone (prod-↭ p))

  -- The term of a word w with letters in the summands S.
  term : ∀ {m k} → (Fin m → Item) → (Fin k → Fin m) → Item
  term S w = prod (tabulate (S ∘ w))

  -- Permuting the positions of a word does not change G of its term.
  G-term-perm : ∀ {m k} (S : Fin m → Item) (w : Fin k → Fin m) (σ : Permutation′ k) →
    G (term S w) ≡ G (term S (w ∘ (σ ⟨$⟩ʳ_)))
  G-term-perm S w σ = G-↭ (↭-bijection (S ∘ w) σ)

  -- Submultiplicativity for concatenation.
  G-++ : ∀ xs ys → G (prod (xs ++ ys)) ≤ G (prod xs) * G (prod ys)
  G-++ xs ys = ≤-trans (monotone (prod-++ xs ys)) (G-mul (prod xs) (prod ys))

  -- Block forms: a list of (multiplicity, factor) pairs, x^{⊗k₁} ⊗ x₂^{⊗k₂} ⊗ …
  blk : List (ℕ × Item) → List Item
  blk []             = []
  blk ((k , x) ∷ bs) = replicate k x ++ blk bs

  -- The product of the bounds of the blocks.
  blocks : List (ℕ × Item) → ℕ
  blocks []             = 1
  blocks ((k , x) ∷ bs) = G (prod (replicate k x)) * blocks bs

  blk-bound : ∀ bs → G (prod (blk bs)) ≤ blocks bs
  blk-bound []             = G-unit
  blk-bound ((k , x) ∷ bs) =
    ≤-trans (G-++ (replicate k x) (blk bs)) (*-mono-≤ (≤-refl {G (prod (replicate k x))}) (blk-bound bs))

  -- Sorting the factors into blocks gives the product bound.
  block-bound : ∀ {xs bs} → xs ↭ blk bs → G (prod xs) ≤ blocks bs
  block-bound {bs = bs} p = ≤-trans (≤-reflexive (G-↭ p)) (blk-bound bs)

  -- The same for the term of a word, given a sorting permutation.
  term-block-bound : ∀ {m k} (S : Fin m → Item) (w : Fin k → Fin m) {bs} →
    (sorted : tabulate (S ∘ w) ↭ blk bs) → G (term S w) ≤ blocks bs
  term-block-bound S w {bs} = block-bound {bs = bs}
