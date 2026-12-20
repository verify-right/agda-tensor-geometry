{-# OPTIONS --safe --without-K #-}
-- Reassociating a biadditive crossing count over a three-block sum of degree vectors, and the
-- induced reassociation of its Koszul sign.
--
-- `Arithmetic.SectorCrossings.crossings` is one concrete crossing count, defined by recursion on
-- a *list* of sectors; `crossings-++` is its additivity law under list concatenation. This module
-- proves the companion identity one level up: it does not recurse on any representation of a
-- degree vector at all, and instead takes biadditivity of an abstract crossing count `c` as two
-- hypotheses. Interpretation choice (the row names "natural bilinear crossing counts on three
-- equally sized degree vectors" without fixing their representation): we read "biadditive" as the
-- two defining equations of a ℕ-bilinear pairing,
--   c (k ⊕ l) m ≡ c k m + c l m         (biadditive in the first argument),
--   c k (l ⊕ m) ≡ c k l + c k m         (biadditive in the second argument),
-- for an arbitrary carrier `A` of degree vectors with a chosen addition `_⊕_` — e.g. `A = List ℕ`
-- with `c = crossings ∘ zip` and `_⊕_` pointwise sum, or the dot product of
-- `SectorParityExample`. The crossing-count identity below,
--   c(k,l) + c(k ⊕ l, m) ≡ c(l,m) + c(k, l ⊕ m),
-- then holds for *every* such `c`, by the two hypotheses alone plus commutativity and
-- associativity of ℕ-addition (`crossing-rearrange`); no further property of `c` or `_⊕_` is used.
-- Both sides expand to c(k,l) + c(k,m) + c(l,m) in some order. Applying `alt` and splitting each
-- side with `Arithmetic.FermionPascal.alt-+` turns this into the reassociation law for the signed
-- three-block product (`sign-reassociate`):
--   alt (c k l) * alt (c (k ⊕ l) m) ≡ alt (c l m) * alt (c k (l ⊕ m)).
-- Read k, l, m as the degree vectors of three consecutive blocks. The left side is the sign of
-- first merging blocks 1 and 2 and crossing them against block 3; the right side is the sign of
-- crossing block 1 against the merge of blocks 2 and 3. The law says these two ways of bracketing
-- a three-block crossing sign agree — the sign analogue of associativity of block concatenation.
--
-- Source: openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Arithmetic tensor geometry
--   (December 11, 2026), Appendix B.1 (the crossing sign of concatenated degree blocks, continued
--   from `Arithmetic.SectorCrossings`); the three-block reassociation is an elementary consequence
--   of the two-block law `crossings-++`/`sign-++` recorded here as a general fact about any
--   biadditive crossing count, not reproved for the list crossing count specifically.
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.SectorParity where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)

open import Probability.FactorialInversion using (alt)
open import Arithmetic.FermionPascal using (alt-+)

private
  -- x + (y + z) ≡ z + (x + y): the two expansions of c(k,l) + c(k,m) + c(l,m) agree up to
  -- reassociation and commutativity of ℕ-addition.
  rearrange : ∀ x y z → x + (y + z) ≡ z + (x + y)
  rearrange = solve-∀

-- The crossing-count identity for any biadditive `c`, independent of its definition. The two
-- hypotheses are the biadditivity laws, taken as arguments rather than hard-wired to one `c`.
crossing-rearrange :
  ∀ {A : Set} (_⊕_ : A → A → A) (c : A → A → ℕ) →
  (∀ k l m → c (k ⊕ l) m ≡ c k m + c l m) →
  (∀ k l m → c k (l ⊕ m) ≡ c k l + c k m) →
  ∀ k l m → c k l + c (k ⊕ l) m ≡ c l m + c k (l ⊕ m)
crossing-rearrange _⊕_ c c-biadditiveˡ c-biadditiveʳ k l m =
  trans (cong (c k l +_) (c-biadditiveˡ k l m))
        (trans (rearrange (c k l) (c k m) (c l m))
               (cong (c l m +_) (sym (c-biadditiveʳ k l m))))

-- The sign identity obtained by applying `alt` to `crossing-rearrange`.
crossing-rearrange-sign :
  ∀ {A : Set} (_⊕_ : A → A → A) (c : A → A → ℕ) →
  (∀ k l m → c (k ⊕ l) m ≡ c k m + c l m) →
  (∀ k l m → c k (l ⊕ m) ≡ c k l + c k m) →
  ∀ k l m → alt (c k l + c (k ⊕ l) m) ≡ alt (c l m + c k (l ⊕ m))
crossing-rearrange-sign _⊕_ c c-biadditiveˡ c-biadditiveʳ k l m =
  cong alt (crossing-rearrange _⊕_ c c-biadditiveˡ c-biadditiveʳ k l m)

-- Reassociation of the signed three-block product: merge-then-cross against block 3 agrees with
-- cross-against-block-1-then-merge, split via `alt-+` on each side.
sign-reassociate :
  ∀ {A : Set} (_⊕_ : A → A → A) (c : A → A → ℕ) →
  (∀ k l m → c (k ⊕ l) m ≡ c k m + c l m) →
  (∀ k l m → c k (l ⊕ m) ≡ c k l + c k m) →
  ∀ k l m → alt (c k l) ℤ.* alt (c (k ⊕ l) m) ≡ alt (c l m) ℤ.* alt (c k (l ⊕ m))
sign-reassociate _⊕_ c c-biadditiveˡ c-biadditiveʳ k l m =
  trans (sym (alt-+ (c k l) (c (k ⊕ l) m)))
        (trans (crossing-rearrange-sign _⊕_ c c-biadditiveˡ c-biadditiveʳ k l m)
               (alt-+ (c l m) (c k (l ⊕ m))))
