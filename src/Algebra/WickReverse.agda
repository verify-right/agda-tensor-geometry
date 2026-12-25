{-# OPTIONS --safe --without-K #-}
-- Interchanging the two blocks of a Wick matching.
--
-- A partial matching of words l and r (`Algebra.Wick.Deletion.Matching`) has
-- residual ρ = u ++ v: the unmatched fields u of l, then the unmatched fields v
-- of r. `Split l r u v` records the two parts separately, so that the
-- interchange of the blocks
--
--   reverse : Split l r u v → Split r l v u
--
-- keeps all edges and swaps the roles of the two words. It is an involution
-- (`reverse-reverse`), preserves the number of edges (`edges-reverse`), and
-- forgets to a `Matching` with residual u ++ v (`forget`).
--
-- Source: Lean `Fermion.Matching.skipCol`, `pairAt`, `noCols`, `reverse`,
-- `reverse_skipCol`, `reverse_pairAt`, `reverse_reverse`, `edges`,
-- `edges_le`, `edges_reverse` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversal.lean`,
-- `WickReversalEquiv.lean`, `WickReversalSign.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversal.lean).
-- Differences: the Lean `Matching l r` is a nested sum over `Fin` indices with
-- computed `eraseIdx`, and the residual is computed (`leftRest`, `rightRest`).
-- Here the two residual parts are indices of `Split`, and a pair is a
-- relational deletion `Del`; `edges_le` becomes the equations
-- `length-left`, `length-right`.
module Algebra.WickReverse where

open import Algebra.Wick using (module Deletion)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

module Reverse {a} {α : Set a} where

  open Deletion {a} {α}

  -- A matching of l with r with unmatched fields u (of l) and v (of r).
  data Split : List α → List α → List α → List α → Set a where
    nil  : ∀ {r} → Split [] r [] r
    skip : ∀ {x l r u v} → Split l r u v → Split (x ∷ l) r (x ∷ u) v
    pair : ∀ {x y l r r' u v} → Del y r r' → Split l r' u v → Split (x ∷ l) r u v

  forget : ∀ {l r u v} → Split l r u v → Matching l r (u ++ v)
  forget nil        = nil
  forget (skip S)   = skip (forget S)
  forget (pair d S) = pair d (forget S)

  edges : ∀ {l r u v} → Split l r u v → ℕ
  edges nil        = 0
  edges (skip S)   = edges S
  edges (pair d S) = suc (edges S)

  length-left : ∀ {l r u v} (S : Split l r u v) → length l ≡ edges S + length u
  length-left nil        = P.refl
  length-left (skip S)   = P.trans (P.cong suc (length-left S)) (P.sym (+-suc (edges S) _))
  length-left (pair d S) = P.cong suc (length-left S)

  length-right : ∀ {l r u v} (S : Split l r u v) → length r ≡ edges S + length v
  length-right nil        = P.refl
  length-right (skip S)   = length-right S
  length-right (pair d S) = P.trans (length-del d) (P.cong suc (length-right S))

  ----------------------------------------------------------------------
  -- Building blocks of the interchange

  -- Leave a new first field of the right word unmatched.
  skipCol : ∀ x {l r u v} → Split l r u v → Split l (x ∷ r) u (x ∷ v)
  skipCol x nil        = nil
  skipCol x (skip S)   = skip (skipCol x S)
  skipCol x (pair d S) = pair (there d) (skipCol x S)

  -- Join the field y of the left word, deleted by d, to a new first field x
  -- of the right word.
  pairAt : ∀ x {y l r r' u v} → Del y r r' → Split r' l v u → Split r (x ∷ l) v u
  pairAt x here      S            = pair here S
  pairAt x (there d) (skip S)     = skip (pairAt x d S)
  pairAt x (there d) (pair e S)   = pair (there e) (pairAt x d S)

  -- The empty matching against the empty right word.
  noCols : ∀ r → Split r [] r []
  noCols []      = nil
  noCols (z ∷ r) = skip (noCols r)

  -- The same edges, with the two words exchanged.
  reverse : ∀ {l r u v} → Split l r u v → Split r l v u
  reverse nil             = noCols _
  reverse (skip {x} S)    = skipCol x (reverse S)
  reverse (pair {x} d S)  = pairAt x d (reverse S)

  ----------------------------------------------------------------------
  -- Reversing twice

  reverse-skipCol : ∀ x {l r u v} (S : Split l r u v) → reverse (skipCol x S) ≡ skip (reverse S)
  reverse-skipCol x nil        = P.refl
  reverse-skipCol x (skip {y} S)   = P.cong (skipCol y) (reverse-skipCol x S)
  reverse-skipCol x (pair {z} d S) = P.cong (pairAt z (there d)) (reverse-skipCol x S)

  reverse-pairAt : ∀ x {y l r r' u v} (d : Del y r r') (S : Split r' l v u) →
                   reverse (pairAt x d S) ≡ pair d (reverse S)
  reverse-pairAt x here      S          = P.refl
  reverse-pairAt x (there d) (skip {z} S)   =
    P.trans (P.cong (skipCol z) (reverse-pairAt x d S)) P.refl
  reverse-pairAt x (there d) (pair {z} e S) =
    P.trans (P.cong (pairAt z (there e)) (reverse-pairAt x d S)) P.refl

  reverse-noCols : ∀ r → reverse (noCols r) ≡ nil
  reverse-noCols []      = P.refl
  reverse-noCols (z ∷ r) = P.trans (P.cong (skipCol z) (reverse-noCols r)) P.refl

  reverse-reverse : ∀ {l r u v} (S : Split l r u v) → reverse (reverse S) ≡ S
  reverse-reverse (nil {r}) = reverse-noCols r
  reverse-reverse (skip {x} S)   =
    P.trans (reverse-skipCol x (reverse S)) (P.cong skip (reverse-reverse S))
  reverse-reverse (pair {x} d S) =
    P.trans (reverse-pairAt x d (reverse S)) (P.cong (pair d) (reverse-reverse S))

  ----------------------------------------------------------------------
  -- Edges are preserved

  edges-skipCol : ∀ x {l r u v} (S : Split l r u v) → edges (skipCol x S) ≡ edges S
  edges-skipCol x nil        = P.refl
  edges-skipCol x (skip S)   = edges-skipCol x S
  edges-skipCol x (pair d S) = P.cong suc (edges-skipCol x S)

  edges-pairAt : ∀ x {y l r r' u v} (d : Del y r r') (S : Split r' l v u) →
                 edges (pairAt x d S) ≡ suc (edges S)
  edges-pairAt x here      S          = P.refl
  edges-pairAt x (there d) (skip S)   = edges-pairAt x d S
  edges-pairAt x (there d) (pair e S) = P.cong suc (edges-pairAt x d S)

  edges-noCols : ∀ r → edges (noCols r) ≡ 0
  edges-noCols []      = P.refl
  edges-noCols (z ∷ r) = edges-noCols r

  edges-reverse : ∀ {l r u v} (S : Split l r u v) → edges (reverse S) ≡ edges S
  edges-reverse (nil {r}) = edges-noCols r
  edges-reverse (skip {x} S)   = P.trans (edges-skipCol x (reverse S)) (edges-reverse S)
  edges-reverse (pair {x} d S) = P.trans (edges-pairAt x d (reverse S)) (P.cong suc (edges-reverse S))
