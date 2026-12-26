{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SpechtStandard and Arithmetic.SpechtLeading, shapes (2,3) and (3,2).
--
-- Shape (a,k) has a rows and k columns; d = a·k = 6 entries, words of length 6 over Fin a (64 resp. 729 words).
-- Both shapes have f = 5 standard tableaux (hook length formula). A tableau is given by the entry
-- in each box, boxes numbered column by column (box c r has number c·a + r). For every standard tableau t:
--   * v_t, tabulated over all words, has lex-least word ρ_t, with coefficient +1 (`S-Lex`, `v-pivot`);
--   * the lex ranks of the five words ρ_t are pairwise different and, listed in increasing order, are the
--     ranks stated in `ranks-23` and `ranks-32` (`rho-injective`, `Sorted`).
-- Each statement is checked by `refl` on this finite instance. It does not prove the general theorems.
module Arithmetic.SpechtStandardExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (all?; _≟_)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; toList; lookup; map)
open import Data.List.Base using (List; []; _∷_; mapMaybe; head)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using () renaming (_≟_ to _≟ℤ_)
open import Relation.Nullary.Decidable using (does; True; toWitness)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Perm; wenum; wix)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector

-- The entry n as an element of Fin (suc m) (truncated: callers pass n ≤ m).
fin : ∀ m → ℕ → Fin (suc m)
fin zero _ = zero
fin (suc m) zero = zero
fin (suc m) (suc n) = suc (fin m n)

-- A permutation of Fin (suc m) from the vector of entries p and its inverse q; the laws are decided.
mkPerm : ∀ {m} (p q : Vec ℕ (suc m)) →
  True (all? (λ i → lookup (map (fin m) q) (lookup (map (fin m) p) i) ≟ i)) →
  True (all? (λ i → lookup (map (fin m) p) (lookup (map (fin m) q) i) ≟ i)) → Perm (suc m)
mkPerm {m} p q e₁ e₂ = record
  { π = lookup (map (fin m) p) ; π⁻¹ = lookup (map (fin m) q) ; π⁻¹π = toWitness e₁ ; ππ⁻¹ = toWitness e₂ }

module Check (a k : ℕ) where
  private d = size (rect a k)

  -- The nonzero coefficients of v_t as pairs (index of the word in lex order, coefficient).
  nonzeros : Perm d → List (ℕ × ℤ)
  nonzeros t = mapMaybe (λ x → x) (toList (tabulate (λ l →
    let c = v a k t (wenum d l) in if does (c ≟ℤ + 0) then nothing else just (toℕ l , c))))

  -- The lex-least word of v_t has index wix ρ_t and coefficient +1.
  LexLeast : Perm d → Set
  LexLeast t = head (nonzeros t) ≡ just (toℕ (wix (rho a k t)) , + 1)

  ranks : List (Perm d) → List ℕ
  ranks [] = []
  ranks (t ∷ ts) = toℕ (wix (rho a k t)) ∷ ranks ts

open Check

-- t0: entries by box [0, 1, 2, 3, 4, 5], word ρ = [0, 1, 0, 1, 0, 1]
t23-0 : Perm 6
t23-0 = mkPerm (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
  (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) _ _

least-23-0 : LexLeast 2 3 t23-0
least-23-0 = refl

-- t1: entries by box [0, 1, 2, 4, 3, 5], word ρ = [0, 1, 0, 0, 1, 1]
t23-1 : Perm 6
t23-1 = mkPerm (0 ∷ 1 ∷ 2 ∷ 4 ∷ 3 ∷ 5 ∷ [])
  (0 ∷ 1 ∷ 2 ∷ 4 ∷ 3 ∷ 5 ∷ []) _ _

least-23-1 : LexLeast 2 3 t23-1
least-23-1 = refl

-- t2: entries by box [0, 2, 1, 3, 4, 5], word ρ = [0, 0, 1, 1, 0, 1]
t23-2 : Perm 6
t23-2 = mkPerm (0 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 5 ∷ [])
  (0 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ 5 ∷ []) _ _

least-23-2 : LexLeast 2 3 t23-2
least-23-2 = refl

-- t3: entries by box [0, 2, 1, 4, 3, 5], word ρ = [0, 0, 1, 0, 1, 1]
t23-3 : Perm 6
t23-3 = mkPerm (0 ∷ 2 ∷ 1 ∷ 4 ∷ 3 ∷ 5 ∷ [])
  (0 ∷ 2 ∷ 1 ∷ 4 ∷ 3 ∷ 5 ∷ []) _ _

least-23-3 : LexLeast 2 3 t23-3
least-23-3 = refl

-- t4: entries by box [0, 3, 1, 4, 2, 5], word ρ = [0, 0, 0, 1, 1, 1]
t23-4 : Perm 6
t23-4 = mkPerm (0 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 5 ∷ [])
  (0 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ 5 ∷ []) _ _

least-23-4 : LexLeast 2 3 t23-4
least-23-4 = refl

-- The five words ρ_t, listed by lex rank. The ranks are pairwise different.
list-23 : List (Perm 6)
list-23 = t23-4 ∷ t23-3 ∷ t23-2 ∷ t23-1 ∷ t23-0 ∷ []

ranks-23 : ranks 2 3 list-23 ≡ (7 ∷ 11 ∷ 13 ∷ 19 ∷ 21 ∷ [])
ranks-23 = refl

-- t0: entries by box [0, 1, 2, 3, 4, 5], word ρ = [0, 1, 2, 0, 1, 2]
t32-0 : Perm 6
t32-0 = mkPerm (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
  (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) _ _

least-32-0 : LexLeast 3 2 t32-0
least-32-0 = refl

-- t1: entries by box [0, 1, 3, 2, 4, 5], word ρ = [0, 1, 0, 2, 1, 2]
t32-1 : Perm 6
t32-1 = mkPerm (0 ∷ 1 ∷ 3 ∷ 2 ∷ 4 ∷ 5 ∷ [])
  (0 ∷ 1 ∷ 3 ∷ 2 ∷ 4 ∷ 5 ∷ []) _ _

least-32-1 : LexLeast 3 2 t32-1
least-32-1 = refl

-- t2: entries by box [0, 1, 4, 2, 3, 5], word ρ = [0, 1, 0, 1, 2, 2]
t32-2 : Perm 6
t32-2 = mkPerm (0 ∷ 1 ∷ 4 ∷ 2 ∷ 3 ∷ 5 ∷ [])
  (0 ∷ 1 ∷ 3 ∷ 4 ∷ 2 ∷ 5 ∷ []) _ _

least-32-2 : LexLeast 3 2 t32-2
least-32-2 = refl

-- t3: entries by box [0, 2, 3, 1, 4, 5], word ρ = [0, 0, 1, 2, 1, 2]
t32-3 : Perm 6
t32-3 = mkPerm (0 ∷ 2 ∷ 3 ∷ 1 ∷ 4 ∷ 5 ∷ [])
  (0 ∷ 3 ∷ 1 ∷ 2 ∷ 4 ∷ 5 ∷ []) _ _

least-32-3 : LexLeast 3 2 t32-3
least-32-3 = refl

-- t4: entries by box [0, 2, 4, 1, 3, 5], word ρ = [0, 0, 1, 1, 2, 2]
t32-4 : Perm 6
t32-4 = mkPerm (0 ∷ 2 ∷ 4 ∷ 1 ∷ 3 ∷ 5 ∷ [])
  (0 ∷ 3 ∷ 1 ∷ 4 ∷ 2 ∷ 5 ∷ []) _ _

least-32-4 : LexLeast 3 2 t32-4
least-32-4 = refl

-- The five words ρ_t, listed by lex rank. The ranks are pairwise different.
list-32 : List (Perm 6)
list-32 = t32-4 ∷ t32-3 ∷ t32-2 ∷ t32-1 ∷ t32-0 ∷ []

ranks-32 : ranks 3 2 list-32 ≡ (44 ∷ 50 ∷ 98 ∷ 104 ∷ 140 ∷ [])
ranks-32 = refl

