{-# OPTIONS --safe --without-K #-}
-- Pole order and residual energy of a partial Wick matching.
--
-- A word is a list of mode labels; a field of mode m has doubled energy
-- 2m + 1. A partial matching of words l and r is built by recursion on l.
-- The head x of l is either left unmatched (`skip`) or paired with a field y
-- of r that is deleted from r (`pair`); the choice of partner among the
-- available slots is the `Del` witness, so a matching is an injective
-- partial matching. A matched pair contributes pole order x + y + 1.
-- The residual ρ lists the unmatched fields of l followed by the unmatched
-- fields of r (it is an index of the type, not a computed function).
--
--   `twice-pole-add-residual`:  2 p(M) + W(ρ) ≡ W(l) + W(r)
--
-- where W is the doubled energy. Together with W l = 2 Σ l + length l
-- (`weight-eq`), this gives for two words of equal positive length d
-- w = W l + W r = 2 (L + 1) with L + 1 = Σ l + Σ r + d, and then
-- p = L + 1 for a full matching and p ≤ L for a partial one. These are the
-- hypotheses of `Arithmetic.FermionPoleBudget`; `matching-cleared` combines
-- them with `FermionPoleBudget.cleared-coefficient`.
--
-- Source: Lean `Fermion.wordWeight`, `Fermion.wordWeight_eq`,
-- `Fermion.Matching.poleOrder`, `Fermion.Matching.twice_poleOrder_add_residual`
-- in openai_math `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickPoles.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickPoles.lean).
-- The Lean matching is a sum type `inl`/`inr ⟨j, p⟩` with `j : Fin r.length`
-- and `eraseIdx`; `Del` is the relational form of `eraseIdx`.
-- The Lean statement is for arbitrary labels with a `mode` function; here the
-- labels are the modes themselves (instantiate by `map mode`).
module Arithmetic.MatchingWeight where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z<s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Integer.Base using (ℤ; _-_)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.FermionKernel using (F; R; Δ)
open import Arithmetic.FermionPoleBudget
  using (full-order; partial-order; cleared-coefficient; empty-residual)
open +-*-Solver

------------------------------------------------------------------------
-- Words

-- Doubled energy and mode sum.
W : List ℕ → ℕ
W []       = 0
W (m ∷ l)  = suc (2 ℕ.* m) ℕ.+ W l

Σ : List ℕ → ℕ
Σ []       = 0
Σ (m ∷ l)  = m ℕ.+ Σ l

weight-arith : ∀ m s n → suc (2 ℕ.* m) ℕ.+ (2 ℕ.* s ℕ.+ n) ≡ 2 ℕ.* (m ℕ.+ s) ℕ.+ suc n
weight-arith = solve 3 (λ m s n → con 1 :+ con 2 :* m :+ (con 2 :* s :+ n)
                                 := con 2 :* (m :+ s) :+ (con 1 :+ n)) refl

weight-eq : ∀ l → W l ≡ 2 ℕ.* Σ l ℕ.+ length l
weight-eq []      = refl
weight-eq (m ∷ l) = trans (cong (λ t → suc (2 ℕ.* m) ℕ.+ t) (weight-eq l))
                          (weight-arith m (Σ l) (length l))

W>0 : ∀ {m l} → 0 < W (m ∷ l)
W>0 = z<s

------------------------------------------------------------------------
-- Deleting one field

-- `Del y r r'`: r' is r with one occurrence of y removed (relational eraseIdx).
data Del (y : ℕ) : List ℕ → List ℕ → Set where
  here  : ∀ {r} → Del y (y ∷ r) r
  there : ∀ {z r r'} → Del y r r' → Del y (z ∷ r) (z ∷ r')

del-arith : ∀ z y w → suc (2 ℕ.* z) ℕ.+ (suc (2 ℕ.* y) ℕ.+ w) ≡ suc (2 ℕ.* y) ℕ.+ (suc (2 ℕ.* z) ℕ.+ w)
del-arith = solve 3 (λ z y w → con 1 :+ con 2 :* z :+ (con 1 :+ con 2 :* y :+ w)
                              := con 1 :+ con 2 :* y :+ (con 1 :+ con 2 :* z :+ w)) refl

W-del : ∀ {y r r'} → Del y r r' → W r ≡ suc (2 ℕ.* y) ℕ.+ W r'
W-del here              = refl
W-del {y} (there {z} d) = trans (cong (λ t → suc (2 ℕ.* z) ℕ.+ t) (W-del d)) (del-arith z y _)

length-del : ∀ {y r r'} → Del y r r' → length r ≡ suc (length r')
length-del here      = refl
length-del (there d) = cong suc (length-del d)

------------------------------------------------------------------------
-- Matchings

-- `Matching l r ρ`: an injective partial matching of the fields of l with
-- those of r, with residual (unmatched fields) ρ.
data Matching : List ℕ → List ℕ → List ℕ → Set where
  nil  : ∀ {r} → Matching [] r r
  skip : ∀ {x l r ρ} → Matching l r ρ → Matching (x ∷ l) r (x ∷ ρ)
  pair : ∀ {x y l r r' ρ} → Del y r r' → Matching l r' ρ → Matching (x ∷ l) r ρ

-- Total pole order: a matched pair of modes i, j contributes i + j + 1.
pole : ∀ {l r ρ} → Matching l r ρ → ℕ
pole nil                 = 0
pole (skip M)            = pole M
pole (pair {x} {y} _ M)  = x ℕ.+ y ℕ.+ 1 ℕ.+ pole M

skip-arith : ∀ c a w wl wr → a ℕ.+ w ≡ wl ℕ.+ wr → a ℕ.+ (c ℕ.+ w) ≡ (c ℕ.+ wl) ℕ.+ wr
skip-arith c a w wl wr e =
  trans (solve 3 (λ c a w → a :+ (c :+ w) := c :+ (a :+ w)) refl c a w)
        (trans (cong (c ℕ.+_) e) (sym (ℕP.+-assoc c wl wr)))

pair-arith : ∀ x y p ρ wl wr wr' → 2 ℕ.* p ℕ.+ ρ ≡ wl ℕ.+ wr' → wr ≡ suc (2 ℕ.* y) ℕ.+ wr' →
             2 ℕ.* (x ℕ.+ y ℕ.+ 1 ℕ.+ p) ℕ.+ ρ ≡ (suc (2 ℕ.* x) ℕ.+ wl) ℕ.+ wr
pair-arith x y p ρ wl wr wr' e refl =
  trans (solve 4 (λ x y p ρ → con 2 :* (x :+ y :+ con 1 :+ p) :+ ρ
                              := con 2 :* x :+ con 2 :* y :+ con 2 :+ (con 2 :* p :+ ρ)) refl x y p ρ)
  (trans (cong (λ t → 2 ℕ.* x ℕ.+ 2 ℕ.* y ℕ.+ 2 ℕ.+ t) e)
         (solve 4 (λ x y a b → con 2 :* x :+ con 2 :* y :+ con 2 :+ (a :+ b)
                               := (con 1 :+ con 2 :* x :+ a) :+ (con 1 :+ con 2 :* y :+ b)) refl x y wl wr'))

-- Matched and unmatched fields partition the doubled energy exactly.
twice-pole-add-residual : ∀ {l r ρ} (M : Matching l r ρ) →
  2 ℕ.* pole M ℕ.+ W ρ ≡ W l ℕ.+ W r
twice-pole-add-residual nil = refl
twice-pole-add-residual {x ∷ l} {r} {x ∷ ρ} (skip M) =
  skip-arith (suc (2 ℕ.* x)) (2 ℕ.* pole M) (W ρ) (W l) (W r) (twice-pole-add-residual M)
twice-pole-add-residual {x ∷ l} {r} {ρ} (pair {y = y} {r' = r'} d M) =
  pair-arith x y (pole M) (W ρ) (W l) (W r) (W r') (twice-pole-add-residual M) (W-del d)

------------------------------------------------------------------------
-- Pole budget of words of equal positive length

-- Every matching of l with r satisfies the hypotheses of FermionPoleBudget
-- with w = W l + W r and L + 1 = Σ l + Σ r + d, where d = length l = length r.
budget-eq : ∀ l r d → length l ≡ suc d → length r ≡ suc d →
            W l ℕ.+ W r ≡ 2 ℕ.* suc (Σ l ℕ.+ Σ r ℕ.+ d)
budget-eq l r d el er =
  trans (cong₂ ℕ._+_ (weight-eq l) (weight-eq r))
  (trans (cong₂ (λ a b → 2 ℕ.* Σ l ℕ.+ a ℕ.+ (2 ℕ.* Σ r ℕ.+ b)) el er)
         (solve 3 (λ a b d → con 2 :* a :+ (con 1 :+ d) :+ (con 2 :* b :+ (con 1 :+ d))
                             := con 2 :* (con 1 :+ (a :+ b :+ d))) refl (Σ l) (Σ r) d))

-- A full matching keeps every pole: p = L + 1.
full-pole-order : ∀ {l r d} (M : Matching l r []) → length l ≡ suc d → length r ≡ suc d →
                  pole M ≡ suc (Σ l ℕ.+ Σ r ℕ.+ d)
full-pole-order {l} {r} {d} M el er =
  full-order {W l ℕ.+ W r} {pole M} {0} {Σ l ℕ.+ Σ r ℕ.+ d}
             (budget-eq l r d el er) (twice-pole-add-residual M) refl

-- A matching with a nonempty residual loses a pole: p ≤ L.
partial-pole-order : ∀ {l r d x ρ} (M : Matching l r (x ∷ ρ)) → length l ≡ suc d → length r ≡ suc d →
                     pole M ≤ Σ l ℕ.+ Σ r ℕ.+ d
partial-pole-order {l} {r} {d} M el er =
  partial-order {W l ℕ.+ W r} {pole M} {_} {Σ l ℕ.+ Σ r ℕ.+ d}
                (budget-eq l r d el er) (twice-pole-add-residual M) z<s

-- The cleared forward-minus-reverse coefficient of a matching is 1 for a
-- full matching and 0 for a partial one, at every integer s.
matching-cleared : ∀ {l r ρ d} (M : Matching l r ρ) → length l ≡ suc d → length r ≡ suc d →
                   ∀ s → iterate Δ (F (pole M)) (Σ l ℕ.+ Σ r ℕ.+ d) s
                         - iterate Δ (R (pole M)) (Σ l ℕ.+ Σ r ℕ.+ d) s ≡ empty-residual (W ρ)
matching-cleared {l} {r} {ρ} {d} M el er =
  cleared-coefficient {W l ℕ.+ W r} {pole M} {W ρ} {Σ l ℕ.+ Σ r ℕ.+ d}
                      (budget-eq l r d el er) (twice-pole-add-residual M)
