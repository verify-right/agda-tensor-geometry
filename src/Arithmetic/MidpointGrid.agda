{-# OPTIONS --safe --without-K #-}
-- Chord bound for a midpoint-convex function on the dyadic grid.
--
-- A dyadic grid function assigns an integer `f n k` to the point k/2^n of [0,1] for
-- 0 ≤ k ≤ 2^n. Two hypotheses are assumed.
--
-- * Common-grid consistency: the point 2i/2^(n+1) equals i/2^n, so
--   `f (suc n) (i + i) ≡ f n i`.
-- * Midpoint convexity: the new point (2i+1)/2^(n+1) is the midpoint of i/2^n and
--   (i+1)/2^n, so `2 · f (suc n) (2i+1) ≤ f n i + f n (i+1)` for i < 2^n.
--
-- Conclusion (`chord-bound`): with a = f 0 0 and b = f 0 1, for every k ≤ 2^n,
--
--   2^n · f n k ≤ (2^n − k) · a + k · b,
--
-- that is, f lies below the chord from (0,a) to (1,b) at every dyadic point, with the
-- denominator 2^n cleared. The proof is induction on n, splitting k into even and odd cases:
-- an even index reduces to level n by consistency and doubles the level-n bound; an odd index
-- uses midpoint convexity and adds the level-n bounds at its two neighbours. No limits or real
-- numbers occur.
--
-- This is the finite step of the classical argument that a midpoint-convex function is convex
-- on dyadic rationals (Jensen, "Sur les fonctions convexes et les inégalités entre les valeurs
-- moyennes", Acta Math. 30 (1906), https://doi.org/10.1007/BF02418579; see also Hardy,
-- Littlewood and Pólya, "Inequalities", §3.18). It is a constructive specialization to the
-- chord through the endpoints.
module Arithmetic.MidpointGrid where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _≤_)
open import Data.Integer.Properties
  using (+-mono-≤; *-monoˡ-≤-nonNeg; ≤-reflexive; ≤-trans; pos-+)
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open +-*-Solver

------------------------------------------------------------------------
-- Even/odd view of a natural number

data Half : ℕ → Set where
  even : ∀ i → Half (i ℕ.+ i)
  odd  : ∀ i → Half (suc (i ℕ.+ i))

half : ∀ k → Half k
half zero = even zero
half (suc k) with half k
... | even i = odd i
... | odd i  = subst Half (cong suc (NP.+-suc i i)) (even (suc i))

-- Range bookkeeping for the two cases.
halve-≤ : ∀ i m → i ℕ.+ i ℕ.≤ m ℕ.+ m → i ℕ.≤ m
halve-≤ zero    m       _ = z≤n
halve-≤ (suc i) zero    ()
halve-≤ (suc i) (suc m) (s≤s p) rewrite NP.+-suc i i | NP.+-suc m m =
  s≤s (halve-≤ i m (NP.≤-pred p))

halve-< : ∀ i m → suc (i ℕ.+ i) ℕ.≤ m ℕ.+ m → suc i ℕ.≤ m
halve-< i zero    ()
halve-< zero    (suc m) _ = s≤s z≤n
halve-< (suc i) (suc m) (s≤s p) rewrite NP.+-suc i i | NP.+-suc m m =
  s≤s (halve-< i m (NP.≤-pred p))

pow2-suc : ∀ n → 2 ℕ.^ suc n ≡ 2 ℕ.^ n ℕ.+ 2 ℕ.^ n
pow2-suc n = cong (2 ℕ.^ n ℕ.+_) (NP.+-identityʳ (2 ℕ.^ n))

private
  subst₂′ : ∀ {x x′ y y′ : ℤ} → x ≡ x′ → y ≡ y′ → x ≤ y → x′ ≤ y′
  subst₂′ refl refl p = p

------------------------------------------------------------------------
-- Grid functions and the chord

-- The cleared denominator 2^n as an integer.
P : ℕ → ℤ
P n = + (2 ℕ.^ n)

module _ (f : ℕ → ℕ → ℤ) where

  -- The chord through (0, f 0 0) and (1, f 0 1), evaluated at k/2^n and scaled by 2^n.
  chord : ℕ → ℕ → ℤ
  chord n k = (P n - + k) * f 0 0 + + k * f 0 1

  Consistent : Set
  Consistent = ∀ n i → f (suc n) (i ℕ.+ i) ≡ f n i

  MidpointConvex : Set
  MidpointConvex = ∀ n i → suc i ℕ.≤ 2 ℕ.^ n →
    + 2 * f (suc n) (suc (i ℕ.+ i)) ≤ f n i + f n (suc i)

  private
    P-suc : ∀ n → P (suc n) ≡ P n + P n
    P-suc n = trans (cong +_ (pow2-suc n)) (pos-+ (2 ℕ.^ n) (2 ℕ.^ n))

    -- Rewrite the two integer parameters of a chord value.
    chord-at : ∀ n k {p q} → P n ≡ p → + k ≡ q → chord n k ≡ (p - q) * f 0 0 + q * f 0 1
    chord-at n k refl refl = refl

    chord-even : ∀ n i → chord (suc n) (i ℕ.+ i) ≡ chord n i + chord n i
    chord-even n i = trans (chord-at (suc n) (i ℕ.+ i) (P-suc n) (pos-+ i i))
      (solve 4 (λ p j a b → (p :+ p :- (j :+ j)) :* a :+ (j :+ j) :* b
                         := ((p :- j) :* a :+ j :* b) :+ ((p :- j) :* a :+ j :* b))
             refl (P n) (+ i) (f 0 0) (f 0 1))

    chord-odd : ∀ n i → chord (suc n) (suc (i ℕ.+ i)) ≡ chord n i + chord n (suc i)
    chord-odd n i = trans
      (chord-at (suc n) (suc (i ℕ.+ i)) (P-suc n)
                (trans (pos-+ 1 (i ℕ.+ i)) (cong (λ x → + 1 + x) (pos-+ i i))))
      (trans
        (solve 4 (λ p j a b → (p :+ p :- (con (+ 1) :+ (j :+ j))) :* a
                             :+ (con (+ 1) :+ (j :+ j)) :* b
                          := ((p :- j) :* a :+ j :* b)
                             :+ ((p :- (con (+ 1) :+ j)) :* a :+ (con (+ 1) :+ j) :* b))
               refl (P n) (+ i) (f 0 0) (f 0 1))
        (cong (λ x → chord n i + x) (sym (chord-at n (suc i) refl (pos-+ 1 i)))))

    double : ∀ (p x : ℤ) → (p + p) * x ≡ p * x + p * x
    double p x = solve 2 (λ p x → (p :+ p) :* x := p :* x :+ p :* x) refl p x

    scale2 : ∀ (p y : ℤ) → (p + p) * y ≡ p * (+ 2 * y)
    scale2 p y = solve 2 (λ p y → (p :+ p) :* y := p :* (con (+ 2) :* y)) refl p y

    distrib : ∀ (p x y : ℤ) → p * (x + y) ≡ p * x + p * y
    distrib p x y = solve 3 (λ p x y → p :* (x :+ y) := p :* x :+ p :* y) refl p x y

  -- Main result: f lies below the chord at every dyadic point of level n.
  chord-bound : Consistent → MidpointConvex →
    ∀ n k → k ℕ.≤ 2 ℕ.^ n → P n * f n k ≤ chord n k
  chord-bound cons mid zero zero    _ =
    ≤-reflexive (solve 2 (λ a b → con (+ 1) :* a
                                := (con (+ 1) :- con (+ 0)) :* a :+ con (+ 0) :* b)
                       refl (f 0 0) (f 0 1))
  chord-bound cons mid zero (suc zero) _ =
    ≤-reflexive (solve 2 (λ a b → con (+ 1) :* b
                                := (con (+ 1) :- con (+ 1)) :* a :+ con (+ 1) :* b)
                       refl (f 0 0) (f 0 1))
  chord-bound cons mid zero (suc (suc k)) (s≤s ())
  chord-bound cons mid (suc n) k k≤ = go k (half k) k≤
    where
    ih = chord-bound cons mid n

    go : ∀ k → Half k → k ℕ.≤ 2 ℕ.^ suc n → P (suc n) * f (suc n) k ≤ chord (suc n) k
    go _ (even i) le =
      let i≤ = halve-≤ i (2 ℕ.^ n) (subst (i ℕ.+ i ℕ.≤_) (pow2-suc n) le)
          b  = ih i i≤
      in subst₂′ (sym (trans (cong₂ _*_ (P-suc n) (cons n i)) (double (P n) (f n i))))
                 (sym (chord-even n i))
                 (+-mono-≤ b b)
    go _ (odd i) le =
      let i< = halve-< i (2 ℕ.^ n) (subst (suc (i ℕ.+ i) ℕ.≤_) (pow2-suc n) le)
          step : P n * (+ 2 * f (suc n) (suc (i ℕ.+ i))) ≤ P n * f n i + P n * f n (suc i)
          step = subst (P n * (+ 2 * f (suc n) (suc (i ℕ.+ i))) ≤_) (distrib (P n) _ _)
                   (*-monoˡ-≤-nonNeg (P n) (mid n i i<))
          sum = +-mono-≤ (ih i (NP.≤-trans (NP.n≤1+n i) i<)) (ih (suc i) i<)
      in subst₂′ (sym (trans (cong (_* f (suc n) (suc (i ℕ.+ i))) (P-suc n))
                             (scale2 (P n) _)))
                 (sym (chord-odd n i))
                 (≤-trans step sum)
