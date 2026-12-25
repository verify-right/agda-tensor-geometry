{-# OPTIONS --safe --without-K #-}
-- The truncated contraction of two fermionic fields, one coefficient at a time.
--
-- Contract the annihilation part of one field with the creation part of
-- another, keeping the modes r < N. After setting the first variable to 1 the
-- mode r contributes one monomial: a single integer c r at one Laurent
-- degree deg r. Modes with distinct r have distinct degrees. A coefficient
-- sequence ℤ → ℤ is therefore a sum of N spikes (`total`), and its value at
-- s is c r if s = deg r for some r < N, and 0 if there is no such r.
--
-- Forward pair (annihilation at one, creation at X, i and j Hasse
-- derivatives): the mode r has degree r - j and coefficient
-- (-1)^i C(r + i, i) C(r, j). By `Arithmetic.FermionScalar.differentiated-kernel`
-- the coefficient at degree t is kernelNumerator i j · F (i + j + 1) t when
-- t + j < N (equivalently t < N ∸ j), and every other coefficient is 0
-- (`contraction-coeff`, `contraction-above`, `contraction-negative`).
-- To read off the coefficients up to degree T exactly, take N ≥ N₀ = T + j + 1.
--
-- Reversed pair: the mode r has degree -r - j - 1 and coefficient
-- (-1)^j C(r + j, j) C(r, i). The negated sum has, at degree
-- -t - i - j - 1 with t + i < N, the coefficient
-- kernelNumerator i j · R (i + j + 1) of that degree, i.e.
-- (-1)^(i+j+1) kernelNumerator i j · F (i + j + 1) t; all other coefficients
-- vanish (`reverse-coeff`, `reverse-above`, `reverse-low`, `reverse-nonneg`).
-- Here N₀ = T + i + 1.
--
-- Source: constructive counterpart of `contractionPolynomial_forward` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionForward.lean
-- and `neg_contractionPolynomial_reverse` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickContractionReverse.lean
-- The Lean statements are equalities of Laurent polynomials; here the
-- polynomial is its coefficient function ℤ → ℤ, and the explicit cutoff N₀
-- replaces the polynomial identity in the Lean sums over `range (N - j)`.
module Arithmetic.FermionContraction where

open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Probability.FixedWeight using (choose; choose-above)
open import Probability.FactorialInversion using (alt; alt-square)
open import Probability.ParityMonotone using (symmetry)
open import Arithmetic.FermionKernel using (F; R)
open import Arithmetic.FermionScalar using (differentiated-kernel)
open import Arithmetic.FermionPascal using (alt-+)

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- Sums of spikes at distinct degrees

module Spikes (deg : ℕ → ℤ) (c : ℕ → ℤ) (inj : ∀ {r r′} → deg r ≡ deg r′ → r ≡ r′) where

  spike : ℕ → ℤ → ℤ
  spike r s = if does (s ℤP.≟ deg r) then c r else 0ℤ

  -- The coefficient sequence of Σ_{r<N} c r · X^(deg r).
  total : ℕ → ℤ → ℤ
  total zero    s = 0ℤ
  total (suc N) s = total N s + spike N s

  private
    pick : ∀ {A : Set} (d : Dec A) (x : ℤ) → A → (if does d then x else 0ℤ) ≡ x
    pick (yes _) x _  = refl
    pick (no ¬a) x a = ⊥-elim (¬a a)

    skip : ∀ {A : Set} (d : Dec A) (x : ℤ) → ¬ A → (if does d then x else 0ℤ) ≡ 0ℤ
    skip (yes a) x ¬a = ⊥-elim (¬a a)
    skip (no _)  x _  = refl

  spike-hit : ∀ {r s} → s ≡ deg r → spike r s ≡ c r
  spike-hit {r} {s} e = pick (s ℤP.≟ deg r) (c r) e

  spike-miss : ∀ {r s} → s ≢ deg r → spike r s ≡ 0ℤ
  spike-miss {r} {s} ne = skip (s ℤP.≟ deg r) (c r) ne

  -- If every mode r < N hitting s has coefficient 0, then total N s = 0.
  total-zero : ∀ N s → (∀ r → r < N → s ≡ deg r → c r ≡ 0ℤ) → total N s ≡ 0ℤ
  total-zero zero    s h = refl
  total-zero (suc N) s h =
    cong₂ _+_ (total-zero N s (λ r r<N → h r (ℕP.<⇒≤ (ℕ.s≤s r<N))))
              (spike-zero (s ℤP.≟ deg N))
    where
    spike-zero : Dec (s ≡ deg N) → spike N s ≡ 0ℤ
    spike-zero (yes e) = trans (spike-hit e) (h N (ℕP.n<1+n N) e)
    spike-zero (no ne) = spike-miss ne

  -- Reading the coefficient of a mode below the cutoff.
  total-hit : ∀ N r s → r < N → s ≡ deg r → total N s ≡ c r
  total-hit (suc N) r s r<sN e with ℕP.m<1+n⇒m<n∨m≡n r<sN
  ... | inj₁ r<N = trans
    (cong₂ _+_ (total-hit N r s r<N e)
               (spike-miss (λ e′ → ℕP.<⇒≢ r<N (inj (trans (sym e) e′)))))
    (ℤP.+-identityʳ (c r))
  ... | inj₂ refl = trans
    (cong₂ _+_ (total-zero N s (λ r′ r′<N e′ → ⊥-elim (ℕP.<⇒≢ r′<N (inj (trans (sym e′) e)))))
               (spike-hit e))
    (ℤP.+-identityˡ (c r))

------------------------------------------------------------------------
-- Truncated subtraction and the window t < N ∸ j

private
  window⇒ : ∀ t N j → t < N ∸ j → t ℕ.+ j < N
  window⇒ t N       zero    w = subst-< (sym (ℕP.+-identityʳ t)) w
    where subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
          subst-< refl x = x
  window⇒ t zero    (suc j) ()
  window⇒ t (suc N) (suc j) w = subst-< (sym (ℕP.+-suc t j)) (ℕ.s≤s (window⇒ t N j w))
    where subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
          subst-< refl x = x

  window⇐ : ∀ t N j → t ℕ.+ j < N → t < N ∸ j
  window⇐ t N       zero    w = subst-< (ℕP.+-identityʳ t) w
    where subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
          subst-< refl x = x
  window⇐ t zero    (suc j) ()
  window⇐ t (suc N) (suc j) w = window⇐ t N j (ℕP.≤-pred (subst-< (ℕP.+-suc t j) w))
    where subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
          subst-< refl x = x

------------------------------------------------------------------------
-- The forward pair

private
  -- + (j + t) - + j = + t.
  shift : ∀ j t → + (j ℕ.+ t) - + j ≡ + t
  shift j t = trans (cong (_- + j) (ℤP.pos-+ j t))
    (solve 2 (λ x y → (x :+ y) :- x := y) refl (+ j) (+ t))

  cancel-sub : ∀ a b c → a - c ≡ b - c → a ≡ b
  cancel-sub a b c e = trans (solve 2 (λ x y → x := (x :- y) :+ y) refl a c)
    (trans (cong (_+ c) e) (solve 2 (λ x y → (x :- y) :+ y := x) refl b c))

  -- Equal degrees r - j force equal modes.
  forward-inj : ∀ j {r r′} → + r - + j ≡ + r′ - + j → r ≡ r′
  forward-inj j {r} {r′} e = ℤP.+-injective (cancel-sub (+ r) (+ r′) (+ j) e)

forward-deg : ℕ → ℕ → ℤ
forward-deg j r = + r - + j

-- (-1)^i C(r + i, i) C(r, j), the coefficient of the mode r.
forward-coeff : ℕ → ℕ → ℕ → ℤ
forward-coeff i j r = alt i * + choose (r ℕ.+ i) i * + choose r j

-- The coefficient sequence of Σ_{r<N} annCoeff (false, i) r · creCoeff (true, j) r.
contraction : ℕ → ℕ → ℕ → ℤ → ℤ
contraction N i j = Spikes.total (forward-deg j) (forward-coeff i j) (forward-inj j) N

-- (-1)^i C(i + j, i)
kernelNumerator : ℕ → ℕ → ℤ
kernelNumerator i j = alt i * + choose (i ℕ.+ j) i

contraction-coeff : ∀ N i j t → t < N ∸ j →
  contraction N i j (+ t) ≡ kernelNumerator i j * F (suc (i ℕ.+ j)) (+ t)
contraction-coeff N i j t w = trans
  (Spikes.total-hit (forward-deg j) (forward-coeff i j) (forward-inj j) N (j ℕ.+ t) (+ t)
     (subst-< (ℕP.+-comm t j) (window⇒ t N j w)) (sym (shift j t)))
  (trans (differentiated-kernel (j ℕ.+ t) i j) (cong (λ s → kernelNumerator i j * F (suc (i ℕ.+ j)) s) (shift j t)))
  where subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
        subst-< refl x = x

-- At or above degree N ∸ j the coefficients vanish.
contraction-above : ∀ N i j t → N ∸ j ≤ t → contraction N i j (+ t) ≡ 0ℤ
contraction-above N i j t le = Spikes.total-zero (forward-deg j) (forward-coeff i j) (forward-inj j) N (+ t)
  (λ r r<N e → ⊥-elim (ℕP.<⇒≱ (window⇐ t N j (subst-< (sym (hit r e)) r<N)) le))
  where
  subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
  subst-< refl x = x
  hit : ∀ r → + t ≡ + r - + j → t ℕ.+ j ≡ r
  hit r e = ℤP.+-injective (trans (sym (ℤP.pos-+ t j))
    (trans (solve 2 (λ x y → x :+ y := x :+ y) refl (+ t) (+ j))
      (trans (cong (_+ + j) e) (solve 2 (λ x y → (x :- y) :+ y := x) refl (+ r) (+ j)))))

-- Negative degrees carry no coefficient: F vanishes there.
contraction-negative : ∀ N i j n → contraction N i j -[1+ n ] ≡ 0ℤ
contraction-negative N i j n = Spikes.total-zero (forward-deg j) (forward-coeff i j) (forward-inj j) N -[1+ n ]
  (λ r r<N e → trans (differentiated-kernel r i j)
    (trans (cong (λ s → kernelNumerator i j * F (suc (i ℕ.+ j)) s) (sym e))
           (ℤP.*-zeroʳ (kernelNumerator i j))))

------------------------------------------------------------------------
-- The reversed pair

private
  reverse-inj : ∀ j {r r′} → -[1+ r ℕ.+ j ] ≡ -[1+ r′ ℕ.+ j ] → r ≡ r′
  reverse-inj j {r} {r′} e = ℕP.+-cancelʳ-≡ j r r′ (ℤP.-[1+-injective e)

  -- + (a + b) - + b = + a.
  shift′ : ∀ a b → + (a ℕ.+ b) - + b ≡ + a
  shift′ a b = trans (cong (_- + b) (ℤP.pos-+ a b))
    (solve 2 (λ x y → (x :+ y) :- y := x) refl (+ a) (+ b))

  -- The reflected index of -[1+ (i + t) + j ] at k = i + j + 1 is t.
  reflect : ∀ i j t → - -[1+ (i ℕ.+ t) ℕ.+ j ] - + suc (i ℕ.+ j) ≡ + t
  reflect i j t = trans (cong (λ m → + m - + suc (i ℕ.+ j)) (nat i j t)) (shift′ t (suc (i ℕ.+ j)))
    where
    nat : ∀ i j t → suc ((i ℕ.+ t) ℕ.+ j) ≡ t ℕ.+ suc (i ℕ.+ j)
    nat = solve-∀

  alt≡pow : ∀ n → alt n ≡ -1ℤ ^ n
  alt≡pow zero    = refl
  alt≡pow (suc n) = trans (cong -_ (alt≡pow n))
    (solve 1 (λ p → :- p := con -1ℤ :* p) refl (-1ℤ ^ n))

  -- With ai·ai = 1: -(aj·C·Fv) = (ai·C)·(-(ai·aj)·Fv).
  sign-step : ∀ ai aj C Fv → ai * ai ≡ 1ℤ → - (aj * C * Fv) ≡ (ai * C) * ((- (ai * aj)) * Fv)
  sign-step ai aj C Fv sq = trans (cong -_ (sym (ℤP.*-identityˡ (aj * C * Fv)))) (trans
    (cong (λ u → - (u * (aj * C * Fv))) (sym sq))
    (solve 4 (λ a b c f → :- ((a :* a) :* (b :* c :* f)) := (a :* c) :* ((:- (a :* b)) :* f)) refl ai aj C Fv))

  subst-< : ∀ {a b c} → a ≡ b → a < c → b < c
  subst-< refl x = x

reverse-deg : ℕ → ℕ → ℤ
reverse-deg j r = -[1+ r ℕ.+ j ]

-- (-1)^j C(r + j, j) C(r, i), the coefficient of the mode r.
reverse-coeff-of : ℕ → ℕ → ℕ → ℤ
reverse-coeff-of i j r = alt j * + choose (r ℕ.+ j) j * + choose r i

-- The negated coefficient sequence of Σ_{r<N} annCoeff (true, j) r · creCoeff (false, i) r.
reverse-contraction : ℕ → ℕ → ℕ → ℤ → ℤ
reverse-contraction N i j s = - Spikes.total (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N s

-- At degree -t - i - j - 1 = -[1+ (i + t) + j], for t < N ∸ i.
reverse-coeff : ∀ N i j t → t < N ∸ i →
  reverse-contraction N i j -[1+ (i ℕ.+ t) ℕ.+ j ]
    ≡ kernelNumerator i j * R (suc (i ℕ.+ j)) -[1+ (i ℕ.+ t) ℕ.+ j ]
reverse-coeff N i j t w = begin
  - Spikes.total (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N -[1+ (i ℕ.+ t) ℕ.+ j ]
    ≡⟨ cong -_ (Spikes.total-hit (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N (i ℕ.+ t) _
         (subst-< (ℕP.+-comm t i) (window⇒ t N i w)) refl) ⟩
  - (alt j * + choose ((i ℕ.+ t) ℕ.+ j) j * + choose (i ℕ.+ t) i)
    ≡⟨ cong -_ (differentiated-kernel (i ℕ.+ t) j i) ⟩
  - (alt j * + choose (j ℕ.+ i) j * F (suc (j ℕ.+ i)) (+ (i ℕ.+ t) - + i))
    ≡⟨ cong -_ (cong₂ (λ C Fv → alt j * + C * Fv)
         (trans (symmetry j i) (cong (λ m → choose m i) (ℕP.+-comm j i)))
         (cong₂ F (cong suc (ℕP.+-comm j i)) (shift i t))) ⟩
  - (alt j * + choose (i ℕ.+ j) i * F (suc (i ℕ.+ j)) (+ t))
    ≡⟨ sign-step (alt i) (alt j) (+ choose (i ℕ.+ j) i) (F (suc (i ℕ.+ j)) (+ t)) (alt-square i) ⟩
  kernelNumerator i j * ((- (alt i * alt j)) * F (suc (i ℕ.+ j)) (+ t))
    ≡⟨ cong (kernelNumerator i j *_) (cong₂ _*_
         (trans (cong -_ (sym (alt-+ i j))) (alt≡pow (suc (i ℕ.+ j))))
         (cong (F (suc (i ℕ.+ j))) (sym (reflect i j t)))) ⟩
  kernelNumerator i j * R (suc (i ℕ.+ j)) -[1+ (i ℕ.+ t) ℕ.+ j ] ∎
  where open ≡-Reasoning

-- Degrees -[1+ m ] with m ≥ N + j come from modes r ≥ N, which are cut off.
reverse-above : ∀ N i j t → N ∸ i ≤ t → reverse-contraction N i j -[1+ (i ℕ.+ t) ℕ.+ j ] ≡ 0ℤ
reverse-above N i j t le = cong -_ (Spikes.total-zero (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N _
  (λ r r<N e → ⊥-elim (ℕP.<⇒≱ (window⇐ t N i (subst-< (trans (sym (ℕP.+-cancelʳ-≡ j (i ℕ.+ t) r (ℤP.-[1+-injective e))) (ℕP.+-comm i t)) r<N)) le)))

-- Below degree -(i + j) the factor C(r, i) vanishes.
reverse-low : ∀ N i j m → m < i ℕ.+ j → reverse-contraction N i j -[1+ m ] ≡ 0ℤ
reverse-low N i j m m<ij = cong -_ (Spikes.total-zero (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N _
  (λ r r<N e → trans
    (cong (λ c → alt j * + choose (r ℕ.+ j) j * + c)
      (choose-above r i (ℕP.+-cancelʳ-< j r i (subst-< (ℤP.-[1+-injective e) m<ij))))
    (ℤP.*-zeroʳ (alt j * + choose (r ℕ.+ j) j))))

-- Nonnegative degrees carry no coefficient.
reverse-nonneg : ∀ N i j n → reverse-contraction N i j (+ n) ≡ 0ℤ
reverse-nonneg N i j n = cong -_ (Spikes.total-zero (reverse-deg j) (reverse-coeff-of i j) (reverse-inj j) N (+ n) (λ r r<N ()))
