{-# OPTIONS --safe --without-K #-}
-- Quantitative frame change for scored minors at a prime.
--
-- Setting. p = q + 2, t ≥ 0, E an integer p′ × m matrix, A an integer m × n matrix, row scores h′ of E·A and h
-- of A, column scores x. The score of a k-minor (I, J) of M is Σ_a h(I a) + Σ_b x(J b) − t·v_p(det M_{I,J}).
-- Result (`frame-change`). Suppose c is an integer with
--     h′ i − c ≤ h j + t·v_p(E i j)        for every nonzero entry E i j
-- (the least such c is max_{E_ij ≠ 0} (h′ i − h j − t·v_p(E i j))). Then every nonzero k-minor (I, J) of E·A
-- has a nonzero k-minor (K, J) of A with
--     score_{h′}(E·A; I, J) ≤ score_h(A; K, J) + k·c,
-- so D_k(E·A; h′) ≤ D_k(A; h) + k·c. The column version follows by transposition
-- (`Arithmetic.MinorRowOperation.score-transpose`).
-- Proof. Shift h′ by c and apply the scored multiplier lemma `Arithmetic.MinorRowOperation.multiplier-reach`,
-- instantiated at the p-adic valuation; the shift changes a k-row score by exactly k·c.
-- Only partial selections of the frame enter: no full determinant of E is charged to each row.

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-refl)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.PrimeLogLedger using (ord)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.LocalMinorGrades using (module Place)
import Arithmetic.MinorRowOperation as MRO


module Arithmetic.FrameChangeBound (q : ℕ) where

open Place q

-- p-adic powers are multiplicative, the extra hypothesis of `Arithmetic.MinorRowOperation`.
pw-mul : ∀ {w w′} → pw (w ℕ.+ w′) ∣ pw w * pw w′
pw-mul {w} {w′} = subst (pw (w ℕ.+ w′) ∣_)
  (trans (cong +_ (N.^-distribˡ-+-* (base q) w w′)) (Z.pos-* (base q ^ w) (base q ^ w′)))
  ∣-refl

-- The scored minor calculus of `Arithmetic.MinorRowOperation` at the p-adic valuation.
scale : ℕ → ℕ → ℤ
scale = MRO.scale pw (ord q) (λ {i} {j} → mono {i} {j}) divides (λ {n} {w} → maximal {n} {w}) unit (λ {w} {w′} → pw-mul {w} {w′})

score : ∀ {m n k} → ℕ → (Fin m → ℤ) → (Fin n → ℤ) → Matrix m n → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
score = MRO.score pw (ord q) (λ {i} {j} → mono {i} {j}) divides (λ {n} {w} → maximal {n} {w}) unit (λ {w} {w′} → pw-mul {w} {w′})

private
  shift : ∀ {k} (f : Fin k → ℤ) (c : ℤ) → wsum (λ a → f a - c) ≡ wsum f - + k * c
  shift {zero} f c = sym (eq0 c)
    where
    eq0 : ∀ c → + 0 - + 0 * c ≡ + 0
    eq0 = solve-∀
  shift {suc k} f c = trans (cong (λ z → (f Data.Fin.Base.zero - c) + z) (shift (λ a → f (Data.Fin.Base.suc a)) c))
    (eq (f Data.Fin.Base.zero) (wsum (λ a → f (Data.Fin.Base.suc a))) (+ k) c)
    where
    eq : ∀ a s k c → a - c + (s - k * c) ≡ a + s - (+ 1 + k) * c
    eq = solve-∀

frame-change : ∀ {m n p′ k} (t : ℕ) (h′ : Fin p′ → ℤ) (h : Fin m → ℤ) (x : Fin n → ℤ)
  (E : Matrix p′ m) (A : Matrix m n) (c : ℤ) →
  (∀ i j → E i j ≢ + 0 → h′ i - c ≤ h j + scale t (ord q (E i j))) →
  (I : Fin k → Fin p′) (J : Fin k → Fin n) → det (λ a b → (E · A) (I a) (J b)) ≢ + 0 →
  ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 ×
    score t h′ x (E · A) I J ≤ score t h x A K J + + k * c
frame-change {k = k} t h′ h x E A c cond I J nz with MRO.multiplier-reach pw (ord q) (λ {i} {j} → mono {i} {j}) divides (λ {n} {w} → maximal {n} {w}) unit (λ {w} {w′} → pw-mul {w} {w′}) t (λ i → h′ i - c) h x E A cond I J nz
... | K , nzK , le = K , nzK , Z.≤-trans (Z.≤-reflexive (eq₁ (wsum (λ a → h′ (I a))) (wsum (λ b → x (J b))) (scale t (ord q (det (λ a b → (E · A) (I a) (J b))))) (+ k * c))) (Z.+-monoˡ-≤ (+ k * c)
      (Z.≤-trans (Z.≤-reflexive (cong (λ s → s + wsum (λ b → x (J b)) - scale t (ord q (det (λ a b → (E · A) (I a) (J b)))))
        (sym (shift (λ a → h′ (I a)) c)))) le))
  where
  eq₁ : ∀ s y w kc → s + y - w ≡ s - kc + y - w + kc
  eq₁ = solve-∀
