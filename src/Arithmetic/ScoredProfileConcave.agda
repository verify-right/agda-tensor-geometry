{-# OPTIONS --safe --without-K #-}
-- Concavity of a scored minor profile from the Schur-complement recurrence.
--
-- Setting. A profile of rank r is a function D : ℕ → ℤ with D 0 = 0, read only at k ≤ r; D k is the
-- maximal score of a nonzero k × k minor, and k > r is infeasible, so values there carry no meaning.
-- Its increments are λ_k = D (k+1) − D k for k < r. The profile is concave (`Concave r D`) when
-- λ_{k+1} ≤ λ_k whenever k + 2 ≤ r.
--
-- Results.
--   * `schur-concave`. Let A have rank r + 1 and Schur complement S of rank r with profiles D_A, D_S.
--     If D_A (k+1) = D_A 1 + D_S k for k ≤ r (the Schur recurrence) and D_S 1 ≤ D_A 1 when r ≥ 1
--     (pivot maximality), and D_S is concave, then D_A is concave. Here λ^A_0 = D_A 1 and
--     λ^A_{k+1} = λ^S_k.
--   * `concave-mono`: concavity in local form gives λ_j ≤ λ_i for i ≤ j < r.
--   * `hinge-profile`: for a concave profile and any c,
--       Σ_{i<r} (λ_i − c)₊ = max_{0≤k≤r} (D k − k·c),
--     stated as an upper bound for every k ≤ r and attainment at some k ≤ r. This is
--     `Arithmetic.HingeComparison.hinge-max` applied to λ extended constantly past r − 1.
-- Proof of `schur-concave`. Subtracting the recurrence at k and k + 1 gives λ^A_{k+1} = λ^S_k for k < r;
-- λ^A_1 = λ^S_0 = D_S 1 ≤ D_A 1 = λ^A_0, and the later steps are those of S.
-- The matrix-level inputs (the recurrence and pivot maximality for the maximal-pivot elimination over a
-- valued field) are not proved here.
-- Source: maximal-pivot elimination for valuated determinantal profiles, as in K. Murota,
-- Matrices and Matroids for Systems Analysis, Springer 2000, §5.1 (degree of minors of polynomial matrices).
module Arithmetic.ScoredProfileConcave where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_; _∸_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub)
open import HN.LayerCake using (tel)
open import Arithmetic.HingeComparison using (pos; hinge-max; partial; hinge)

-- Increments of a profile.
inc : (ℕ → ℤ) → ℕ → ℤ
inc D k = D (suc k) - D k

-- Local concavity on the feasible range k ≤ r.
Concave : ℕ → (ℕ → ℤ) → Set
Concave r D = ∀ k → suc (suc k) ℕ.≤ r → inc D (suc k) ≤ inc D k

private
  shift : ∀ a x y → (a + x) - (a + y) ≡ x - y
  shift = solve-∀

  base : ∀ a → (a + 0ℤ) - a ≡ 0ℤ
  base = solve-∀

  minus0 : ∀ a → a - 0ℤ ≡ a
  minus0 = solve-∀

schur-concave : ∀ r (DA DS : ℕ → ℤ) → DA 0 ≡ 0ℤ → DS 0 ≡ 0ℤ →
  (∀ k → k ℕ.≤ r → DA (suc k) ≡ DA 1 + DS k) →
  (1 ℕ.≤ r → DS 1 ≤ DA 1) →
  Concave r DS → Concave (suc r) DA
schur-concave r DA DS a0 s0 rec piv cS zero (s≤s 1≤r) =
  subst₂ _≤_ (sym step) (sym first) (piv 1≤r)
  where
  step : inc DA 1 ≡ DS 1
  step = trans (cong₂ _-_ (rec 1 1≤r) (trans (rec 0 z≤n) (cong (λ z → DA 1 + z) s0)))
           (trans (shift (DA 1) (DS 1) 0ℤ) (minus0 (DS 1)))
  first : inc DA 0 ≡ DA 1
  first = trans (cong (DA 1 -_) a0) (minus0 (DA 1))
schur-concave r DA DS a0 s0 rec piv cS (suc k) (s≤s le) =
  subst₂ _≤_ (sym (same (suc k) le)) (sym (same k (NP.≤-trans (NP.n≤1+n _) le)))
    (cS k le)
  where
  same : ∀ j → suc j ℕ.≤ r → inc DA (suc j) ≡ inc DS j
  same j lt = trans (cong₂ _-_ (rec (suc j) lt) (rec j (NP.≤-trans (NP.n≤1+n _) lt)))
                (shift (DA 1) (DS (suc j)) (DS j))

-- Local concavity gives global monotonicity of increments on the feasible range.
concave-mono : ∀ {r D} → Concave r D → ∀ {i j} → i ℕ.≤ j → j ℕ.< r → inc D j ≤ inc D i
concave-mono {r} {D} c {i} {j} i≤j j<r with NP.m≤n⇒m<n∨m≡n i≤j
... | inj₂ refl = ZP.≤-refl
... | inj₁ i<j = go j i<j j<r
  where
  go : ∀ j → i ℕ.< j → j ℕ.< r → inc D j ≤ inc D i
  go (suc j) (s≤s i≤j′) sj<r with NP.m≤n⇒m<n∨m≡n i≤j′
  ... | inj₂ refl = c j sj<r
  ... | inj₁ i<j′ = ZP.≤-trans (c j sj<r) (go j i<j′ (NP.≤-trans (NP.n≤1+n _) sj<r))

-- Hinge identity on the feasible range: Σ_{i<r} (λ_i − c)₊ = max_{k≤r} (D k − k·c).
module _ (r : ℕ) (D : ℕ → ℤ) (c : ℤ) (d0 : D 0 ≡ 0ℤ) (conc : Concave r D) where
  private
    lam : ℕ → ℤ
    lam i = inc D (i ⊓ (r ∸ 1))

    decG : ∀ r′ → Concave r′ D → ∀ {i j} → i ℕ.≤ j → inc D (j ⊓ (r′ ∸ 1)) ≤ inc D (i ⊓ (r′ ∸ 1))
    decG zero _ {i} {j} _ = ZP.≤-reflexive (cong (inc D) (trans (NP.⊓-zeroʳ j) (sym (NP.⊓-zeroʳ i))))
    decG (suc r′) cc {i} {j} i≤j = concave-mono {suc r′} {D} cc (NP.⊓-monoˡ-≤ r′ i≤j) (s≤s (NP.m⊓n≤n j r′))

    dec : ∀ {i j} → i ℕ.≤ j → lam j ≤ lam i
    dec = decG r conc

    agree : ∀ i → i ℕ.< r → lam i ≡ inc D i
    agree i i<r = cong (inc D) (NP.m≤n⇒m⊓n≡m (lower i<r))
      where
      lower : i ℕ.< r → i ℕ.≤ r ∸ 1
      lower (s≤s le) = le

    part : ∀ k → k ℕ.≤ r → partial lam c dec k ≡ D k - sumZ k (λ _ → c)
    part k k≤r = trans (sumZ-cong k (λ i i<k → cong (_- c) (agree i (NP.≤-trans i<k k≤r))))
      (trans (sumZ-sub k (inc D) (λ _ → c))
        (cong (_- sumZ k (λ _ → c)) (trans (tel D k) (trans (cong (D k -_) d0) (minus0 (D k))))))

    hin : hinge lam c dec r ≡ sumZ r (λ i → pos (inc D i - c))
    hin = sumZ-cong r (λ i i<r → cong (λ z → pos (z - c)) (agree i i<r))

  hinge-profile : (∀ k → k ℕ.≤ r → D k - sumZ k (λ _ → c) ≤ sumZ r (λ i → pos (inc D i - c)))
                × (∃ λ k → k ℕ.≤ r × D k - sumZ k (λ _ → c) ≡ sumZ r (λ i → pos (inc D i - c)))
  hinge-profile with hinge-max lam c dec r
  ... | up , k , k≤r , eq =
        (λ j j≤r → subst₂ _≤_ (part j j≤r) hin (up j j≤r)) ,
        k , k≤r , trans (sym (part k k≤r)) (trans eq hin)
