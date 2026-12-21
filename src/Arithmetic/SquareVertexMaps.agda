{-# OPTIONS --safe --without-K #-}
-- The four vertex maps of Eto, Theorem 7.8, as matrices over R[ε].
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values
-- of T_C"), pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Q = Fin (suc n). The nodes are a unit-separated list `as` of length L,
-- with the centre row of `Arithmetic.VandermondeInverse.N` fixed at index
-- 2n, as in `Arithmetic.SquareFilterSum.Nodes`. A source letter (h, i) is
-- `combine h i` and an output letter (h, v) is `combine h v`, outer index
-- first (the same quotient and remainder as `Arithmetic.SquareAlphabet`).
-- The output dimension is q·q and the input dimension is q·L.
--
-- The entry is the monomial of `Arithmetic.SquareMonomials.Diagonal` when
-- the two primary labels agree, and the zero polynomial otherwise. On a
-- match the a-leg has coefficient ω · ℓ^(n−h+v) and ε-degree 2hv, and the
-- a′-leg has coefficient ℓ^(n−v) and ε-degree 3n²−h²−2hv. The weight ω is
-- `N as sep centre i` and ℓ is `lookup as i`, the factors of
-- `Nodes.factorˡ`. Evaluating the monomial at ε recovers `a-entry` and
-- `a′-entry` (`a-hit`, `a′-hit`). A primary mismatch is the zero polynomial
-- (`a-miss`, `a′-miss`).
--
-- The diagonal (b, b′) is the same pair of matrices. `Diagonal′` renames
-- the labels to k, u₁, u₂, so `b-hit` and `b′-hit` are `a-hit` and `a′-hit`.
-- The five-leg contraction is not formed here.
--
-- The monomial is `Arithmetic.SquareCentrePolynomial.monomial`. The
-- evaluation identity is the list recurrence for a · ε^d.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareVertexMaps {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
  using (Carrier; _≈_; _*_; _+_; 0#; refl; sym; trans
       ; *-cong; +-cong; *-assoc; *-comm; *-identityʳ; +-identityʳ; +-identityˡ
       ; zeroʳ; reflexive; setoid)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.List.Base using (List; []; length; lookup)
open import Data.Nat.Base using (ℕ; zero; suc)
  renaming (_*_ to _ℕ*_; _+_ to _ℕ+_; _∸_ to _ℕ∸_; _<_ to _ℕ<_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; cong) renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Polynomial.ListRing R
  using (Poly; polyRing; eval; coeff; _≈ₚ_; ≈-refl; coeffs)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.VandermondeInverse R using (pw; N)
open import Arithmetic.SquareCentrePolynomial R using (monomial)
open import Arithmetic.SquareMonomials R using (module Diagonal; module Diagonal′)

private
  open import Relation.Binary.Reasoning.Setoid setoid

  -- eval (c · ε^d) ≈ c · ε^d, with ε^d the semiring power `pw`.
  monomial-value : ∀ c d ε → eval (monomial c d) ε ≈ c * pw ε d
  monomial-value c zero ε = begin
    c + ε * 0#       ≈⟨ +-cong refl (zeroʳ ε) ⟩
    c + 0#           ≈⟨ +-identityʳ c ⟩
    c                ≈⟨ sym (*-identityʳ c) ⟩
    c * pw ε zero    ∎
  monomial-value c (suc d) ε = begin
    0# + ε * eval (monomial c d) ε   ≈⟨ +-cong refl (*-cong refl (monomial-value c d ε)) ⟩
    0# + ε * (c * pw ε d)            ≈⟨ +-identityˡ _ ⟩
    ε * (c * pw ε d)                 ≈⟨ sym (*-assoc ε c (pw ε d)) ⟩
    (ε * c) * pw ε d                 ≈⟨ *-cong (*-comm ε c) refl ⟩
    (c * ε) * pw ε d                 ≈⟨ *-assoc c ε (pw ε d) ⟩
    c * pw ε (suc d)                 ∎

-- One square: nodes `as`, centre row at degree 2n, at least 4n + 1 nodes.
module Maps (as : List Carrier) (sep : Sep as) (n : ℕ)
            (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 ℕ* n)
            (enough : 4 ℕ* n ℕ< length as) where

  q : ℕ
  q = suc n

  L : ℕ
  L = length as

  -- The weight in `SquareFilterSum.Nodes.factorˡ` and `factorʳ`.
  ω : Fin L → Carrier
  ω i = N as sep centre i

  -- The node value `lookup as i` of that same factor.
  node : Fin L → Carrier
  node i = lookup as i

  ----------------------------------------------------------------------
  -- Amplitudes and ε-degrees, the two factors of `Diagonal.a-entry`
  -- and `a′-entry` at the primary label h and the output label v.

  a-amplitude : Fin q → Fin q → Fin L → Carrier
  a-amplitude h v i = ω i * pw (node i) ((n ℕ∸ toℕ h) ℕ+ toℕ v)

  a-degree : Fin q → Fin q → ℕ
  a-degree h v = 2 ℕ* toℕ h ℕ* toℕ v

  a′-amplitude : Fin q → Fin q → Fin L → Carrier
  a′-amplitude _ v i = pw (node i) (n ℕ∸ toℕ v)

  a′-degree : Fin q → Fin q → ℕ
  a′-degree h v = 3 ℕ* n ℕ* n ℕ∸ (toℕ h ℕ* toℕ h ℕ+ 2 ℕ* toℕ h ℕ* toℕ v)

  ----------------------------------------------------------------------
  -- A matrix that keeps `coefficient h v i · ε^(degree h v)` on a
  -- matching primary label and is zero otherwise. Decoding is `remQuot`.

  private
    module Leg
      (coefficient : Fin q → Fin q → Fin L → Carrier)
      (degree : Fin q → Fin q → ℕ) where

      matched : Fin q → Fin q → Fin L → Poly
      matched h v i = monomial (coefficient h v i) (degree h v)

      place : (hOut v hIn : Fin q) (i : Fin L) → Dec (hOut ≡ hIn) → Poly
      place hOut v hIn i (yes _) = matched hOut v i
      place hOut v hIn i (no _)  = []

      plain : (hOut v hIn : Fin q) (i : Fin L) → Poly
      plain hOut v hIn i = place hOut v hIn i (hOut ≟ hIn)

      M : Matrix (q ℕ* q) (q ℕ* L)
      M out inp =
        plain (proj₁ (remQuot {q} q out)) (proj₂ (remQuot {q} q out))
              (proj₁ (remQuot {q} L inp)) (proj₂ (remQuot {q} L inp))

      flat : ∀ hOut hIn v i →
        M (combine hOut v) (combine hIn i) ≡ plain hOut v hIn i
      flat hOut hIn v i =
        go (cong proj₁ out≡) (cong proj₂ out≡) (cong proj₁ in≡) (cong proj₂ in≡)
        where
        out≡ = remQuot-combine {q} {q} hOut v
        in≡  = remQuot-combine {q} {L} hIn i
        go : ∀ {h₀ v₀ h₁ i₀ h₀′ v₀′ h₁′ i₀′} →
          h₀ ≡ h₀′ → v₀ ≡ v₀′ → h₁ ≡ h₁′ → i₀ ≡ i₀′ →
          plain h₀ v₀ h₁ i₀ ≡ plain h₀′ v₀′ h₁′ i₀′
        go ≡-refl ≡-refl ≡-refl ≡-refl = ≡-refl

      on-match : ∀ h v i → plain h v h i ≡ matched h v i
      on-match h v i = body (h ≟ h)
        where
        body : (d : Dec (h ≡ h)) → place h v h i d ≡ matched h v i
        body (yes _) = ≡-refl
        body (no h≢h) = ⊥-elim (h≢h ≡-refl)

      on-miss : ∀ h h′ v i → h ≢ h′ → plain h v h′ i ≡ []
      on-miss h h′ v i h≢h′ = body (h ≟ h′)
        where
        body : (d : Dec (h ≡ h′)) → place h v h′ i d ≡ []
        body (yes h≡h′) = ⊥-elim (h≢h′ h≡h′)
        body (no _)    = ≡-refl

      matched-entry : ∀ h v i →
        M (combine h v) (combine h i) ≡ matched h v i
      matched-entry h v i = ≡-trans (flat h h v i) (on-match h v i)

      hit : ∀ h v i ε →
        eval (M (combine h v) (combine h i)) ε ≈
          coefficient h v i * pw ε (degree h v)
      hit h v i ε =
        trans (reflexive (cong (λ p → eval p ε) (matched-entry h v i)))
              (monomial-value (coefficient h v i) (degree h v) ε)

      miss : ∀ h h′ v i → h ≢ h′ →
        M (combine h v) (combine h′ i) ≈ₚ []
      miss h h′ v i h≢h′ = coeffs λ k →
        reflexive (cong (λ p → coeff p k)
          (≡-trans (flat h h′ v i) (on-miss h h′ v i h≢h′)))

    module AtA  = Leg a-amplitude  a-degree
    module AtA′ = Leg a′-amplitude a′-degree

  A : Matrix (q ℕ* q) (q ℕ* L)
  A = AtA.M

  A′ : Matrix (q ℕ* q) (q ℕ* L)
  A′ = AtA′.M

  -- Decoded match: the entry is the monomial of the amplitude and degree.
  a-matched : ∀ h v i →
    A (combine h v) (combine h i) ≡ monomial (a-amplitude h v i) (a-degree h v)
  a-matched = AtA.matched-entry

  a′-matched : ∀ h v i →
    A′ (combine h v) (combine h i) ≡ monomial (a′-amplitude h v i) (a′-degree h v)
  a′-matched = AtA′.matched-entry

  -- Evaluating that monomial at ε recovers `Diagonal.a-entry`.
  a-hit : ∀ h v i ε →
    eval (A (combine h v) (combine h i)) ε ≈
      Diagonal.a-entry n (toℕ h) (ω i) (node i) ε (toℕ v)
  a-hit = AtA.hit

  a′-hit : ∀ h v i ε →
    eval (A′ (combine h v) (combine h i)) ε ≈
      Diagonal.a′-entry n (toℕ h) (node i) ε (toℕ v)
  a′-hit = AtA′.hit

  -- Decoded mismatch: the entry is the zero polynomial.
  a-miss : ∀ h h′ v i → h ≢ h′ → A (combine h v) (combine h′ i) ≈ₚ []
  a-miss = AtA.miss

  a′-miss : ∀ h h′ v i → h ≢ h′ → A′ (combine h v) (combine h′ i) ≈ₚ []
  a′-miss = AtA′.miss

  ----------------------------------------------------------------------
  -- The second diagonal. `Diagonal′.b-entry` is `Diagonal.a-entry`
  -- with the primary label renamed, so the matrices and the proofs
  -- are the ones above.

  B : Matrix (q ℕ* q) (q ℕ* L)
  B = A

  B′ : Matrix (q ℕ* q) (q ℕ* L)
  B′ = A′

  b-hit : ∀ k u i ε →
    eval (B (combine k u) (combine k i)) ε ≈
      Diagonal′.b-entry n (toℕ k) (ω i) (node i) ε (toℕ u)
  b-hit = a-hit

  b′-hit : ∀ k u i ε →
    eval (B′ (combine k u) (combine k i)) ε ≈
      Diagonal′.b′-entry n (toℕ k) (node i) ε (toℕ u)
  b′-hit = a′-hit

  b-miss : ∀ k k′ u i → k ≢ k′ → B (combine k u) (combine k′ i) ≈ₚ []
  b-miss = a-miss

  b′-miss : ∀ k k′ u i → k ≢ k′ → B′ (combine k u) (combine k′ i) ≈ₚ []
  b′-miss = a′-miss
