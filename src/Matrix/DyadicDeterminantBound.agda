{-# OPTIONS --safe --without-K #-}
-- Lower bound for the determinant of a dyadic rank-≤R matrix plus a 2^q-divisible perturbation.
--
-- Setting. B₀ = Z₀ + G₀ is s × s over ℚ.  For b, q ∈ ℕ:
--   * 2^b·Z₀ = M is an integer matrix (`ι M i j = 2^b · Z₀ i j`),
--   * G₀ = 2^q·G with G integral,
--   * Z₀ has determinantal rank ρ over ℚ (`Arithmetic.RationalRank.Rank`), ρ ≤ R.
-- Then 2^b·B₀ = M + 2^(b+q)·G, and for D = det B₀ ≠ 0
--     2^(q·s) ≤ 2^((b+q)·R) · |D|  in ℚ,    2^(q·s)·2^(b·s) ≤ 2^((b+q)·R) · |det (2^b B₀)|  in ℕ  (cleared form).
-- Equivalently |D| ≥ 2^(q·s − (b+q)·R). The two forms agree because det (2^b B₀) = 2^(b·s)·D (`det-scaled`,
-- `det-det-rational`).
--
-- Proof. `Matrix.DeterminantDivisibility.det-lower-bound` for M = U·V (U, V from `Matrix.RankFactorization`) and
-- perturbation 2^(b+q)·G gives 2^(t(s∸r)) ≤ |det (2^b B₀)|, t = b+q, r = ρ the rank of ι M (rank is unchanged by
-- the scalar 2^b: `rank-scale`). Multiply by 2^(t·r) and use t(s∸r) + t·r = t·s when r ≤ s, and 1 ≤ |det| otherwise.
-- A larger R only weakens the bound (`dyadic-bound`). The integral factorization costs nothing extra: 2^b·Z₀ itself
-- is factored over ℤ (Smith normal form), so b is not enlarged.
-- Reference: Arithmetic Tensor Geometry (OpenAI), Thm 2.1 step 3; Gantmacher, Theory of Matrices I, Ch. I §2.
module Matrix.DyadicDeterminantBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ∣_∣)
import Data.Rational.Base as ℚB
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (mkℚᵘ; *≤*; *<*)
import Data.Rational.Unnormalised.Properties as UP
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (¬_)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; injective)
open import Matrix.Determinant.Hom ZP.+-*-commutativeRing QP.+-*-commutativeRing
  ι isRingHomomorphism using (det-hom)
import Arithmetic.IntegerRational as IR
open import Arithmetic.RationalRank using (Rank; unique)
open import Matrix.DeterminantDivisibility using (Perturbed; det-lower-bound)
open import Matrix.RankFactorization using (rank-factorization)
open import Arithmetic.DiagonalNecessity using (pw)

------------------------------------------------------------------------
-- (a) The embedding ι : ℤ → ℚ on powers of 2

2ⁿ : ℕ → ℚ
2ⁿ n = ι (+ (2 ^ n))

private
  ι-mono : ∀ {a b} → a ≤ b → ι (+ a) ℚB.≤ ι (+ b)
  ι-mono {a} {b} le = QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ a) 0)))
    (UP.≤-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ b) 0)))
      (*≤* (subst₂ ℤ._≤_ (sym (ZP.*-identityʳ (+ a))) (sym (ZP.*-identityʳ (+ b))) (ℤ.+≤+ le)))))

  ι-pos : ∀ {a} → 0 ℕ.< a → ℚB.0ℚ ℚB.< ι (+ a)
  ι-pos {a} lt = QP.toℚᵘ-cancel-< (UP.<-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ 0) 0)))
    (UP.<-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ a) 0)))
      (*<* (subst₂ ℤ._<_ (sym (ZP.*-identityʳ (+ 0))) (sym (ZP.*-identityʳ (+ a))) (ℤ.+<+ lt)))))

  -- ι (+ n) ℚ.* is multiplicative on ℕ.
  ι-*ℕ : ∀ a b → ι (+ (a * b)) ≡ ι (+ a) ℚB.* ι (+ b)
  ι-*ℕ a b = trans (cong ι (ZP.pos-* a b)) (IR.*-homo (+ a) (+ b))

  abs-ι : ∀ z → ∣ ι z ∣ ≡ ι (+ ℤ.∣ z ∣)
  abs-ι z = QP.toℚᵘ-injective (UP.≃-trans (QP.toℚᵘ-homo-∣-∣ (ι z))
    (UP.≃-trans (UP.∣-∣-cong (QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)))
      (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ ℤ.∣ z ∣) 0)))))

  2ⁿ-pos : ∀ n → ℚB.0ℚ ℚB.< 2ⁿ n
  2ⁿ-pos n = ι-pos (NP.m^n>0 2 n)

  2ⁿ-+ : ∀ m n → 2ⁿ (m + n) ≡ 2ⁿ m ℚB.* 2ⁿ n
  2ⁿ-+ m n = trans (cong (λ e → ι (+ e)) (NP.^-distribˡ-+-* 2 m n)) (ι-*ℕ (2 ^ m) (2 ^ n))

2ⁿ-add : ∀ m n → 2ⁿ (m + n) ≡ 2ⁿ m ℚB.* 2ⁿ n
2ⁿ-add = 2ⁿ-+

2ⁿ-mono : ∀ {m n} → m ≤ n → 2ⁿ m ℚB.≤ 2ⁿ n
2ⁿ-mono le = ι-mono (NP.^-monoʳ-≤ 2 le)

2ⁿ-positive : ∀ n → ℚB.0ℚ ℚB.< 2ⁿ n
2ⁿ-positive = 2ⁿ-pos

------------------------------------------------------------------------
-- (b) Determinant of a scalar multiple

private
  ∏-const : ∀ n c → DQ.∏ {n} (λ _ → ι (+ c)) ≡ ι (+ (c ^ n))
  ∏-const zero c = refl
  ∏-const (suc n) c = trans (cong (ι (+ c) ℚB.*_) (∏-const n c)) (sym (ι-*ℕ c (c ^ n)))

-- det (2^b·B₀) = 2^(b·s)·det B₀ over ℚ.
det-scaled : ∀ {s} b (B₀ : Fin s → Fin s → ℚ) →
  DQ.det (λ i j → 2ⁿ b ℚB.* B₀ i j) ≡ 2ⁿ (b * s) ℚB.* DQ.det B₀
det-scaled {s} b B₀ = trans (DQ.det-row-scale (λ _ → 2ⁿ b) B₀)
  (cong (ℚB._* DQ.det B₀) (trans (∏-const s (2 ^ b))
    (cong (λ e → ι (+ e)) (NP.^-*-assoc 2 b s))))

module _ {s R : ℕ} (b q : ℕ) (U : Matrix s R) (V : Matrix R s) (G : Matrix s s)
  (B₀ : Fin s → Fin s → ℚ)
  (scaled : ∀ i j → 2ⁿ b ℚB.* B₀ i j ≡ ι (Perturbed (b + q) U V G i j))
  where

  -- ι (det (U·V + 2^(b+q)·G)) = 2^(b·s)·det B₀.
  det-det-rational : ι (det (Perturbed (b + q) U V G)) ≡ 2ⁿ (b * s) ℚB.* DQ.det B₀
  det-det-rational = trans (det-hom (Perturbed (b + q) U V G))
    (trans (DQ.det-cong (λ i j → sym (scaled i j))) (det-scaled b B₀))

  private
    N : ℕ
    N = ℤ.∣ det (Perturbed (b + q) U V G) ∣

    -- ι N = 2^(b·s)·|det B₀|.
    ι-N : ι (+ N) ≡ 2ⁿ (b * s) ℚB.* ∣ DQ.det B₀ ∣
    ι-N = trans (sym (abs-ι (det (Perturbed (b + q) U V G))))
      (trans (cong ∣_∣ det-det-rational)
        (trans (QP.∣p*q∣≡∣p∣*∣q∣ (2ⁿ (b * s)) (DQ.det B₀))
          (cong (ℚB._* ∣ DQ.det B₀ ∣) (abs-ι (+ (2 ^ (b * s)))))))

    -- Natural-number arithmetic.
    exp-eq : R ≤ s → q * s + b * s ≡ (b + q) * R + (b + q) * (s ∸ R)
    exp-eq R≤s = begin
      q * s + b * s ≡⟨ sym (NP.*-distribʳ-+ s q b) ⟩
      (q + b) * s ≡⟨ cong (_* s) (NP.+-comm q b) ⟩
      (b + q) * s ≡⟨ cong ((b + q) *_) (sym (NP.m+[n∸m]≡n R≤s)) ⟩
      (b + q) * (R + (s ∸ R)) ≡⟨ NP.*-distribˡ-+ (b + q) R (s ∸ R) ⟩
      (b + q) * R + (b + q) * (s ∸ R) ∎
      where open ≡-Reasoning

    arith : ∀ {n} → 2 ^ ((b + q) * (s ∸ R)) ≤ n → 2 ^ (q * s) * 2 ^ (b * s) ≤ 2 ^ ((b + q) * R) * n
    arith {n} h with NP.≤-total R s
    ... | inj₁ R≤s = subst (_≤ 2 ^ ((b + q) * R) * n) (sym eq) (NP.*-monoʳ-≤ (2 ^ ((b + q) * R)) h)
      where
      eq : 2 ^ (q * s) * 2 ^ (b * s) ≡ 2 ^ ((b + q) * R) * 2 ^ ((b + q) * (s ∸ R))
      eq = trans (sym (NP.^-distribˡ-+-* 2 (q * s) (b * s)))
        (trans (cong (2 ^_) (exp-eq R≤s)) (NP.^-distribˡ-+-* 2 ((b + q) * R) ((b + q) * (s ∸ R))))
    ... | inj₂ s≤R = NP.≤-trans big (NP.*-monoʳ-≤ (2 ^ ((b + q) * R)) one≤n)
      where
      one≤n : 1 ≤ n
      one≤n = NP.≤-trans (NP.m^n>0 2 ((b + q) * (s ∸ R))) h
      big : 2 ^ (q * s) * 2 ^ (b * s) ≤ 2 ^ ((b + q) * R) * 1
      big = subst₂ _≤_ (NP.^-distribˡ-+-* 2 (q * s) (b * s)) (sym (NP.*-identityʳ _))
        (NP.^-monoʳ-≤ 2 (NP.≤-trans (NP.≤-reflexive e) (NP.*-monoʳ-≤ (b + q) s≤R)))
        where
        e : q * s + b * s ≡ (b + q) * s
        e = trans (sym (NP.*-distribʳ-+ s q b)) (cong (_* s) (NP.+-comm q b))

  -- Cleared form: 2^(q·s)·2^(b·s) ≤ 2^((b+q)·R)·|det (2^b B₀)|.
  cleared-bound : ¬ (det (Perturbed (b + q) U V G) ≡ + 0) →
    2 ^ (q * s) * 2 ^ (b * s) ≤ 2 ^ ((b + q) * R) * ℤ.∣ det (Perturbed (b + q) U V G) ∣
  cleared-bound ne = arith (det-lower-bound (b + q) U V G ne)

  -- det (2^b B₀) ≠ 0 from det B₀ ≠ 0.
  det-nonzero : DQ.det B₀ ≢ 0ℚ → ¬ (det (Perturbed (b + q) U V G) ≡ + 0)
  det-nonzero nz e = nz (QP.∣p∣≡0⇒p≡0 _ (QP.≤-antisym ≤0 (QP.0≤∣p∣ _)))
    where
    pos : ℚB.Positive (2ⁿ (b * s))
    pos = ℚB.positive (2ⁿ-pos (b * s))
    zero-eq : 2ⁿ (b * s) ℚB.* ∣ DQ.det B₀ ∣ ≡ 0ℚ
    zero-eq = trans (sym ι-N) (cong (λ z → ι (+ ℤ.∣ z ∣)) e)
    ≤0 : ∣ DQ.det B₀ ∣ ℚB.≤ 0ℚ
    ≤0 = QP.*-cancelˡ-≤-pos (2ⁿ (b * s)) {{pos}}
      (subst (2ⁿ (b * s) ℚB.* ∣ DQ.det B₀ ∣ ℚB.≤_) (sym (QP.*-zeroʳ (2ⁿ (b * s)))) (QP.≤-reflexive zero-eq))

  -- The ℚ form: 2^(q·s) ≤ 2^((b+q)·R)·|det B₀|.
  dyadic-bound : DQ.det B₀ ≢ 0ℚ → 2ⁿ (q * s) ℚB.≤ 2ⁿ ((b + q) * R) ℚB.* ∣ DQ.det B₀ ∣
  dyadic-bound nz = QP.*-cancelˡ-≤-pos (2ⁿ (b * s)) {{ℚB.positive (2ⁿ-pos (b * s))}} rearranged
    where
    nat : 2 ^ (q * s) * 2 ^ (b * s) ≤ 2 ^ ((b + q) * R) * N
    nat = cleared-bound (det-nonzero nz)
    cast : 2ⁿ (q * s) ℚB.* 2ⁿ (b * s) ℚB.≤ 2ⁿ ((b + q) * R) ℚB.* (2ⁿ (b * s) ℚB.* ∣ DQ.det B₀ ∣)
    cast = subst₂ ℚB._≤_ (ι-*ℕ (2 ^ (q * s)) (2 ^ (b * s)))
      (trans (ι-*ℕ (2 ^ ((b + q) * R)) N) (cong (2ⁿ ((b + q) * R) ℚB.*_) ι-N)) (ι-mono nat)
    rearranged : 2ⁿ (b * s) ℚB.* 2ⁿ (q * s) ℚB.≤ 2ⁿ (b * s) ℚB.* (2ⁿ ((b + q) * R) ℚB.* ∣ DQ.det B₀ ∣)
    rearranged = subst₂ ℚB._≤_ (QP.*-comm (2ⁿ (q * s)) (2ⁿ (b * s))) (swap (2ⁿ ((b + q) * R)) (2ⁿ (b * s)) ∣ DQ.det B₀ ∣) cast
      where
      swap : ∀ x y z → x ℚB.* (y ℚB.* z) ≡ y ℚB.* (x ℚB.* z)
      swap x y z = trans (sym (QP.*-assoc x y z)) (trans (cong (ℚB._* z) (QP.*-comm x y)) (QP.*-assoc y x z))
