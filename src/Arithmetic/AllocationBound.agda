{-# OPTIONS --safe --without-K #-}
-- Column form of the allocation bound for the three lines
-- A = (1,0), B = (0,1), C = (1,1) of a two-site frame.
--
-- Fix an integer matrix V with r rows. Each of k selected columns s
-- carries an original column col(s) of V and a line lin(s). The
-- expanded matrix has rows indexed by pairs (j , a), j < r, a < 2,
-- and entry V j (col s) · lin(s)ₐ. For any k expanded rows ρ,
--
--   |minor| ≤ ∏ₛ Σⱼ |V j (col s)|        (`minor-bound`),
--
-- and `allocation-bound` is the case k = 2r with all rows.
-- Columns may repeat and lines may be chosen freely. Proof: flip the
-- sign of every second coordinate. The lines become the grounded or
-- ordinary edges (ground→(j,0)), ((j,1)→ground), ((j,1)→(j,0)) of a
-- graph with one ground vertex, so `MixedEdgeDeterminant.mixed-bound`
-- (Cauchy–Binet with totally unimodular incidence minors) applies.
module Arithmetic.AllocationBound where

open import Data.Nat.Base as Nat using (ℕ; _*_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Integer.Base as Z using (ℤ; ∣_∣; 0ℤ; 1ℤ; -_)
import Data.Integer.Properties as IP
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; quotient; remainder)
import Data.Fin.Properties as F
open import Data.Vec.Base using (tabulate)
open import Data.Product.Base using (_,_; uncurry; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)
import Matrix.Base as Mat
open Mat IP.+-*-semiring using (Matrix; sum; sum-cong-≋)
open import Matrix.IncidenceMinors using (Injection; δ; hit; miss)
import Matrix.IncidenceUnitMinored
import Data.Fin.Base
import Matrix.Determinant
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; ∏; det-column-scale)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.MixedEdgeDeterminant using (mix; mixed-bound)
open import Algebra.Morphism.Construct.Identity using (isRingHomomorphism)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)
open import Data.Vec.Base using (map)
open import Data.Sum.Base using (inj₁; inj₂)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Matrix.Adjugate IP.+-*-commutativeRing using (repeated-rows)
open import Algebra.Bundles using (CommutativeRing)
private
  module Id = Matrix.IncidenceUnitMinored IP.+-*-commutativeRing (λ x → x)
    (isRingHomomorphism (CommutativeRing.rawRing IP.+-*-commutativeRing) refl)

private
  δ-suc : ∀ {n} → (l x : Fin n) → δ (suc l) (suc x) ≡ δ l x
  δ-suc {n} l x = go (l F.≟ x)
    where
    go : Dec (l ≡ x) → δ (suc l) (suc x) ≡ δ l x
    go (yes eq) = trans (hit {m = Nat.suc n} (cong suc eq)) (sym (hit {m = n} eq))
    go (no ne) = trans (miss {m = Nat.suc n} (λ eq → ne (F.suc-injective eq))) (sym (miss {m = n} ne))

  sum-zero : ∀ {n} (x : Fin n → ℤ) → (∀ j → x j ≡ 0ℤ) → sum x ≡ 0ℤ
  sum-zero {Nat.zero} x h = refl
  sum-zero {Nat.suc n} x h = cong₂ Z._+_ (h zero) (sum-zero (λ j → x (suc j)) (λ j → h (suc j)))

  sum-δ : ∀ {n} (x : Fin n → ℤ) (j₀ : Fin n) → sum (λ j → x j Z.* δ j₀ j) ≡ x j₀
  sum-δ {Nat.suc n} x zero = trans
    (cong₂ Z._+_ (trans (cong (x zero Z.*_) (hit {m = Nat.suc n} {i = zero} {j = zero} refl)) (IP.*-identityʳ (x zero)))
      (sum-zero _ (λ j → trans (cong (x (suc j) Z.*_) (miss {m = Nat.suc n} {i = zero} {j = suc j} (λ ()))) (IP.*-zeroʳ (x (suc j))))))
    (IP.+-identityʳ (x zero))
  sum-δ {Nat.suc n} x (suc j₀) = trans
    (cong₂ Z._+_ (trans (cong (x zero Z.*_) (miss {m = Nat.suc n} {i = suc j₀} {j = zero} (λ ()))) (IP.*-zeroʳ (x zero)))
      (trans (sum-cong-≋ (λ j → cong (x (suc j) Z.*_) (δ-suc j₀ j))) (sum-δ (λ j → x (suc j)) j₀)))
    (IP.+-identityˡ (x (suc j₀)))

  abs-∏ : ∀ {k} (x : Fin k → ℤ) → (∀ i → ∣ x i ∣ ≡ 1) → ∣ ∏ x ∣ ≡ 1
  abs-∏ {Nat.zero} x h = refl
  abs-∏ {Nat.suc k} x h = trans (IP.abs-* (x zero) (∏ (λ i → x (suc i))))
    (cong₂ _*_ (h zero) (abs-∏ (λ i → x (suc i)) (λ i → h (suc i))))

  swap : ∀ a b c → a Z.* (b Z.* c) ≡ (a Z.* c) Z.* b
  swap a b c = trans (cong (a Z.*_) (IP.*-comm b c)) (sym (IP.*-assoc a c b))

data Line : Set where
  lineA lineB lineC : Line

vec : Line → Fin 2 → ℤ
vec lineA zero = 1ℤ
vec lineA (suc zero) = 0ℤ
vec lineB zero = 0ℤ
vec lineB (suc zero) = 1ℤ
vec lineC _ = 1ℤ

private
  sgn : Fin 2 → ℤ
  sgn zero = 1ℤ
  sgn (suc zero) = - 1ℤ

  -- Each line, after the sign flip, is a difference of two coordinate
  -- indicators (one of them possibly absent).
  d00 : δ {2} zero zero ≡ 1ℤ
  d00 = hit {m = 2} {i = zero} {j = zero} refl
  d01 : δ {2} zero (suc zero) ≡ 0ℤ
  d01 = miss {m = 2} {i = zero} {j = suc zero} (λ ())
  d10 : δ {2} (suc zero) zero ≡ 0ℤ
  d10 = miss {m = 2} {i = suc zero} {j = zero} (λ ())
  d11 : δ {2} (suc zero) (suc zero) ≡ 1ℤ
  d11 = hit {m = 2} {i = suc zero} {j = suc zero} refl

  neg : ∀ Q → - Q ≡ Q Z.* - 1ℤ
  neg Q = sym (trans (IP.*-comm Q (- 1ℤ)) (IP.-1*i≡-i Q))

  finA : ∀ Q (a : Fin 2) → Q Z.* δ a zero Z.- 0ℤ ≡ Q Z.* (vec lineA a Z.* sgn a)
  finA Q zero = trans (IP.+-identityʳ _) (cong (Q Z.*_) d00)
  finA Q (suc zero) = trans (IP.+-identityʳ _) (cong (Q Z.*_) d10)
  finB : ∀ Q (a : Fin 2) → 0ℤ Z.- Q Z.* δ a (suc zero) ≡ Q Z.* (vec lineB a Z.* sgn a)
  finB Q zero = trans (IP.+-identityˡ _)
    (trans (cong -_ (trans (cong (Q Z.*_) d01) (IP.*-zeroʳ Q))) (sym (IP.*-zeroʳ Q)))
  finB Q (suc zero) = trans (IP.+-identityˡ _)
    (trans (cong -_ (trans (cong (Q Z.*_) d11) (IP.*-identityʳ Q))) (neg Q))
  finC : ∀ Q (a : Fin 2) → Q Z.* δ a zero Z.- Q Z.* δ a (suc zero) ≡ Q Z.* (vec lineC a Z.* sgn a)
  finC Q zero = trans (cong₂ Z._-_ (trans (cong (Q Z.*_) d00) (IP.*-identityʳ Q))
    (trans (cong (Q Z.*_) d01) (IP.*-zeroʳ Q))) (trans (IP.+-identityʳ Q) (sym (IP.*-identityʳ Q)))
  finC Q (suc zero) = trans (cong₂ Z._-_ (trans (cong (Q Z.*_) d10) (IP.*-zeroʳ Q))
    (trans (cong (Q Z.*_) d11) (IP.*-identityʳ Q))) (trans (IP.+-identityˡ (- Q)) (neg Q))

module _ {r m k : ℕ} (V : Matrix r m) (col : Fin k → Fin m)
         (lin : Fin k → Line) where

  -- Rows of `frame` are the selected columns; its columns are the
  -- expanded rows.
  frame : Matrix k (r * 2)
  frame s l = V (quotient 2 l) (col s) Z.* vec (lin s) (remainder {r} 2 l)

  -- The square minor on the expanded rows ρ.
  minor : (Fin k → Fin (r * 2)) → Matrix k k
  minor ρ s t = frame s (ρ t)

  private
    R = r * 2

    slot : Fin r → Fin 2 → Fin (Nat.suc R)
    slot j a = suc (combine j a)

    srcL dstL : Fin r → Line → Fin (Nat.suc R)
    srcL j lineA = zero
    srcL j lineB = slot j (suc zero)
    srcL j lineC = slot j (suc zero)
    dstL j lineA = slot j zero
    dstL j lineB = zero
    dstL j lineC = slot j zero

    src dst : Fin r → Fin k → Fin (Nat.suc R)
    src j s = srcL j (lin s)
    dst j s = dstL j (lin s)

    w : Fin R → ℤ
    w l = sgn (remainder {r} 2 l)

    coeff : Matrix k r
    coeff s j = V j (col s)

    δ-zero : (l : Fin R) → δ (suc l) zero ≡ 0ℤ
    δ-zero l = miss {m = Nat.suc R} {i = suc l} {j = zero} (λ ())

    -- δ at a pair index factors through its two coordinates.
    δ-pair : (l : Fin R) (j : Fin r) (b : Fin 2) →
      δ l (combine j b) ≡ δ (quotient 2 l) j Z.* δ (remainder {r} 2 l) b
    δ-pair l j b = go (q F.≟ j) (a F.≟ b)
      where
      q = quotient 2 l
      a = remainder {r} 2 l
      inj : l ≡ combine j b → (q ≡ j) Data.Product.Base.× (a ≡ b)
      inj eq = F.combine-injective q a j b (trans (F.combine-remQuot {r} 2 l) eq)
      go : Dec (q ≡ j) → Dec (a ≡ b) → δ l (combine j b) ≡ δ q j Z.* δ a b
      go (yes e₁) (yes e₂) = trans
        (hit {m = R} {i = l} {j = combine j b} (trans (sym (F.combine-remQuot {r} 2 l)) (cong₂ combine e₁ e₂)))
        (sym (cong₂ Z._*_ (hit {m = r} e₁) (hit {m = 2} e₂)))
      go (no n₁) _ = trans (miss {m = R} (λ eq → n₁ (proj₁ (inj eq))))
        (sym (trans (cong (Z._* δ a b) (miss {m = r} n₁)) (IP.*-zeroˡ (δ a b))))
      go (yes _) (no n₂) = trans (miss {m = R} (λ eq → n₂ (proj₂ (inj eq))))
        (sym (trans (cong (δ q j Z.*_) (miss {m = 2} n₂)) (IP.*-zeroʳ (δ q j))))

    at : (l : Fin R) (j : Fin r) (b : Fin 2) →
      δ (suc l) (slot j b) ≡ δ (quotient 2 l) j Z.* δ (remainder {r} 2 l) b
    at l j b = trans (δ-suc {R} l (combine j b)) (δ-pair l j b)

    gen : ∀ j ℓ l → δ (suc l) (dstL j ℓ) Z.- δ (suc l) (srcL j ℓ)
        ≡ δ (quotient 2 l) j Z.* (vec ℓ (remainder {r} 2 l) Z.* w l)
    gen j lineA l = trans (cong₂ Z._-_ (at l j zero) (δ-zero l)) (finA (δ (quotient 2 l) j) (remainder {r} 2 l))
    gen j lineB l = trans (cong₂ Z._-_ (δ-zero l) (at l j (suc zero))) (finB (δ (quotient 2 l) j) (remainder {r} 2 l))
    gen j lineC l = trans (cong₂ Z._-_ (at l j zero) (at l j (suc zero))) (finC (δ (quotient 2 l) j) (remainder {r} 2 l))

    apply : ∀ (ρ : Fin k → Fin R) s t →
      mix coeff src dst (λ t → suc (ρ t)) s t ≡ frame s (ρ t) Z.* w (ρ t)
    apply ρ s t = let l = ρ t in trans (sum-cong-≋ (λ j → trans (cong (coeff s j Z.*_) (gen j (lin s) l))
                                            (swap (coeff s j) (δ (quotient 2 l) j) (vec (lin s) (remainder {r} 2 l) Z.* w l))))
      (trans (sum-δ (λ j → coeff s j Z.* (vec (lin s) (remainder {r} 2 l) Z.* w l)) (quotient 2 l))
        (sym (IP.*-assoc (coeff s (quotient 2 l)) (vec (lin s) (remainder {r} 2 l)) (w l))))

    abs-w : ∀ l → ∣ w l ∣ ≡ 1
    abs-w l with remainder {r} 2 l
    ... | zero = refl
    ... | suc zero = refl

    -- A repeated expanded row kills the minor.
    repeated : (ρ : Fin k → Fin R) → ∀ {i j} → i Data.Fin.Base.< j → ρ i ≡ ρ j →
      det (minor ρ) ≡ 0ℤ
    repeated ρ {i} {j} i<j e = trans (sym (det-transpose (minor ρ)))
      (trans (cong (λ rows → Matrix.Determinant.D IP.+-*-commutativeRing rows)
        (tabulate-∘ (λ l s → frame s l) ρ))
      (repeated-rows (λ l s → frame s l) (tabulate ρ) i<j
        (trans (lookup∘tabulate ρ i) (trans e (sym (lookup∘tabulate ρ j))))))

    injective-bound : (ρ : Fin k → Fin R) → Injection ρ →
      ∣ det (minor ρ) ∣ ≤ volume (tabulate coeff)
    injective-bound ρ iρ = N.≤-trans (N.≤-reflexive eq)
      (mixed-bound coeff src dst (λ t → suc (ρ t)) (λ e → iρ (F.suc-injective e)))
      where
      u : Fin k → ℤ
      u t = w (ρ t)
      eq : ∣ det (minor ρ) ∣ ≡ ∣ det (mix coeff src dst (λ t → suc (ρ t))) ∣
      eq = trans (sym (N.*-identityʳ _))
        (trans (cong (∣ det (minor ρ) ∣ *_) (sym (abs-∏ u (λ t → abs-w (ρ t)))))
          (trans (sym (IP.abs-* (det (minor ρ)) (∏ u)))
            (cong ∣_∣ (trans (sym (det-column-scale u (minor ρ))) (det-cong (λ s t → sym (apply ρ s t)))))))

  -- |minor| ≤ ∏ₛ Σⱼ |V j (col s)|.
  minor-bound : (ρ : Fin k → Fin (r * 2)) →
    ∣ det (minor ρ) ∣ ≤ volume (tabulate (λ s j → V j (col s)))
  minor-bound ρ with Id.split ρ
  ... | inj₁ (i , j , i<j , e) = subst (λ d → ∣ d ∣ ≤ volume (tabulate coeff))
    (sym (repeated ρ i<j e)) z≤n
  ... | inj₂ iρ = injective-bound ρ iρ

-- |det frame| ≤ ∏ₛ Σⱼ |V j (col s)|.
allocation-bound : ∀ {r m} (V : Matrix r m) (col : Fin (r * 2) → Fin m) (lin : Fin (r * 2) → Line) →
  ∣ det (frame V col lin) ∣ ≤ volume (tabulate (λ s j → V j (col s)))
allocation-bound V col lin = minor-bound V col lin (λ l → l)

-- Row weights: scaling row j of V by a j scales the expanded row
-- (j , a). With positive a j this bounds a minor under a weighted
-- column-sum hypothesis, after clearing denominators.
weighted-minor-bound : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → Line)
  (ρ : Fin k → Fin (r * 2)) (a : Fin r → ℤ) →
  ∣ det (minor V col lin ρ) ∣ * ∣ ∏ (λ t → a (quotient 2 (ρ t))) ∣
    ≤ volume (tabulate (λ s j → V j (col s) Z.* a j))
weighted-minor-bound {r} V col lin ρ a = N.≤-trans
  (N.≤-reflexive (trans (sym (IP.abs-* (det (minor V col lin ρ)) (∏ u)))
    (cong ∣_∣ (trans (sym (det-column-scale u (minor V col lin ρ)))
      (det-cong (λ s t → shift (quotient 2 (ρ t)) s t))))))
  (minor-bound (λ j i → V j i Z.* a j) col lin ρ)
  where
  u = λ t → a (quotient 2 (ρ t))
  shift : ∀ j s t → (V j (col s) Z.* vec (lin s) (remainder {r} 2 (ρ t))) Z.* a j
    ≡ (V j (col s) Z.* a j) Z.* vec (lin s) (remainder {r} 2 (ρ t))
  shift j s t = trans (IP.*-assoc (V j (col s)) _ (a j))
    (trans (cong (V j (col s) Z.*_) (IP.*-comm _ (a j))) (sym (IP.*-assoc (V j (col s)) (a j) _)))
