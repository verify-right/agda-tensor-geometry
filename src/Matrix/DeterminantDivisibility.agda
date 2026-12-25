{-# OPTIONS --safe --without-K #-}
-- Divisibility of the determinant of a low-rank matrix plus a highly divisible perturbation.
--
-- Let U be s × R, V be R × s and G be s × s over ℤ, and let t ∈ ℕ. The matrix M = U·V + 2^t·G is a rank-≤R
-- matrix perturbed by 2^t·G. Then
--     2^(t·(s − R)) ∣ det M                                                     (`det-divisible`)
-- and, if det M ≠ 0, 2^(t·(s − R)) ≤ |det M|                                    (`det-lower-bound`).
-- Proof. M = [U | 2^t·I]·[V ; G] (a product through ℤ^(R+s)). Cauchy–Binet (`Matrix.CauchyBinet.cauchy-binet`)
-- writes det M as a sum over increasing words S of length s in Fin (R+s) of (a minor of [V;G])·(the minor of
-- [U | 2^t·I] on the columns S). For increasing S the j-th letter is ≥ j, so every column j ≥ R of that minor is
-- a column of 2^t·I; the minor has column weights (0 for j < R, t for j ≥ R) and is divisible by 2^(t(s−R))
-- (`Arithmetic.DeterminantValuation.row-column-power`).
-- Use: B₀ = Z₀ + G₀ with Z₀ ∈ 2^(−b)ℤ of rank ≤ R and G₀ ∈ 2^q ℤ. With Z = 2^b·Z₀ = U·V and G = 2^(−q)·G₀
-- integral, 2^b·B₀ = Z + 2^(b+q)·G, so det (2^b B₀) is divisible by 2^((b+q)(s−R)).
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy formula).
module Matrix.DeterminantDivisibility where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_; _≤ᵇ_; _+_; _*_; _^_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as NDiv
open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Fin.Base as Fin using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m⇒∣m*n; ∣n⇒∣m*n; ∣⇒∣ᵤ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; I; delta-left; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong; box; rows-times) renaming (D to determinant)
open import Matrix.Determinant.Sign ZP.+-*-commutativeRing using (Increasing; increasing?)
open import Matrix.CauchyBinet ZP.+-*-commutativeRing using (cauchy-binet; restrict; increasing-weight)
open import Integer.SmithPrefix using (box-div)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.DeterminantValuation using (row-column-power)

------------------------------------------------------------------------
-- (a) Summation over Fin (m + n)

sum-split : ∀ m n (f : Fin (m + n) → ℤ) → sum f ≡ sum (λ i → f (i ↑ˡ n)) ℤ.+ sum (λ j → f (m ↑ʳ j))
sum-split zero n f = sym (ZP.+-identityˡ _)
sum-split (suc m) n f = trans (cong (λ z → f Fin.zero ℤ.+ z) (sum-split m n (λ i → f (Fin.suc i))))
  (sym (ZP.+-assoc (f Fin.zero) _ _))

------------------------------------------------------------------------
-- (b) The factorization M = [U | 2^t I] · [V ; G]

module _ {s R : ℕ} (t : ℕ) (U : Matrix s R) (V : Matrix R s) (G : Matrix s s) where

  Left : Matrix s (R + s)
  Left i k = [ U i , (λ j → pw 2 t ℤ.* I i j) ]′ (splitAt R k)

  Right : Matrix (R + s) s
  Right l j = [ (λ l′ → V l′ j) , (λ l′ → G l′ j) ]′ (splitAt R l)

  Perturbed : Matrix s s
  Perturbed i j = (U · V) i j ℤ.+ pw 2 t ℤ.* G i j

  Left-lo : ∀ i l → Left i (l ↑ˡ s) ≡ U i l
  Left-lo i l = cong [ U i , (λ j → pw 2 t ℤ.* I i j) ]′ (FP.splitAt-↑ˡ R l s)
  Left-hi : ∀ i l → Left i (R ↑ʳ l) ≡ pw 2 t ℤ.* I i l
  Left-hi i l = cong [ U i , (λ j → pw 2 t ℤ.* I i j) ]′ (FP.splitAt-↑ʳ R s l)
  Right-lo : ∀ l j → Right (l ↑ˡ s) j ≡ V l j
  Right-lo l j = cong [ (λ l′ → V l′ j) , (λ l′ → G l′ j) ]′ (FP.splitAt-↑ˡ R l s)
  Right-hi : ∀ l j → Right (R ↑ʳ l) j ≡ G l j
  Right-hi l j = cong [ (λ l′ → V l′ j) , (λ l′ → G l′ j) ]′ (FP.splitAt-↑ʳ R s l)

  factor : ∀ i j → (Left · Right) i j ≡ Perturbed i j
  factor i j = trans (sum-split R s (λ l → Left i l ℤ.* Right l j)) (cong₂ ℤ._+_ lo hi)
    where
    lo : sum (λ l → Left i (l ↑ˡ s) ℤ.* Right (l ↑ˡ s) j) ≡ (U · V) i j
    lo = sum-cong-≋ {R} (λ l → cong₂ ℤ._*_ (Left-lo i l) (Right-lo l j))
    hi : sum (λ l → Left i (R ↑ʳ l) ℤ.* Right (R ↑ʳ l) j) ≡ pw 2 t ℤ.* G i j
    hi = trans (sum-cong-≋ {s} (λ l → cong₂ ℤ._*_ (Left-hi i l) (Right-hi l j)))
      (trans (sum-cong-≋ {s} (λ l → ZP.*-assoc (pw 2 t) (I i l) (G l j)))
      (trans (sym (*-distribˡ-sum {s} (pw 2 t) (λ l → I i l ℤ.* G l j)))
             (cong (pw 2 t ℤ.*_) (delta-left i (λ l → G l j)))))

  -- Columns of `Left` from R on are multiples of 2^t.
  Left-hi-div : ∀ i (k : Fin (R + s)) → R ≤ toℕ k → pw 2 t ∣ Left i k
  Left-hi-div i k p = subst (λ e → pw 2 t ∣ [ U i , (λ j → pw 2 t ℤ.* I i j) ]′ e) (sym (FP.splitAt-≥ R k p))
    (divides (I i (Fin.reduce≥ k p)) (ZP.*-comm (pw 2 t) _))

------------------------------------------------------------------------
-- (c) Weights

-- The j-th letter of an increasing word is at least ℓ + j.
inc-lookup : ∀ {m d} ℓ (S : Vec (Fin m) d) → Increasing ℓ S → ∀ j → ℓ + toℕ j ≤ toℕ (lookup S j)
inc-lookup ℓ (a ∷ S) (le , inc) Fin.zero = subst (_≤ toℕ a) (sym (NP.+-identityʳ ℓ)) le
inc-lookup ℓ (a ∷ S) (le , inc) (Fin.suc j) = NP.≤-trans (NP.≤-reflexive (NP.+-suc ℓ (toℕ j)))
  (NP.≤-trans (ℕ.s≤s (NP.+-monoˡ-≤ (toℕ j) le)) (inc-lookup (suc (toℕ a)) S inc j))

colw : ℕ → ℕ → ℕ → ℕ
colw zero t j = t
colw (suc R) t zero = 0
colw (suc R) t (suc j) = colw R t j

colw-cases : ∀ R t n → ((R ≤ n) × (colw R t n ≡ t)) ⊎ (colw R t n ≡ 0)
colw-cases zero t n = inj₁ (ℕ.z≤n , refl)
colw-cases (suc R) t zero = inj₂ refl
colw-cases (suc R) t (suc n) with colw-cases R t n
... | inj₁ (le , e) = inj₁ (ℕ.s≤s le , e)
... | inj₂ e = inj₂ e

sumN-zero : ∀ n → sumN {n} (λ _ → 0) ≡ 0
sumN-zero zero = refl
sumN-zero (suc n) = sumN-zero n

sumN-colw : ∀ s R t → sumN {s} (λ j → colw R t (toℕ j)) ≡ t * (s ∸ R)
sumN-colw zero zero t = sym (NP.*-zeroʳ t)
sumN-colw zero (suc R) t = sym (NP.*-zeroʳ t)
sumN-colw (suc s) zero t = trans (cong (λ z → t + z) (sumN-colw s zero t)) (sym (NP.*-suc t s))
sumN-colw (suc s) (suc R) t = sumN-colw s R t

------------------------------------------------------------------------
-- (d) Each Cauchy–Binet term is divisible

entry : ∀ {s R} t (U : Matrix s R) (V : Matrix R s) (G : Matrix s s) (S : Vec (Fin (R + s)) s) → Increasing 0 S →
  ∀ i (j : Fin s) → pw 2 (0 + colw R t (toℕ j)) ∣ Left t U V G i (lookup S j)
entry {R = R} t U V G S inc i j with colw-cases R t (toℕ j)
... | inj₁ (le , e) = subst (λ c → pw 2 c ∣ Left t U V G i (lookup S j)) (sym e)
      (Left-hi-div t U V G i (lookup S j) (NP.≤-trans le (inc-lookup 0 S inc j)))
... | inj₂ e = subst (λ c → pw 2 c ∣ Left t U V G i (lookup S j)) (sym e) (divides (Left t U V G i (lookup S j)) (sym (ZP.*-identityʳ _)))

minor-divisible : ∀ {s R} t (U : Matrix s R) (V : Matrix R s) (G : Matrix s s) (S : Vec (Fin (R + s)) s) → Increasing 0 S →
  pw 2 (t * (s ∸ R)) ∣ determinant (map (restrict S) (tabulate (Left t U V G)))
minor-divisible {s} {R} t U V G S inc =
  subst (pw 2 (t * (s ∸ R)) ∣_) (cong determinant (tabulate-∘ (restrict S) (Left t U V G)))
    (subst (λ e → pw 2 e ∣ det Sub) total main)
  where
  Sub : Matrix s s
  Sub i j = Left t U V G i (lookup S j)
  main : pw 2 (sumN {s} (λ _ → 0) + sumN {s} (λ j → colw R t (toℕ j))) ∣ det Sub
  main = row-column-power 2 Sub (λ _ → 0) (λ j → colw R t (toℕ j))
    (λ i j → inj₂ (entry t U V G S inc i j))
  total : sumN {s} (λ _ → 0) + sumN {s} (λ j → colw R t (toℕ j)) ≡ t * (s ∸ R)
  total = trans (cong (λ z → z + sumN {s} (λ j → colw R t (toℕ j))) (sumN-zero s)) (sumN-colw s R t)

------------------------------------------------------------------------
-- (e) Combination

-- 2^(t(s−R)) ∣ det (U·V + 2^t·G).
det-divisible : ∀ {s R} t (U : Matrix s R) (V : Matrix R s) (G : Matrix s s) →
  pw 2 (t * (s ∸ R)) ∣ det (Perturbed t U V G)
det-divisible {s} {R} t U V G = subst (pw 2 (t * (s ∸ R)) ∣_) (sym eq) (box-div _ _ (λ S → term-div S (increasing? 0 S)))
  where
  rs = tabulate (Left t U V G)
  Bm = Right t U V G
  eq : det (Perturbed t U V G) ≡ _
  eq = trans (det-cong {s} (λ i j → sym (factor t U V G i j)))
       (trans (cong determinant (tabulate-∘ (λ r j → sum (λ l → r l ℤ.* Bm l j)) (Left t U V G)))
              (cauchy-binet rs Bm))
  term-div : ∀ S (d : Dec (Increasing 0 S)) →
    pw 2 (t * (s ∸ R)) ∣ (if does d then + 1 else + 0) ℤ.* (determinant (map Bm S) ℤ.* determinant (map (restrict S) rs))
  term-div S (yes inc) = ∣n⇒∣m*n (+ 1) (∣n⇒∣m*n (determinant (map Bm S)) (minor-divisible t U V G S inc))
  term-div S (no _) = divides (+ 0) (trans (ZP.*-zeroˡ (determinant (map Bm S) ℤ.* determinant (map (restrict S) rs))) (sym (ZP.*-zeroˡ (pw 2 (t * (s ∸ R))))))

-- Lower bound on the absolute value of a nonzero determinant.
det-lower-bound : ∀ {s R} t (U : Matrix s R) (V : Matrix R s) (G : Matrix s s) →
  ¬ (det (Perturbed t U V G) ≡ + 0) → 2 ^ (t * (s ∸ R)) ≤ ℤ.∣ det (Perturbed t U V G) ∣
det-lower-bound {s} {R} t U V G ne = NDiv.∣⇒≤ {{nz}} (∣⇒∣ᵤ (det-divisible t U V G))
  where
  nz : ℕ.NonZero ℤ.∣ det (Perturbed t U V G) ∣
  nz = ℕ.≢-nonZero (λ z → ne (ZP.∣n∣≡0⇒n≡0 z))
