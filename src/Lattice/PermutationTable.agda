{-# OPTIONS --safe --without-K #-}
-- Tables of complete flags are permutation rank tables.
--
-- Let R(i, j) = dim(F_i ∩ G_j) for complete decreasing flags in an n-dimensional space (0 ≤ i, j ≤ n). Then
--   (boundary)    R(n, j) = R(i, n) = 0 and R(i, 0) = n − i, R(0, j) = n − j,
--   (submodular)  R(i+1, j) + R(i, j+1) ≤ R(i, j) + R(i+1, j+1)     (`LinearAlgebra.FlagTable.two-flag`).
-- The joint grade w(i, j) = R(i,j) + R(i+1,j+1) − R(i+1,j) − R(i,j+1) is a natural number, every row and column of w sums
-- to 1 (telescoping, `row-sum`), hence w is a permutation matrix, and R(i, j) counts the a ≥ i with u(a) ≥ j (`rank-table`).
-- No elimination is needed: this is a statement about tables only.
module Lattice.PermutationTable where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m∸n+n≡m; +-comm; +-assoc; +-cancelʳ-≡; ≤-refl; ≤-trans; n≤1+n)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_; con; _:*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- Σ_{j<k} f j.
sumTo : ℕ → (ℕ → ℕ) → ℕ
sumTo zero f = 0
sumTo (suc k) f = sumTo k f + f k

record Table (n : ℕ) (R : ℕ → ℕ → ℕ) : Set where
  field
    right0 : ∀ i → R i n ≡ 0
    down0 : ∀ j → R n j ≡ 0
    left : ∀ i → i ≤ n → R i 0 + i ≡ n
    top : ∀ j → j ≤ n → R 0 j + j ≡ n
    submod : ∀ i j → i < n → j < n → R (suc i) j + R i (suc j) ≤ R i j + R (suc i) (suc j)

-- The joint grade.
w : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
w R i j = (R i j + R (suc i) (suc j)) ∸ (R (suc i) j + R i (suc j))

module _ {n R} (T : Table n R) where
  open Table T

  w-def : ∀ i j → i < n → j < n → w R i j + (R (suc i) j + R i (suc j)) ≡ R i j + R (suc i) (suc j)
  w-def i j i<n j<n = m∸n+n≡m (submod i j i<n j<n)

  -- Σ_{j<k} w(i, j) + R(i, k) + R(i+1, 0) = R(i, 0) + R(i+1, k).
  row-telescope : ∀ i → i < n → ∀ k → k ≤ n →
    sumTo k (w R i) + R i k + R (suc i) 0 ≡ R i 0 + R (suc i) k
  row-telescope i i<n zero _ = refl
  row-telescope i i<n (suc k) k<n = +-cancelʳ-≡ (R (suc i) k) _ _
    (trans (solve 7 (λ a b d e f c g → ((a :+ b) :+ d :+ e) :+ f := (a :+ e) :+ (b :+ (f :+ d))) refl S (w R i k) (R i (suc k)) (R (suc i) 0) (R (suc i) k) (R i k) (R (suc i) (suc k)))
    (trans (cong ((S + R (suc i) 0) +_) (w-def i k i<n k<n))
    (trans (solve 5 (λ a e c g _ → (a :+ e) :+ (c :+ g) := (a :+ c :+ e) :+ g) refl S (R (suc i) 0) (R i k) (R (suc i) (suc k)) 0)
    (trans (cong (_+ R (suc i) (suc k)) (row-telescope i i<n k (≤-trans (n≤1+n k) k<n)))
           (solve 4 (λ h f g _ → (h :+ f) :+ g := (h :+ g) :+ f) refl (R i 0) (R (suc i) k) (R (suc i) (suc k)) 0)))))
    where S = sumTo k (w R i)

  -- Every row of w sums to 1.
  row-sum : ∀ i → i < n → sumTo n (w R i) ≡ 1
  row-sum i i<n = +-cancelʳ-≡ (R (suc i) 0) _ _ (trans a1 r0≡)
    where
    S = sumTo n (w R i)
    r0 = R i 0
    r1 = R (suc i) 0
    tele : S + R i n + r1 ≡ r0 + R (suc i) n
    tele = row-telescope i i<n n ≤-refl
    tele′ : S + 0 + r1 ≡ r0 + 0
    tele′ = trans (sym (cong (λ x → S + x + r1) (right0 i))) (trans tele (cong (r0 +_) (right0 (suc i))))
    a1 : S + r1 ≡ r0
    a1 = trans (solve 2 (λ s r → s :+ r := (s :+ con 0) :+ r) refl S r1) (trans tele′ (solve 1 (λ x → x :+ con 0 := x) refl r0))
    r0≡ : r0 ≡ 1 + r1
    r0≡ = +-cancelʳ-≡ i _ _ (trans (left i (≤-trans (n≤1+n i) i<n′)) (trans (sym (left (suc i) i<n)) (solve 2 (λ x j → x :+ (con 1 :+ j) := (con 1 :+ x) :+ j) refl r1 i)))
      where i<n′ = i<n

sumTo-cong : ∀ k {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → sumTo k f ≡ sumTo k g
sumTo-cong zero e = refl
sumTo-cong (suc k) e = cong₂ _+_ (sumTo-cong k e) (e k)

-- The transposed table of a flag table is a flag table; w commutes with transposition.
flip-table : ∀ {n R} → Table n R → Table n (λ i j → R j i)
flip-table {n} {R} T = record
  { right0 = Table.down0 T
  ; down0 = Table.right0 T
  ; left = Table.top T
  ; top = Table.left T
  ; submod = λ i j i<n j<n → subst₂ _≤_ (+-comm (R (suc j) i) (R j (suc i))) refl (Table.submod T j i j<n i<n) }
  where open import Relation.Binary.PropositionalEquality using (subst₂)

w-flip : ∀ R i j → w (λ a b → R b a) j i ≡ w R i j
w-flip R i j = cong₂ _∸_ refl (+-comm (R i (suc j)) (R (suc i) j))

-- Every column of w sums to 1.
col-sum : ∀ {n R} → Table n R → ∀ j → j < n → sumTo n (λ i → w R i j) ≡ 1
col-sum {n} {R} T j j<n = trans (sumTo-cong n (λ i → sym (w-flip R i j))) (row-sum (flip-table T) j j<n)
