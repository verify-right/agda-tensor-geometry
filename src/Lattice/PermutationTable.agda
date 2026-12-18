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
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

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
  abstract
    row-sum : ∀ i → i < n → sumTo n (w R i) ≡ 1
    row-sum i i<n = +-cancelʳ-≡ (R (suc i) 0) _ _ (trans a1 r0≡)
      where
      S r0 r1 : ℕ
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
        where
        i<n′ : i < n
        i<n′ = i<n

sumTo-cong : ∀ k {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → sumTo k f ≡ sumTo k g
sumTo-cong zero e = refl
sumTo-cong (suc k) e = cong₂ _+_ (sumTo-cong k e) (e k)

sumTo-cong-< : ∀ k {f g : ℕ → ℕ} → (∀ i → i < k → f i ≡ g i) → sumTo k f ≡ sumTo k g
sumTo-cong-< zero e = refl
sumTo-cong-< (suc k) e = cong₂ _+_ (sumTo-cong-< k (λ i p → e i (≤-trans p (n≤1+n k)))) (e k ≤-refl)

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
abstract
  col-sum : ∀ {n R} → Table n R → ∀ j → j < n → sumTo n (λ i → w R i j) ≡ 1
  col-sum {n} {R} T j j<n = trans (sumTo-cong n (λ i → sym (w-flip R i j))) (row-sum (flip-table T) j j<n)

------------------------------------------------------------------------
-- A natural-number sequence with sum 1 has exactly one nonzero term.

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Nat.Properties using (_≟_; <-irrefl; m<n⇒n≢m)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec)
import Relation.Binary.Definitions

-- If a sum of naturals is 0, each term is 0.
sumTo-zero : ∀ k {f} → sumTo k f ≡ 0 → ∀ j → j < k → f j ≡ 0
sumTo-zero (suc k) {f} e j (s≤s j≤k) with +-eq0 (sumTo k f) (f k) e
  where
  +-eq0 : ∀ x y → x + y ≡ 0 → x ≡ 0 × y ≡ 0
  +-eq0 zero zero refl = refl , refl
sumTo-zero (suc k) {f} e j (s≤s j≤k) | sk0 , fk0 with j ≟ k
... | yes refl = fk0
... | no j≢k = sumTo-zero k sk0 j (Data.Nat.Properties.≤∧≢⇒< j≤k j≢k)

-- a + b = 1.
sum-one : ∀ x y → x + y ≡ 1 → (x ≡ 1 × y ≡ 0) ⊎ (x ≡ 0 × y ≡ 1)
sum-one zero (suc zero) refl = inj₂ (refl , refl)
sum-one (suc zero) zero refl = inj₁ (refl , refl)

-- sumTo k f = 1 gives a unique index j < k with f j = 1; all other terms vanish.
abstract
  unit : ∀ k f → sumTo k f ≡ 1 → Σ ℕ λ j → j < k × f j ≡ 1 × (∀ b → b < k → b ≢ j → f b ≡ 0)
  unit zero f ()
  unit (suc k) f e with sum-one (sumTo k f) (f k) e
  ... | inj₁ (s1 , f0) with unit k f s1
  ...   | j , j<k , fj , other = j , Data.Nat.Properties.m<n⇒m<1+n j<k , fj , go
    where
    go : ∀ b → b < suc k → b ≢ j → f b ≡ 0
    go b b<sk b≢j with b ≟ k
    ... | yes refl = f0
    ... | no b≢k = other b (Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred b<sk) b≢k) b≢j
  unit (suc k) f e | inj₂ (s0 , f1) = k , ≤-refl , f1 , go
    where
    go : ∀ b → b < suc k → b ≢ k → f b ≡ 0
    go b b<sk b≢k = sumTo-zero k s0 b (Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred b<sk) b≢k)

bit : ∀ {P : Set} → Dec P → ℕ
bit (yes _) = 1
bit (no _) = 0

bit-yes : ∀ {P : Set} (d : Dec P) → P → bit d ≡ 1
bit-yes (yes _) _ = refl
bit-yes (no np) p = ⊥-elim (np p)

bit-no : ∀ {P : Set} (d : Dec P) → ¬ P → bit d ≡ 0
bit-no (yes p) np = ⊥-elim (np p)
bit-no (no _) _ = refl

ind : ℕ → ℕ → ℕ
ind b j = bit (b ≟ j)

lt : ℕ → ℕ → ℕ
lt j k = bit (j Data.Nat.Properties.<? k)

lt-yes : ∀ {j k} → j < k → lt j k ≡ 1
lt-yes p = bit-yes _ p

lt-no : ∀ {j k} → ¬ (j < k) → lt j k ≡ 0
lt-no np = bit-no _ np

ind-yes : ∀ {b j} → b ≡ j → ind b j ≡ 1
ind-yes e = bit-yes _ e

ind-no : ∀ {b j} → b ≢ j → ind b j ≡ 0
ind-no ne = bit-no _ ne

-- [j < k+1] = [j < k] unless j = k.
-- Σ_{b<k} [b = j] = [j < k].
step : ∀ j k → lt j k + ind k j ≡ lt j (suc k)
step j k with Data.Nat.Properties.<-cmp j k
... | Relation.Binary.Definitions.tri< j<k _ _ = trans (cong₂ _+_ (lt-yes j<k) (ind-no (λ e → <-irrefl (sym e) j<k))) (sym (lt-yes (Data.Nat.Properties.m<n⇒m<1+n j<k)))
... | Relation.Binary.Definitions.tri≈ _ j≡k _ = trans (cong₂ _+_ (lt-no (<-irrefl j≡k)) (ind-yes (sym j≡k)))
      (sym (lt-yes (subst (_< suc k) (sym j≡k) (Data.Nat.Properties.n<1+n k))))
  where open import Relation.Binary.PropositionalEquality using (subst)
... | Relation.Binary.Definitions.tri> _ _ k<j = trans (cong₂ _+_ (lt-no (Data.Nat.Properties.<-asym k<j)) (ind-no (λ e → <-irrefl e k<j)))
      (sym (lt-no (λ q → Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.≤-pred q) k<j)))

prefix-ind : ∀ k j → sumTo k (λ b → ind b j) ≡ lt j k
prefix-ind zero j = sym (lt-no {j} {0} (λ ()))
prefix-ind (suc k) j = trans (cong (_+ ind k j) (prefix-ind k j)) (step j k)

------------------------------------------------------------------------
-- The permutation of a flag table, and R as its rank table.
--
-- Row i of w is the indicator of one column u(i) < n. Then R(i, j) counts the rows a ≥ i with u(a) ≥ j.

module _ {n R} (T : Table n R) where
  open Table T

  private
    choose : ∀ i → i < n → Σ ℕ λ j → j < n × w R i j ≡ 1 × (∀ b → b < n → b ≢ j → w R i b ≡ 0)
    choose i i<n = unit n (w R i) (row-sum T i i<n)

  u : ∀ i → i < n → ℕ
  u i i<n = Data.Product.Base.proj₁ (choose i i<n)

  u<n : ∀ i (i<n : i < n) → u i i<n < n
  u<n i i<n = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (choose i i<n))

  w-ind : ∀ i (i<n : i < n) b → b < n → w R i b ≡ ind b (u i i<n)
  w-ind i i<n b b<n = go (b ≟ u i i<n)
    where
    spec = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (choose i i<n))
    go : Dec (b ≡ u i i<n) → w R i b ≡ ind b (u i i<n)
    go (yes e) = trans (cong (w R i) e) (trans (Data.Product.Base.proj₁ spec) (sym (ind-yes e)))
    go (no ne) = trans (Data.Product.Base.proj₂ spec b b<n ne) (sym (ind-no ne))

  -- u is injective: two rows with the same column would give that column sum ≥ 2.
  u-injective : ∀ i i′ (p : i < n) (p′ : i′ < n) → u i p ≡ u i′ p′ → i ≡ i′
  u-injective i i′ p p′ e with i ≟ i′
  ... | yes q = q
  ... | no i≢i′ = ⊥-elim (i≢i′ (trans (pick i p (one i p refl)) (sym (pick i′ p′ (one i′ p′ (sym e))))))
    where
    j = u i p
    one : ∀ a (q : a < n) → u a q ≡ j → w R a j ≡ 1
    one a q eq = trans (w-ind a q j (u<n i p)) (ind-yes (sym eq))
    colunit = unit n (λ a → w R a j) (col-sum T j (u<n i p))
    k = Data.Product.Base.proj₁ colunit
    others = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ colunit))
    pick : ∀ a → a < n → w R a j ≡ 1 → a ≡ k
    pick a q h with a ≟ k
    ... | yes r = r
    ... | no ne with trans (sym h) (others a q ne)
    ...   | ()

  -- R(i, k) = R(i+1, k) + [k ≤ u(i)]: by induction from R(n, k) = 0, R(i, k) counts the rows a ≥ i with u(a) ≥ k.
  rank-step : ∀ i (i<n : i < n) k → k ≤ n → R i k + lt (u i i<n) k ≡ 1 + R (suc i) k
  rank-step i i<n k k≤n = +-cancelʳ-≡ (R (suc i) 0) _ _ (trans left-side (sym right-side))
    where
    S : ℕ
    S = sumTo k (w R i)
    S-lt : S ≡ lt (u i i<n) k
    S-lt = trans (sumTo-cong-< k (λ b b<k → w-ind i i<n b (≤-trans b<k k≤n))) (prefix-ind k (u i i<n))
    r0 : R i 0 ≡ 1 + R (suc i) 0
    r0 = +-cancelʳ-≡ i _ _ (trans (left i (≤-trans (n≤1+n i) i<n))
           (trans (sym (left (suc i) i<n)) (solve 2 (λ x j → x :+ (con 1 :+ j) := (con 1 :+ x) :+ j) refl (R (suc i) 0) i)))
    tele : S + R i k + R (suc i) 0 ≡ R i 0 + R (suc i) k
    tele = row-telescope T i i<n k k≤n
    left-side : (R i k + lt (u i i<n) k) + R (suc i) 0 ≡ R i 0 + R (suc i) k
    left-side = trans (cong (λ x → (R i k + x) + R (suc i) 0) (sym S-lt))
                      (trans (cong (_+ R (suc i) 0) (+-comm (R i k) S)) tele)
    right-side : (1 + R (suc i) k) + R (suc i) 0 ≡ R i 0 + R (suc i) k
    right-side = trans (solve 2 (λ x y → (con 1 :+ x) :+ y := (con 1 :+ y) :+ x) refl (R (suc i) k) (R (suc i) 0))
                       (cong (_+ R (suc i) k) (sym r0))
