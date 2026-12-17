{-# OPTIONS --safe --without-K #-}
-- Count cokernels by dividing the ambient order by the image order.
open import Data.Nat.Base using (ℕ; suc; _^_; _+_; _*_; _∸_; _≤_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.ModularCokernel (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

import Data.Nat.Properties as N
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.List.Base using (length)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Smith; Result; smith; no-rows; no-cols; zeros; pivot)
open import NumberTheory.Valuation q using (p)
open import Arithmetic.Profile using (excess)
open import Arithmetic.SmithDefect using (loss; loss-balance)
open import Arithmetic.SmithImage q prime using (valuations; image-count)
open import Arithmetic.MatrixImage (+ (p ^ k)) using (Count; count)
open import Arithmetic.ResidueColumns (p ^ k) {{N.m^n≢0 p k}}
open import Group.ExactIndex using (Order; order)
import Group.FiniteQuotient
import Group.ImageQuotient

module Quot {m n} (A : Matrix m n) = Group.ImageQuotient (R.group n) (residues m) (reduce A)

Cokernel : ∀ {m n} → Matrix m n → ℕ → Set
Cokernel A = Order (Quot.quotient A)

private
  divide : ∀ {m n h d} {A : Matrix m n} → .{{nz : Data.Nat.Base.NonZero h}} → Count A h →
    h * d ≡ (p ^ k) ^ m → Cokernel A d
  divide {m} {n} {h} {d} {A} {{nz}} (count f cover unique) eq =
    subst (Cokernel A) (N.*-cancelˡ-≡ C.size d h {{nz}} (trans C.product (sym eq))) C.quotient-order
    where
    hit : ∀ X → ∃ λ i → R._≈_ m (A · X) (A · f i)
    hit X = let i , e = cover X in i , to {X = A · X} {Y = A · f i} e
    sep : ∀ i j → R._≈_ m (A · f i) (A · f j) → i ≡ j
    sep i j e = unique i j (from {X = A · f i} {Y = A · f j} e)
    module C = Group.FiniteQuotient.Cosets (R.group n) (residues m) (reduce A) (cardinality m) f hit sep

  rows : ∀ {m n} {D : Matrix m n} (s : Smith D) → length (valuations s) ≤ m
  rows (no-rows _) = Data.Nat.Base.z≤n
  rows (no-cols _) = Data.Nat.Base.z≤n
  rows (zeros _ _) = Data.Nat.Base.z≤n
  rows (pivot _ _ _ _ s) = Data.Nat.Base.s≤s (rows s)

defect : ∀ {m n} {A : Matrix m n} → Result A → ℕ
defect {m} r = let a = valuations (Result.normal r) in loss a k + (m ∸ length a) * k

balance : ∀ {m n} {A : Matrix m n} (r : Result A) →
  excess (valuations (Result.normal r)) k + defect r ≡ k * m
balance {m} r = trans (sym (N.+-assoc (excess a k) (loss a k) b))
  (trans (cong (_+ b) (trans (N.+-comm (excess a k) (loss a k)) (loss-balance a k)))
    (trans (sym (N.*-distribʳ-+ k (length a) (m ∸ length a)))
      (trans (cong (_* k) (N.m+[n∸m]≡n (rows (Result.normal r)))) (N.*-comm m k))))
  where
  a = valuations (Result.normal r)
  b = (m ∸ length a) * k

cokernel : ∀ {m n} {A : Matrix m n} (r : Result A) → Cokernel A (p ^ defect r)
cokernel {m} {A = A} r = divide {A = A} {{N.m^n≢0 p (excess (valuations (Result.normal r)) k)}} (image-count k r)
  (trans (sym (N.^-distribˡ-+-* p (excess (valuations (Result.normal r)) k) (defect r)))
    (trans (cong (p ^_) (balance r)) (sym (N.^-*-assoc p k m))))

import Group.IndexSequence
open import Group.ExactIndex using (positive)
open import Data.Nat.Base using (s≤s; z≤n)

-- The correction factor is positive. Dropping it bounds the composite
-- cokernel by the product of the two individual cokernels.
module Composition {l m n} (A : Matrix m n) (B : Matrix l m) where
  private
    module S = Group.IndexSequence (R.group n) (residues m) (residues l) (reduce A) (reduce B)

    reassociate : ∀ {h} → Cokernel (B · A) h → Order S.Target.quotient h
    reassociate (order f cover uniq) = order f hit sep
      where
      import Data.Integer.Base as ZI
      hit : ∀ Y → ∃ λ i → S.Target._∼_ Y (f i)
      hit Y = let i , X , W , e = cover Y in i , X , W ,
        λ a b → trans (e a b) (cong (λ z → (+ (p ^ k) ZI.* W a b) ZI.+ z) (cong (ZI._+ f i a b) (·-assoc B A X a b)))
      sep : ∀ i j → S.Target._∼_ (f i) (f j) → i ≡ j
      sep i j (X , W , e) = uniq i j (X , W ,
        λ a b → trans (e a b) (cong (λ z → (+ (p ^ k) ZI.* W a b) ZI.+ z) (cong (ZI._+ f j a b) (sym (·-assoc B A X a b)))))

  bound : ∀ {i j h} → Cokernel A i → Cokernel B j → Cokernel (B · A) h → h ≤ j * i
  bound {h = h} a b c = N.≤-trans (N.m≤m*n h I.correction-index {{positive I.representatives}})
    (N.≤-reflexive I.index-law)
    where module I = S.Indices a (reassociate c) b

  subadditive : ∀ (a : Result A) (b : Result B) (c : Result (B · A)) →
    defect c ≤ defect b + defect a
  subadditive a b c = N.≮⇒≥ λ lt →
    N.<⇒≱ (N.^-monoʳ-< p (s≤s (s≤s z≤n)) lt)
      (N.≤-trans (bound (cokernel a) (cokernel b) (cokernel c))
        (N.≤-reflexive (sym (N.^-distribˡ-+-* p (defect b) (defect a)))))

-- With a pivot in every output row there are no free output coordinates.
FullRows : ∀ {m n} {A : Matrix m n} → Result A → Set
FullRows {m} r = length (valuations (Result.normal r)) ≡ m

truncated : ∀ {m n} {A : Matrix m n} → Result A → ℕ
truncated r = loss (valuations (Result.normal r)) k

full-defect : ∀ {m n} {A : Matrix m n} (r : Result A) → FullRows r → defect r ≡ truncated r
full-defect {m} r e = trans (cong (λ b → truncated r + b * k)
  (trans (cong (m ∸_) e) (N.n∸n≡0 m))) (N.+-identityʳ (truncated r))

full-cokernel : ∀ {m n} {A : Matrix m n} (r : Result A) → FullRows r → Cokernel A (p ^ truncated r)
full-cokernel {A = A} r e = subst (Cokernel A) (cong (p ^_) (full-defect r e)) (cokernel r)

-- The composite needs no separate full-row certificate.
truncated-subadditive : ∀ {l m n} {A : Matrix m n} {B : Matrix l m}
  (a : Result A) (b : Result B) (c : Result (B · A)) → FullRows a → FullRows b →
  truncated c ≤ truncated b + truncated a
truncated-subadditive {l} {A = A} {B} a b c x y =
  N.≤-trans (N.m≤m+n (truncated c) ((l ∸ length (valuations (Result.normal c))) * k))
    (N.≤-trans (Composition.subadditive A B a b c)
      (N.+-mono-≤ (N.≤-reflexive (full-defect b y)) (N.≤-reflexive (full-defect a x))))
