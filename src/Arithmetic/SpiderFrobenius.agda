{-# OPTIONS --safe --without-K #-}
-- The special commutative Frobenius algebra on the basis Fin q.
--
-- Over a commutative semiring R, with the identity matrix entry δ = Matrix.Base.I,
--   copy      Δ : q → q ⊗ q,   Δ(eᵢ) = eᵢ ⊗ eᵢ,   entry Δ i (j , k) = δ(i,j) δ(i,k)
--   merge     μ = Δᵀ : q ⊗ q → q,                  entry μ (j , k) i = Δ i (j , k)
--   unit      η : 1 → q,   η = Σᵢ eᵢ,              entry η i = 1#
--   counit    ε : q → 1,   ε(eᵢ) = 1,              entry ε i = 1#.
-- Every law is an entrywise identity between finite sums, over every commutative semiring and
-- every q (q = 0 included).  Matrices act on column vectors; "A then B" is Σ_mid A · B.
--
-- This is the algebraic form of the "copy" or "spider" structure of the diagonal tensor.
-- Reference: A. Carboni, R. F. C. Walters, "Cartesian bicategories I", J. Pure Appl. Algebra 49
-- (1987), 11-32 (special commutative Frobenius structure on every object of a cartesian category,
-- here Mat(R)'s basis object with its diagonal and codiagonal); B. Coecke, D. Pavlovic,
-- "Quantum measurements without sums", https://arxiv.org/abs/quant-ph/0608035 .
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SpiderFrobenius {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; 0#; 1#; refl; sym; trans; *-cong; semiring; *-identityˡ; *-identityʳ; zeroˡ; *-commutativeMonoid)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Matrix.Base semiring using (I; sum; sum-cong-≋; delta-left; delta-right)
open import Arithmetic.SquareStar semiring using (I-diag; I-off)
open import Algebra.Solver.CommutativeMonoid *-commutativeMonoid using (solve; _⊕_; id; _⊜_)


------------------------------------------------------------------------
-- Generators

Δ : ∀ {q} → Fin q → Fin q × Fin q → Carrier
Δ i (j , k) = I i j * I i k

μ : ∀ {q} → Fin q × Fin q → Fin q → Carrier
μ (j , k) i = Δ i (j , k)

η ε : ∀ {q} → Fin q → Carrier
η _ = 1#
ε _ = 1#

------------------------------------------------------------------------
-- Identity-entry lemmas

-- δ(a,b) δ(b,c) = δ(a,b) δ(a,c).
I-chain : ∀ {q} (a b c : Fin q) → I a b * I b c ≈ I a b * I a c
I-chain a b c with a ≟ b
... | yes e = *-cong refl (reflexive′ e)
  where reflexive′ : a ≡ b → I b c ≈ I a c
        reflexive′ ≡.refl = refl
... | no ne = trans (*-cong (I-off ne) refl) (trans (zeroˡ _) (sym (trans (*-cong (I-off ne) refl) (zeroˡ _))))

-- δ(j,i)² = δ(i,j).
I-idem : ∀ {q} (i j : Fin q) → I j i * I j i ≈ I i j
I-idem i j with i ≟ j
... | yes ≡.refl = trans (*-cong (I-diag i) (I-diag i)) (trans (*-identityˡ 1#) (sym (I-diag i)))
... | no ne = trans (*-cong (I-off (λ e → ne (≡.sym e))) refl) (trans (zeroˡ _) (sym (I-off ne)))

-- Summing a label out against a delta.
pickˡ : ∀ {q} (i : Fin q) (f : Fin q → Carrier) {g : Fin q → Carrier} →
  (∀ a → g a ≈ I i a * f a) → sum g ≈ f i
pickˡ i f eq = trans (sum-cong-≋ eq) (delta-left i f)

pickʳ : ∀ {q} (j : Fin q) (f : Fin q → Carrier) {g : Fin q → Carrier} →
  (∀ a → g a ≈ f a * I a j) → sum g ≈ f j
pickʳ j f eq = trans (sum-cong-≋ eq) (delta-right j f)

------------------------------------------------------------------------
-- Laws.  Each left-hand side is an explicit composite: a sum over the
-- intermediate labels.  The common value is a product of delta entries.

-- Coassociativity: (Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ, both equal to the triple diagonal.
coassoc-left : ∀ {q} (i j k l : Fin q) →
  sum {q} (λ a → sum {q} (λ b → Δ i (a , b) * (Δ a (j , k) * I b l))) ≈ I i j * (I i k * I i l)
coassoc-left i j k l =
  trans (sum-cong-≋ (λ a → pickˡ i (λ b → (I i a * (I a j * I a k)) * I b l)
           (λ b → solve 5 (λ x y z w v → (x ⊕ y) ⊕ ((z ⊕ w) ⊕ v) ⊜ y ⊕ ((x ⊕ (z ⊕ w)) ⊕ v))
                        refl (I i a) (I i b) (I a j) (I a k) (I b l))))
  (trans (pickˡ i (λ a → (I a j * I a k) * I i l)
           (λ a → solve 4 (λ x z w u → (x ⊕ (z ⊕ w)) ⊕ u ⊜ x ⊕ ((z ⊕ w) ⊕ u)) refl (I i a) (I a j) (I a k) (I i l)))
         (solve 3 (λ x y z → (x ⊕ y) ⊕ z ⊜ x ⊕ (y ⊕ z)) refl (I i j) (I i k) (I i l)))

coassoc-right : ∀ {q} (i j k l : Fin q) →
  sum {q} (λ a → sum {q} (λ b → Δ i (a , b) * (I a j * Δ b (k , l)))) ≈ I i j * (I i k * I i l)
coassoc-right i j k l =
  trans (sum-cong-≋ (λ a → pickˡ i (λ b → (I i a * I a j) * (I b k * I b l))
           (λ b → solve 5 (λ x y z w v → (x ⊕ y) ⊕ (z ⊕ (w ⊕ v)) ⊜ y ⊕ ((x ⊕ z) ⊕ (w ⊕ v)))
                        refl (I i a) (I i b) (I a j) (I b k) (I b l))))
  (pickˡ i (λ a → I a j * (I i k * I i l))
     (λ a → solve 4 (λ x z m n → (x ⊕ z) ⊕ (m ⊕ n) ⊜ x ⊕ (z ⊕ (m ⊕ n))) refl (I i a) (I a j) (I i k) (I i l)))

-- Associativity of the merge: μ ∘ (μ ⊗ id) = μ ∘ (id ⊗ μ), both equal to the triple diagonal.
assoc-left : ∀ {q} (j k l i : Fin q) →
  sum {q} (λ a → μ (j , k) a * μ (a , l) i) ≈ I i j * (I i k * I i l)
assoc-left j k l i =
  trans (pickˡ i (λ a → (I a j * I a k) * I i l)
          (λ a → solve 4 (λ z w x u → (z ⊕ w) ⊕ (x ⊕ u) ⊜ x ⊕ ((z ⊕ w) ⊕ u)) refl (I a j) (I a k) (I i a) (I i l)))
        (solve 3 (λ x y z → (x ⊕ y) ⊕ z ⊜ x ⊕ (y ⊕ z)) refl (I i j) (I i k) (I i l))

assoc-right : ∀ {q} (j k l i : Fin q) →
  sum {q} (λ a → μ (k , l) a * μ (j , a) i) ≈ I i j * (I i k * I i l)
assoc-right j k l i =
  trans (pickˡ i (λ a → (I a k * I a l) * I i j)
          (λ a → solve 4 (λ z w y x → (z ⊕ w) ⊕ (y ⊕ x) ⊜ x ⊕ ((z ⊕ w) ⊕ y)) refl (I a k) (I a l) (I i j) (I i a)))
        (solve 3 (λ k′ l′ j′ → (k′ ⊕ l′) ⊕ j′ ⊜ j′ ⊕ (k′ ⊕ l′)) refl (I i k) (I i l) (I i j))

-- Commutativity.
Δ-comm : ∀ {q} (i j k : Fin q) → Δ i (j , k) ≈ Δ i (k , j)
Δ-comm i j k = solve 2 (λ x y → x ⊕ y ⊜ y ⊕ x) refl (I i j) (I i k)

μ-comm : ∀ {q} (j k i : Fin q) → μ (j , k) i ≈ μ (k , j) i
μ-comm j k i = Δ-comm i j k

-- Unit and counit laws.
unit-left : ∀ {q} (j i : Fin q) → sum {q} (λ a → sum {q} (λ b → (η a * I b j) * μ (a , b) i)) ≈ I i j
unit-left j i =
  trans (trans (sum-cong-≋ (λ a → pickʳ j (λ b → η a * (I i a * I i b))
            (λ b → solve 4 (λ e v x y → (e ⊕ v) ⊕ (x ⊕ y) ⊜ (e ⊕ (x ⊕ y)) ⊕ v) refl (η a) (I b j) (I i a) (I i b))))
        (pickˡ i (λ a → η a * I i j)
            (λ a → solve 3 (λ e x u → e ⊕ (x ⊕ u) ⊜ x ⊕ (e ⊕ u)) refl (η a) (I i a) (I i j))))
        (*-identityˡ _)

unit-right : ∀ {q} (j i : Fin q) → sum {q} (λ a → sum {q} (λ b → (I a j * η b) * μ (a , b) i)) ≈ I i j
unit-right j i =
  trans (trans (sum-cong-≋ (λ a → pickˡ i (λ b → (I a j * η b) * I i a)
            (λ b → solve 4 (λ v e x y → (v ⊕ e) ⊕ (x ⊕ y) ⊜ y ⊕ ((v ⊕ e) ⊕ x)) refl (I a j) (η b) (I i a) (I i b))))
        (pickʳ j (λ a → η i * I i a)
            (λ a → solve 3 (λ v e x → (v ⊕ e) ⊕ x ⊜ (e ⊕ x) ⊕ v) refl (I a j) (η i) (I i a))))
        (*-identityˡ _)

counit-left : ∀ {q} (i j : Fin q) → sum {q} (λ a → sum {q} (λ b → Δ i (a , b) * (ε a * I b j))) ≈ I i j
counit-left i j =
  trans (trans (sum-cong-≋ (λ a → pickʳ j (λ b → (I i a * I i b) * ε a)
            (λ b → solve 4 (λ x y e v → (x ⊕ y) ⊕ (e ⊕ v) ⊜ ((x ⊕ y) ⊕ e) ⊕ v) refl (I i a) (I i b) (ε a) (I b j))))
        (pickˡ i (λ a → ε a * I i j)
            (λ a → solve 3 (λ x u e → (x ⊕ u) ⊕ e ⊜ x ⊕ (e ⊕ u)) refl (I i a) (I i j) (ε a))))
        (*-identityˡ _)

counit-right : ∀ {q} (i j : Fin q) → sum {q} (λ a → sum {q} (λ b → Δ i (a , b) * (I a j * ε b))) ≈ I i j
counit-right i j =
  trans (trans (sum-cong-≋ (λ a → pickˡ i (λ b → I i a * (I a j * ε b))
            (λ b → solve 4 (λ x y v e → (x ⊕ y) ⊕ (v ⊕ e) ⊜ y ⊕ (x ⊕ (v ⊕ e))) refl (I i a) (I i b) (I a j) (ε b))))
        (pickʳ j (λ a → I i a * ε i)
            (λ a → solve 3 (λ x v e → x ⊕ (v ⊕ e) ⊜ (x ⊕ e) ⊕ v) refl (I i a) (I a j) (ε i))))
        (*-identityʳ _)

-- Frobenius law: (μ ⊗ id) ∘ (id ⊗ Δ) = Δ ∘ μ, both equal to the quadruple diagonal.
frobenius-left : ∀ {q} (j k l m : Fin q) →
  sum {q} (λ c → sum {q} (λ a → sum {q} (λ b → (I c j * Δ k (a , b)) * (μ (c , a) l * I b m))))
  ≈ I l j * (I l k * I l m)
frobenius-left j k l m =
  trans (sum-cong-≋ (λ c →
    trans (sum-cong-≋ (λ a → pickˡ k (λ b → ((I c j * I k a) * (I l c * I l a)) * I b m)
            (λ b → solve 6 (λ p x y r s t → (p ⊕ (x ⊕ y)) ⊕ ((r ⊕ s) ⊕ t) ⊜ y ⊕ (((p ⊕ x) ⊕ (r ⊕ s)) ⊕ t))
                      refl (I c j) (I k a) (I k b) (I l c) (I l a) (I b m))))
          (pickˡ k (λ a → (I c j * (I l c * I l a)) * I k m)
            (λ a → solve 5 (λ p x r s u → ((p ⊕ x) ⊕ (r ⊕ s)) ⊕ u ⊜ x ⊕ ((p ⊕ (r ⊕ s)) ⊕ u))
                      refl (I c j) (I k a) (I l c) (I l a) (I k m)))))
  (trans (pickˡ l (λ c → (I c j * I l k) * I k m)
            (λ c → solve 4 (λ p r w u → (p ⊕ (r ⊕ w)) ⊕ u ⊜ r ⊕ ((p ⊕ w) ⊕ u)) refl (I c j) (I l c) (I l k) (I k m)))
  (trans (solve 3 (λ x y z → (x ⊕ y) ⊕ z ⊜ x ⊕ (y ⊕ z)) refl (I l j) (I l k) (I k m))
         (*-cong refl (I-chain l k m))))

frobenius-right : ∀ {q} (j k l m : Fin q) →
  sum {q} (λ c → μ (j , k) c * Δ c (l , m)) ≈ I l j * (I l k * I l m)
frobenius-right j k l m =
  trans (pickʳ l (λ c → (I c j * I c k) * I c m)
          (λ c → solve 4 (λ p q′ r s → (p ⊕ q′) ⊕ (r ⊕ s) ⊜ ((p ⊕ q′) ⊕ s) ⊕ r) refl (I c j) (I c k) (I c l) (I c m)))
        (solve 3 (λ x y z → (x ⊕ y) ⊕ z ⊜ x ⊕ (y ⊕ z)) refl (I l j) (I l k) (I l m))

-- Speciality: μ ∘ Δ = id.
special : ∀ {q} (i j : Fin q) → sum {q} (λ a → sum {q} (λ b → Δ i (a , b) * μ (a , b) j)) ≈ I i j
special i j =
  trans (trans (sum-cong-≋ (λ a → pickˡ i (λ b → I i a * (I j a * I j b))
            (λ b → solve 4 (λ x y u v → (x ⊕ y) ⊕ (u ⊕ v) ⊜ y ⊕ (x ⊕ (u ⊕ v))) refl (I i a) (I i b) (I j a) (I j b))))
        (pickˡ i (λ a → I j a * I j i) (λ a → refl)))
        (I-idem i j)
