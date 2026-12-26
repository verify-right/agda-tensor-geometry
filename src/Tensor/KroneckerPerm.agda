{-# OPTIONS --safe --without-K #-}
-- Kronecker products are associative, unital and commutative up to permutations of indices.
--
-- Matrices A : Matrix m n and B : Matrix m′ n′ are *permutation-equivalent*, `Perm A B`,
-- if there are bijections σ : Fin m ≃ Fin m′ and τ : Fin n ≃ Fin n′ with
-- A i j ≈ B (σ i) (τ j).  Dimensions may differ as numbers (only their bijection matters).
-- `Perm` is an equivalence, and the Kronecker product is a congruence for it:
--   Perm S S′ → Perm U U′ → Perm (S ⊗ U) (S′ ⊗ U′)               (`Perm-⊗`)
-- Indices of S ⊗ U are packed pairs `combine x u`, so the three monoidal laws are
-- reindexings of Fin ((m*p)*q) ≃ Fin (m*(p*q)) etc.:
--   `shufflePerm`  A ⊗ B ∼ B ⊗ A       (`Tensor.KroneckerShuffle.kron-shuffle`)
--   `unitPerm`     [1] ⊗ P ∼ P          ([1] the 1×1 matrix with entry 1)
--   `assocPerm`    (A ⊗ B) ⊗ C ∼ A ⊗ (B ⊗ C)
-- These are the coherence isomorphisms of the monoidal category of matrices with ⊗;
-- see S. Mac Lane, Categories for the Working Mathematician, 2nd ed., VII.1.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.KroneckerPerm {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Matrix.Kronecker R as KR
open KR using (Matrix)
open CommutativeSemiring R
  using (Carrier; _≈_; 1#; *-identityˡ; *-assoc; *-cong)
  renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans; reflexive to ≈-reflexive)
open import Tensor.KroneckerShuffle R using (Bij; shuffle; swapIx; kron-shuffle)

------------------------------------------------------------------------
-- Bijections

idB : ∀ {m} → Bij m m
idB = record { to = λ i → i ; from = λ i → i ; from∘to = λ _ → refl ; to∘from = λ _ → refl }

symB : ∀ {m n} → Bij m n → Bij n m
symB b = record { to = from ; from = to ; from∘to = to∘from ; to∘from = from∘to } where open Bij b

transB : ∀ {m n o} → Bij m n → Bij n o → Bij m o
transB b c = record
  { to = λ i → Bij.to c (Bij.to b i)
  ; from = λ k → Bij.from b (Bij.from c k)
  ; from∘to = λ i → trans (cong (Bij.from b) (Bij.from∘to c (Bij.to b i))) (Bij.from∘to b i)
  ; to∘from = λ k → trans (cong (Bij.to c) (Bij.to∘from b (Bij.from c k))) (Bij.to∘from c k)
  }

castB : ∀ {m n} → m ≡ n → Bij m n
castB refl = idB

private
  q : ∀ m p → Fin (m * p) → Fin m
  q m p i = proj₁ (remQuot {m} p i)
  r : ∀ m p → Fin (m * p) → Fin p
  r m p i = proj₂ (remQuot {m} p i)

  q-combine : ∀ {m p} (x : Fin m) (y : Fin p) → q m p (combine x y) ≡ x
  q-combine {m} {p} x y = cong proj₁ (remQuot-combine {m} {p} x y)
  r-combine : ∀ {m p} (x : Fin m) (y : Fin p) → r m p (combine x y) ≡ y
  r-combine {m} {p} x y = cong proj₂ (remQuot-combine {m} {p} x y)
  cr : ∀ m p (i : Fin (m * p)) → combine (q m p i) (r m p i) ≡ i
  cr m p i = combine-remQuot {m} p i

-- Product of bijections acts on packed pairs.
prodB : ∀ {m m′ p p′} → Bij m m′ → Bij p p′ → Bij (m * p) (m′ * p′)
prodB {m} {m′} {p} {p′} σ ρ = record
  { to = λ i → combine (Bij.to σ (q m p i)) (Bij.to ρ (r m p i))
  ; from = λ j → combine (Bij.from σ (q m′ p′ j)) (Bij.from ρ (r m′ p′ j))
  ; from∘to = λ i →
      trans (cong₂ (λ u v → combine (Bij.from σ u) (Bij.from ρ v))
                   (q-combine (Bij.to σ (q m p i)) (Bij.to ρ (r m p i)))
                   (r-combine (Bij.to σ (q m p i)) (Bij.to ρ (r m p i))))
      (trans (cong₂ combine (Bij.from∘to σ (q m p i)) (Bij.from∘to ρ (r m p i))) (cr m p i))
  ; to∘from = λ j →
      trans (cong₂ (λ u v → combine (Bij.to σ u) (Bij.to ρ v))
                   (q-combine (Bij.from σ (q m′ p′ j)) (Bij.from ρ (r m′ p′ j)))
                   (r-combine (Bij.from σ (q m′ p′ j)) (Bij.from ρ (r m′ p′ j))))
      (trans (cong₂ combine (Bij.to∘from σ (q m′ p′ j)) (Bij.to∘from ρ (r m′ p′ j))) (cr m′ p′ j))
  }

------------------------------------------------------------------------
-- Permutation equivalence

record Perm {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) : Set (c ⊔ ℓ) where
  constructor perm
  field
    rows  : Bij m m′
    cols  : Bij n n′
    entry : ∀ i j → A i j ≈ B (Bij.to rows i) (Bij.to cols j)

Perm-refl : ∀ {m n} {A : Matrix m n} → Perm A A
Perm-refl = perm idB idB (λ _ _ → ≈-refl)

Perm-sym : ∀ {m n m′ n′} {A : Matrix m n} {B : Matrix m′ n′} → Perm A B → Perm B A
Perm-sym {A = A} {B} (perm σ τ e) = perm (symB σ) (symB τ) λ i j →
  ≈-trans (≈-reflexive (cong₂ B (sym (Bij.to∘from σ i)) (sym (Bij.to∘from τ j))))
          (≈-sym (e (Bij.from σ i) (Bij.from τ j)))

Perm-trans : ∀ {m n m′ n′ m″ n″} {A : Matrix m n} {B : Matrix m′ n′} {C : Matrix m″ n″} →
  Perm A B → Perm B C → Perm A C
Perm-trans (perm σ τ e) (perm σ′ τ′ f) = perm (transB σ σ′) (transB τ τ′) λ i j →
  ≈-trans (e i j) (f (Bij.to σ i) (Bij.to τ j))

-- Re-indexing along equalities of dimensions is a permutation equivalence.
Perm-cast : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) (A : Matrix m n) (B : Matrix m′ n′) →
  (∀ i j → A i j ≈ B (Bij.to (castB e) i) (Bij.to (castB e′) j)) → Perm A B
Perm-cast e e′ A B h = perm (castB e) (castB e′) h

------------------------------------------------------------------------
-- Congruence of ⊗

Perm-⊗ : ∀ {m n p s m′ n′ p′ s′} {S : Matrix m n} {S′ : Matrix m′ n′} {U : Matrix p s} {U′ : Matrix p′ s′} →
  Perm S S′ → Perm U U′ → Perm (S KR.⊗ U) (S′ KR.⊗ U′)
Perm-⊗ {m} {n} {p} {s} {S′ = S′} {U′ = U′} (perm σ τ e) (perm ρ υ f) = perm (prodB σ ρ) (prodB τ υ) λ i j →
  ≈-trans (*-cong (e (q m p i) (q n s j)) (f (r m p i) (r n s j)))
          (≈-sym (≈-reflexive (KR.entry S′ U′ (Bij.to σ (q m p i)) (Bij.to τ (q n s j))
                                              (Bij.to ρ (r m p i)) (Bij.to υ (r n s j)))))

------------------------------------------------------------------------
-- Monoidal laws

-- A ⊗ B ∼ B ⊗ A
shufflePerm : ∀ {m n p s} (A : Matrix m n) (B : Matrix p s) → Perm (A KR.⊗ B) (B KR.⊗ A)
shufflePerm {m} {n} {p} {s} A B = perm (shuffle m p) (shuffle n s) (kron-shuffle A B)

-- [1] ⊗ P ∼ P
unitB : ∀ m → Bij (1 * m) m
unitB m = record
  { to = r 1 m
  ; from = combine {1} {m} zero
  ; from∘to = λ i → trans (cong (λ x → combine x (r 1 m i)) (fin1 (q 1 m i))) (cr 1 m i)
  ; to∘from = λ j → r-combine zero j
  }
  where
  fin1 : (x : Fin 1) → zero ≡ x
  fin1 zero = refl

unitPerm : ∀ {m n} (P : Matrix m n) → Perm (KR._⊗_ {1} {1} (λ _ _ → 1#) P) P
unitPerm P = perm (unitB _) (unitB _) λ i j → *-identityˡ _

-- (A ⊗ B) ⊗ C ∼ A ⊗ (B ⊗ C)
assocB : ∀ m p s → Bij ((m * p) * s) (m * (p * s))
assocB m p s = record
  { to = λ i → combine (q m p (q (m * p) s i)) (combine (r m p (q (m * p) s i)) (r (m * p) s i))
  ; from = λ j → combine (combine (q m (p * s) j) (q p s (r m (p * s) j))) (r p s (r m (p * s) j))
  ; from∘to = λ i →
      trans (cong₂ (λ x w → combine (combine x (q p s w)) (r p s w))
                   (q-combine (q m p (q (m * p) s i)) (combine (r m p (q (m * p) s i)) (r (m * p) s i)))
                   (r-combine (q m p (q (m * p) s i)) (combine (r m p (q (m * p) s i)) (r (m * p) s i))))
      (trans (cong₂ (λ y z → combine (combine (q m p (q (m * p) s i)) y) z)
                    (q-combine (r m p (q (m * p) s i)) (r (m * p) s i))
                    (r-combine (r m p (q (m * p) s i)) (r (m * p) s i)))
      (trans (cong (λ u → combine u (r (m * p) s i)) (cr m p (q (m * p) s i))) (cr (m * p) s i)))
  ; to∘from = λ j →
      trans (cong₂ (λ u z → combine (q m p u) (combine (r m p u) z))
                   (q-combine (combine (q m (p * s) j) (q p s (r m (p * s) j))) (r p s (r m (p * s) j)))
                   (r-combine (combine (q m (p * s) j) (q p s (r m (p * s) j))) (r p s (r m (p * s) j))))
      (trans (cong₂ (λ x y → combine x (combine y (r p s (r m (p * s) j))))
                    (q-combine (q m (p * s) j) (q p s (r m (p * s) j)))
                    (r-combine (q m (p * s) j) (q p s (r m (p * s) j))))
      (trans (cong (combine (q m (p * s) j)) (cr p s (r m (p * s) j))) (cr m (p * s) j)))
  }

assocPerm : ∀ {m n p t u v} (A : Matrix m n) (B : Matrix p t) (C : Matrix u v) →
  Perm ((A KR.⊗ B) KR.⊗ C) (A KR.⊗ (B KR.⊗ C))
assocPerm {m} {n} {p} {t} {u} {v} A B C = perm (assocB m p u) (assocB n t v) λ i j →
  ≈-trans (*-assoc _ _ _)
    (≈-sym (≈-trans (≈-reflexive (KR.entry A (B KR.⊗ C) _ _ _ _))
                    (*-cong ≈-refl (≈-reflexive (KR.entry B C _ _ _ _)))))
