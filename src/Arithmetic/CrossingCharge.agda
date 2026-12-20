{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.CrossingCharge {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (_≈_; semiring; trans; refl; *-cong; zeroʳ)
open import Arithmetic.Crossing R
open import Arithmetic.TensorCharge R
open import Relation.Nullary using (¬_; Dec)
open import Data.Nat.Base using (ℕ; _≤_; _+_; _⊔_)
open import Data.Fin.Base using (Fin; zero)
open import Matrix.Base semiring using (Matrix; _·_; ·-assoc; sum-zero; sum-cong-≋)

-- A restriction kernel has one row per output. Locality is a separate condition.
apply : ∀ {m n} → Matrix m n → Tensor (Fin n) → Tensor (Fin m)
apply A T i = (A · (λ j (_ : Fin 1) → T j)) i zero

compose : ∀ {m n k} (A : Matrix m n) (B : Matrix n k) (T : Tensor (Fin k)) i →
          apply (A · B) T i ≈ apply A (apply B T) i
compose A B T i = ·-assoc A B (λ j (_ : Fin 1) → T j) i zero

kernel-zero : ∀ {m n} (A : Matrix m n) (T : Tensor (Fin n)) → Zero T → Zero (apply A T)
kernel-zero {n = n} A T z i = trans
  (sum-cong-≋ {n} (λ j → trans (*-cong refl (z j)) (zeroʳ _))) (sum-zero n)

module _ {m n r s} (f : Cut m n r) (g : Cut m n s) (h : Works f g)
         (P : Price (Quad m n)) (d : ℕ) where
  private
    F G V : Tensor (Quad m n)
    F = eval f
    G q = eval g (rev q)
    V q = CommutativeSemiring._+_ R (F q) (G q)

  crossing : ∀ {p q} → Dec (Zero F) → Dec (Zero G) →
             (∀ (A B : Tensor (Quad m n)) → (∀ x → A x ≈ B x) → P A ≤ P B) →
             (¬ Zero F → ¬ Zero G → ¬ Zero V → P V ≤ (P F ⊔ P G) + d) →
             Charge P F p → Charge P G q → Charge P wirePair ((p ⊔ q) + d)
  crossing f? g? respects law a b =
    res {P = P} {Q = P} {T = V} {U = wirePair} (λ z x → trans (h x) (z x)) (λ _ → respects wirePair V h)
      (add P d F G f? g? (respects V) law a b)

charge-kernel : ∀ {m n} (A : Matrix m n) (T : Tensor (Fin n))
                (P : Price (Fin n)) (Q : Price (Fin m)) {p} →
                (¬ Zero (apply A T) → Q (apply A T) ≤ P T) →
                Charge P T p → Charge Q (apply A T) p
charge-kernel A T P Q = res {P = P} {Q = Q} (kernel-zero A T)
