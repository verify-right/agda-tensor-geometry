{-# OPTIONS --safe --without-K #-}
-- Zero-row drop. If U·A·V = D and the last r rows of D vanish, then the first n rows of U·A
-- present the same module as A: the row spaces of A and of its top part A′ coincide, because
-- the dropped rows of U·A are zero. A′ is square when A has n columns.
-- For a Smith normal form D the vanishing of the rows below n is `off-diagonal`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithTopRows {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Properties using (m≤m+n; <⇒≱)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-↑ʳ)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ; sum; sum-cong-≋; sum-zero)
open import Matrix.Equivalence R using (Equivalent; Invertible; left-factor; right-factor; left-invertible; right-invertible; certificate)
open Invertible
open import Freyd.Cokernel semiring using (sum-split)
open import Freyd.RelativeImage R using (Through)
import Algebra.SmithShape R as SS

module _ {n r : ℕ} {A D : Matrix (n ℕ.+ r) n} (e : Equivalent A D)
         (zero-rows : ∀ (b : Fin r) (j : Fin n) → D (n ↑ʳ b) j ≈ 0#) where
  private
    U = left-factor e ; V = right-factor e
    Ui = inverse (left-invertible e) ; Vi = inverse (right-invertible e)
    W : Matrix (n ℕ.+ r) n
    W = U · A

  -- The first n rows of U·A.
  top-rows : Matrix n n
  top-rows a j = W (a ↑ˡ r) j

  private
    W≋D·Vi : W ≋ D · Vi
    W≋D·Vi = ≋-trans (≋-sym (·-identityʳ W))
      (≋-trans (·-cong {A = W} ≋-refl (≋-sym (right (right-invertible e))))
      (≋-trans (≋-sym (·-assoc W V Vi)) (·-cong {B = Vi} (certificate e) ≋-refl)))

    bottom-zero : ∀ (b : Fin r) (j : Fin n) → W (n ↑ʳ b) j ≈ 0#
    bottom-zero b j = trans (W≋D·Vi (n ↑ʳ b) j)
      (trans (sum-cong-≋ {n} (λ l → trans (*-cong (zero-rows b l) refl) (zeroˡ _))) (sum-zero n))

    A≋Ui·W : A ≋ Ui · W
    A≋Ui·W = ≋-trans (≋-sym (·-identityˡ A))
      (≋-trans (·-cong {B = A} (≋-sym (left (left-invertible e))) ≋-refl) (·-assoc Ui U A))

  through-top : Through A top-rows
  through-top = (λ a k → U (a ↑ˡ r) k) , λ a j → refl

  top-through : Through top-rows A
  top-through = (λ i a → Ui i (a ↑ˡ r)) , λ i j →
    let f = λ l → Ui i l * W l j
        tail : sum {r} (λ b → f (n ↑ʳ b)) ≈ 0#
        tail = trans (sum-cong-≋ {r} (λ b → trans (*-cong refl (bottom-zero b j)) (zeroʳ _))) (sum-zero r)
    in sym (trans (A≋Ui·W i j) (trans (sum-split n r f) (trans (+-cong refl tail) (+-identityʳ _))))

-- A Smith normal form has no entries off the diagonal, so its last r rows vanish.
module _ {n r : ℕ} {D : Matrix (n ℕ.+ r) n} (s : SS.Smith D) where
  smith-zero-rows : ∀ (b : Fin r) (j : Fin n) → D (n ↑ʳ b) j ≈ 0#
  smith-zero-rows b j = SS.off-diagonal s (n ↑ʳ b) j λ eq →
    <⇒≱ (toℕ<n j) (P.subst (n ℕ.≤_) (P.trans (P.sym (toℕ-↑ʳ n b)) eq) (m≤m+n n (toℕ b)))
