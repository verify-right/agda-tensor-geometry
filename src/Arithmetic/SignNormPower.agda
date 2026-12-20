{-# OPTIONS --safe --without-K #-}
-- The entrywise ℓ₁ norm of integer tensors is multiplicative under the legwise Kronecker product.
--
-- For the shared norm `abs-sum` of `Arithmetic.SignEntry`, ‖T ⊠ U‖₁ = ‖T‖₁ · ‖U‖₁ (`abs-sum-kron`), and
-- hence ‖T^⊠k‖₁ = ‖T‖₁^k for the legwise power (`abs-sum-power`). Proof: induction on the legs. On a leg of
-- dimension d·e the outer sum splits along `combine` (`Matrix.Kronecker.sum-combine` over ℕ); each slice of
-- T ⊠ U at `combine i j` is the product of slices T_i ⊠ U_j, and the double sum of products factors
-- (`Matrix.Kronecker.sum-product`). The base case is ∣a·b∣ = ∣a∣·∣b∣.
-- Source: T. Eto, The Integers We Thought We Knew, v1, proof of Theorem 4.3,
-- https://hexagonmath.org/pdf/2612.04265v1#page=15 .
module Arithmetic.SignNormPower where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (1ℤ)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
  using (Tensor; tail-at)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (kron; power)
open import Arithmetic.SignEntry using (abs-sum)
open import Matrix.Kronecker NP.+-*-commutativeSemiring using (sum-combine; sum-product; sum-cong-≋)

-- ‖T ⊠ U‖₁ = ‖T‖₁ · ‖U‖₁.
abs-sum-kron : ∀ {ds es fs} (z : Zip _*_ ds es fs) (T : Tensor ds) (U : Tensor es) →
  abs-sum (kron z T U) ≡ abs-sum T * abs-sum U
abs-sum-kron end T U = ZP.abs-* (T tt) (U tt)
abs-sum-kron (leg {d} {e} z) T U =
  trans (sum-combine d {e} _)
  (trans (sum-cong-≋ {d} (λ i → sum-cong-≋ {e} (λ j →
            trans (abs-sum-kron z _ _)
                  (cong (λ p → abs-sum (tail-at T (proj₁ p)) * abs-sum (tail-at U (proj₂ p)))
                        (remQuot-combine i j)))))
         (sym (sum-product {d} {e} _ _)))

-- The unit tensor of shape (1, …, 1) has norm 1.
abs-sum-unit : ∀ ds → abs-sum {map (_^ 0) ds} (λ _ → 1ℤ) ≡ 1
abs-sum-unit []       = refl
abs-sum-unit (d ∷ ds) = cong (_+ 0) (abs-sum-unit ds)
  where open Data.Nat.Base using (_+_)

-- ‖T^⊠k‖₁ = ‖T‖₁^k.
abs-sum-power : ∀ {ds} (T : Tensor ds) k → abs-sum (power T k) ≡ abs-sum T ^ k
abs-sum-power {ds} T zero    = abs-sum-unit ds
abs-sum-power {ds} T (suc k) =
  trans (abs-sum-kron (Tensor.Legwise.power-step ds k) T (power T k)) (cong (abs-sum T *_) (abs-sum-power T k))
