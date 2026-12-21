{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 7.8, pp. 33–34.
-- https://hexagonmath.org/pdf/2612.04265v1#page=34
-- Expand the two node sums and two centre sums before taking coefficients.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareNodePolynomial {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R renaming (_*_ to _·_) hiding (zero)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _<_; _≤_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Matrix.Base semiring using (sum; sum-cong-≋)
open import Polynomial.ListRing R using (Poly; coeff; polyRing)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.SquareCentrePolynomial R using
  (monomial; monomial-hit; monomial-miss)
open import Arithmetic.CoefficientSum R using (psum; coeff-sum)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquareFilterInterchange using (module Interchange)
open import Arithmetic.SquareFilterSum using (module Diagonals)
open import Arithmetic.SquareLeadingTerm using (module Leading)
open import Arithmetic.SquareLeadingAction R using (module Agree)
open import Arithmetic.ListMapDegeneration R using (laws)
import Tensor.Coefficients as Coefficients
open Coefficients.Leading commutativeSemiring (CommutativeRing.commutativeSemiring polyRing) laws using (Lead)
open Leading R using (δ; pick; sum<)
open Interchange R using (module At; sum<-cong)

-- Finite matrix sums remove the first index. The exponent calculation
-- removes the last. Associativity and the unit laws suffice to align them.
private
  front : ∀ n f → sum< (suc n) f ≈ f 0 + sum< n (λ i → f (suc i))
  front zero f = trans (+-identityˡ _) (sym (+-identityʳ _))
  front (suc n) f = trans (+-cong (front n f) refl) (+-assoc _ _ _)

sum-fin : ∀ n f → sum {n} (λ i → f (toℕ i)) ≈ sum< n f
sum-fin zero f = refl
sum-fin (suc n) f = trans (+-cong refl (sum-fin n (λ i → f (suc i)))) (sym (front n f))

coeff-range : ∀ n (f : ℕ → Poly) e →
  coeff (psum {n} (λ i → f (toℕ i))) e ≈ sum< n (λ g → coeff (f g) e)
coeff-range n f e = trans (coeff-sum {n} (λ i → f (toℕ i)) e)
  (sum-fin n (λ g → coeff (f g) e))

coeff-pick : ∀ a d e (test : Dec (d ≡ e)) → coeff (monomial a d) e ≈ pick test a
coeff-pick a d e (yes E.refl) = monomial-hit a d
coeff-pick a d e (no ne) = monomial-miss a d e (λ eq → ne (E.sym eq))

module Expanded (as : List Carrier) (sep : Sep as) (n : ℕ)
  (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
  (enough : 4 * n < length as) (w : Weight (ℕ × ℕ))
  (h v₁ v₂ k u₁ u₂ : ℕ)
  (h≤n : h ≤ n) (v₁≤n : v₁ ≤ n) (v₂≤n : v₂ ≤ n)
  (k≤n : k ≤ n) (u₁≤n : u₁ ≤ n) (u₂≤n : u₂ ≤ n) where

  private
    module A = At as sep n centre centre≡ enough w h v₁ v₂ k u₁ u₂
      h≤n v₁≤n v₂≤n k≤n u₁≤n u₂≤n
    open Diagonals R using (module Nodes)
    open Nodes as sep n centre centre≡ enough using (factorˡ; factorʳ)
    Node = Fin (length as)

  amplitude : Node → Node → ℕ → ℕ → Carrier
  amplitude i j g g′ =
    factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j · A.weight g g′

  term : Node → Node → ℕ → ℕ → Poly
  term i j g g′ = monomial (amplitude i j g g′) (A.degree g g′)

  row : Node → Node → ℕ → Poly
  row i j g = psum {suc n} (λ g′ → term i j g (toℕ g′))

  at-nodes : Node → Node → Poly
  at-nodes i j = psum {suc n} (λ g → row i j (toℕ g))

  expanded : Poly
  expanded = psum (λ i → psum (at-nodes i))

  coeff-nodes : ∀ i j e → coeff (at-nodes i j) e ≈
    A.centreSum (λ g g′ → A.summand i j g g′ e)
  coeff-nodes i j e = trans (coeff-range (suc n) (row i j) e)
    (sum<-cong {m = suc n} λ g → trans (coeff-range (suc n) (term i j g) e)
      (sum<-cong {m = suc n} λ g′ → coeff-pick (amplitude i j g g′)
        (A.degree g g′) e (A.degree g g′ ≟ e)))

  coeff-expanded : ∀ e → coeff expanded e ≈ A.outside e
  coeff-expanded e = trans (coeff-sum (λ i → psum (at-nodes i)) e)
    (sum-cong-≋ λ i → trans (coeff-sum (at-nodes i) e)
      (sum-cong-≋ λ j → coeff-nodes i j e))

  leading : Lead (6 * n * n) expanded (δ v₁ v₂ · δ u₁ u₂)
  leading = Agree.matched as sep n centre centre≡ enough w h v₁ v₂ k u₁ u₂
    h≤n v₁≤n v₂≤n k≤n u₁≤n u₂≤n expanded
    (λ e _ → trans (coeff-expanded e) (A.exchanged e))
