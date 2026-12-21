{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 7.8, p. 34.
-- https://hexagonmath.org/pdf/2612.04265v1#page=34
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.SquareValue {c e o}
  (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid
  using (_×_; ×-distrib-+)
open import Data.Nat.Base using (ℕ; >-nonZero; zero; suc; _∸_; _*_; _^_)
  renaming (_≤_ to _≤ⁿ_)
import Data.Nat.Properties as N
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquareFixedLoss commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (module Wires)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (zero)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as E
import Arithmetic.SquareAlphabetPrice commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono as AP

module Value (L : ℕ → Carrier) (group : Grouping L)
  (mono : ∀ {i j} → i ≤ⁿ j → L i ≤ L j)
  (arch : Archimedean)
  (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
  {a b} (R : CommutativeSemiring a b) where

  open AP.Cost L group mono arch cancel using (wire; module Squares)
  open Squares R using (lift)
  private module K = CommutativeSemiring R
  open import Arithmetic.SquareAlphabet R using (square)
  open import Arithmetic.SquareStar K.semiring using (I-diag)
  open import Arithmetic.StarRestriction R using (star; extend; module Prices)
  open import Matrix.Base K.semiring using (Matrix)
  open import Tensor.Finite R using (Tensor; _≈ᵗ_)
  open import Tensor.Zero R using (IsZero)
  open import Tensor.Restriction R using (Restricts)
  open import Tensor.Legwise using (module Ops)
  open Ops R using (power)

  -- Splitting an alphabet into factors gives the required power growth.
  growth : (∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (wire m ∙ wire n) ≤ wire (m * n)) →
    ∀ q → 1 ≤ⁿ q → ∀ i → (suc i × wire q) ≤ wire (q ^ suc i)
  growth split q pos zero = ≤-reflexive
    (trans (identityʳ _) (reflexive (E.cong wire (E.sym (N.*-identityʳ q)))))
  growth split q pos (suc i) = ≤-trans
    (∙-mono (≤-reflexive refl) (growth split q pos i))
    (split q (q ^ suc i) pos (N.m^n>0 q {{>-nonZero pos}} (suc i)))

  -- One diagonal entry suffices. No integral-domain assumption is needed.
  alive : ¬ (K.1# K.≈ K.0#) → ∀ {q} → 1 ≤ⁿ q → (C D : Matrix q q) →
    (∀ i j → C i j K.* D i j K.≈ K.1#) → ¬ IsZero (square C)
  alive nontrivial {suc q} pos C D inv z = nontrivial
    (K.trans (K.sym (inv zero zero))
      (K.trans (K.*-cong cz K.refl) (K.zeroˡ _)))
    where
    cz : C zero zero K.≈ K.0#
    cz = K.trans (K.sym (K.trans (K.*-cong (I-diag {suc q} zero)
      (K.trans (K.*-cong (I-diag {suc q} zero) K.refl) (K.*-identityˡ _)))
      (K.*-identityˡ _))) (z (zero , zero , zero , zero , tt))

  module Bounds (P : ∀ {ds} → Tensor ds → Carrier)
    (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
      Restricts S T → ¬ IsZero T → P T ≤ P S)
    (erase : ∀ {ds} (T : Tensor ds) → P T ≤ P (extend T))
    (budget : ∀ q → 1 ≤ⁿ q → P (star (q ∷ q ∷ q ∷ q ∷ [])) ≤ wire q) where

    upper : ∀ {q} → 1 ≤ⁿ q → (T : Tensor (q ∷ q ∷ q ∷ q ∷ [])) →
      ¬ IsZero T → P T ≤ wire q
    upper {q} pos T nz = ≤-trans (Prices.upper _≤_ ≤-trans P kept erase T nz) (budget q pos)

    -- The single-alphabet comparison is the remaining five-site hypothesis.
    exact : (∀ {x y} → x ≤ y → y ≤ x → x ≈ y) →
      ¬ (K.1# K.≈ K.0#) →
      (∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (wire m ∙ wire n) ≤ wire (m * n)) →
      (∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → P S ≤ P T) →
      (∀ {ds} (T : Tensor ds) i → P (power T (suc i)) ≤ (suc i × P T)) →
      (∀ {r} → 1 ≤ⁿ r → (A B : Matrix r r) → (∀ i j → A i j K.* B i j K.≈ K.1#) →
        (wire r ∙ wire r) ≤ (P (square A) ∙ wire (4 * r ∸ 3))) →
      ∀ {q} → 1 ≤ⁿ q → (C D : Matrix q q) → (∀ i j → C i j K.* D i j K.≈ K.1#) →
      P (square C) ≈ wire q
    exact antisym nz split respect powers compare {q} pos C D inv =
      antisym (upper pos (square C) (alive nz pos C D inv))
        (lift P respect powers compare pos C D inv (growth split q pos))
