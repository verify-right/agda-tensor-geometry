{-# OPTIONS --safe --without-K #-}
-- Constraints of the arrangement complex: subspaces Aᵢ = ker Rᵢ ⊆ Rⁿ (Rᵢ : r × n, `Matrix.Base` convention),
-- and the constraint matrix Q on flattened chains (`Presentation.ArrangementComplex`).
--   `Q-at`: (x·Q)(V, i, j) = [i ∈ V] · (Rᵢ · chain x V)ⱼ;
--   `Q-zero⇔`: x·Q = 0 exactly when chain x is an arrangement chain (value at V in ⋂_{i∈V} Aᵢ);
--   `δ-preserves`: x·Q = 0 ⇒ (x·δ)·Q = 0 (`Algebra.DeletionComplex.supported`).
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Data.Nat.Base using (ℕ; zero; suc; _^_; _*_)
open import Data.Fin.Base using (Fin)
module Presentation.ArrangementConstraints {c ℓ} (R : CommutativeRing c ℓ) (m n r : ℕ)
  (Rs : Fin m → Fin r → Fin n → CommutativeRing.Carrier R) where

open CommutativeRing R renaming (_*_ to _×R_)
open import Data.Fin.Base using (combine; remQuot) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot) renaming (_≟_ to _≟F_)
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_; _≋_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Presentation.SubsetIndex using (enc; dec; dec-enc; enc-dec)
open import Presentation.ArrangementComplex R m n using (N; q; δ; chain; _⊙_; sum-combine; δ-chain; normal)
  renaming (r to rem)

M : ℕ
M = 2 ^ m * (m * r)

open import Matrix.Base semiring using (I; delta-right)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)

sel : Bool → Carrier
sel true = 1#
sel false = 0#

-- Q (u,k) (u′,(i,j)) = [i ∈ u]·Rᵢ(j,k)·[u = u′].
G : Fin (2 ^ m) → Fin n → Fin m → Fin r → Carrier
G u k i j = sel (lookup (dec {m} u) i) ×R Rs i j k

Q : Matrix N M
Q a b = G (proj₁ (remQuot {2 ^ m} n a)) (proj₂ (remQuot {2 ^ m} n a)) (proj₁ (remQuot {m} r (proj₂ (remQuot {2 ^ m} (m * r) b))))
          (proj₂ (remQuot {m} r (proj₂ (remQuot {2 ^ m} (m * r) b)))) ×R I (proj₁ (remQuot {2 ^ m} n a)) (proj₁ (remQuot {2 ^ m} (m * r) b))

private
  ≈-reflexive : ∀ {a b} → a P.≡ b → a ≈ b
  ≈-reflexive P.refl = refl

Q-at′ : ∀ u k u′ i j → Q (combine {2 ^ m} {n} u k) (combine {2 ^ m} {m * r} u′ (combine {m} {r} i j)) P.≡ G u k i j ×R I u u′
Q-at′ u k u′ i j = P.cong₂ (λ p p′ → G (proj₁ p) (proj₂ p) (proj₁ (remQuot {m} r (proj₂ p′))) (proj₂ (remQuot {m} r (proj₂ p′))) ×R I (proj₁ p) (proj₁ p′))
    (remQuot-combine {2 ^ m} {n} u k) (P.trans (remQuot-combine {2 ^ m} {m * r} u′ (combine {m} {r} i j)) P.refl)
  ▸ λ e → P.trans e (P.cong (λ t → G u k (proj₁ t) (proj₂ t) ×R I u u′) (remQuot-combine {m} {r} i j))
  where
  _▸_ : ∀ {a} {A : Set a} {x y z : A} → x P.≡ y → (x P.≡ y → x P.≡ z) → x P.≡ z
  e ▸ f = f e

Q-at : ∀ x u′ i j → (x ⊙ Q) (combine {2 ^ m} {m * r} u′ (combine {m} {r} i j)) ≈ sum {n} (λ k → x (combine {2 ^ m} {n} u′ k) ×R G u′ k i j)
Q-at x u′ i j =
  trans (sum-combine (2 ^ m) _)
  (trans (sum-cong-≋ {2 ^ m} (λ u → trans (sum-cong-≋ {n} (λ k → trans (*-congˡ (≈-reflexive (Q-at′ u k u′ i j))) (sym (*-assoc _ _ _))))
                                          (sym (*-distribʳ-sum (I u u′) (λ k → x (combine {2 ^ m} {n} u k) ×R G u k i j)))))
         (delta-right u′ (λ u → sum {n} (λ k → x (combine {2 ^ m} {n} u k) ×R G u k i j))))
