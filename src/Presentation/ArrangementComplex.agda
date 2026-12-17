{-# OPTIONS --safe --without-K #-}
-- The arrangement complex in Fⁿ as matrices over flattened indices (subset, coordinate) ↦ Fin (2^m · n).
--
-- A row vector x : Fin (2^m · n) → R is the chain `chain x V k = x (combine {2 ^ m} {n} (enc V) k)` with values in Rⁿ.
-- `δ` (2^m·n × 2^m·n): δ (u,k) (w,k′) = D(w,u)·[k = k′], i.e. Dᵀ ⊗ I in the row-vector convention.
--   `δ-chain`: chain (x·δ) = ∂ (chain x) coordinatewise (`DeletionMatrix.apply-∂`);
--   `δ-square`: δ·δ ≋ 0.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _^_; _*_)
module Presentation.ArrangementComplex {c ℓ} (R : CommutativeRing c ℓ) (m n : ℕ) where

open CommutativeRing R renaming (_*_ to _×R_)
open import Data.Fin.Base using (Fin; combine; remQuot; _↑ˡ_; _↑ʳ_) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; _≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂; uncurry)
open import Data.Vec.Base using (Vec)
open import Data.Bool.Base using (Bool)
open import Relation.Nullary using (yes; no; does)
open import Data.Bool.Base using (if_then_else_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_; _≋_; delta-left; I)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Presentation.DeletionMatrix R using (D; apply; apply-∂; sumV; sumV-cong)
open import Presentation.SubsetIndex using (enc; dec; dec-enc)
open Presentation.SubsetIndex.Sums R using (sum-split; sum-dec)
import Presentation.SubsetIndex

N : ℕ
N = 2 ^ m * n

-- Sums over a flattened index are double sums.
sum-combine : ∀ a (f : Fin (a * n) → Carrier) → sum {a * n} f ≈ sum {a} (λ u → sum {n} (λ k → f (combine {a} {n} u k)))
sum-combine zero f = refl
sum-combine (suc a) f = trans (sum-split n (a * n) f) (+-cong refl (sum-combine a (λ i → f (n ↑ʳ i))))

q : Fin N → Fin (2 ^ m)
q i = proj₁ (remQuot {2 ^ m} n i)

r : Fin N → Fin n
r i = proj₂ (remQuot {2 ^ m} n i)

δ : Matrix N N
δ i j = D (dec {m} (q j)) (dec {m} (q i)) ×R I (r i) (r j)

chain : (Fin N → Carrier) → Vec Bool m → Fin n → Carrier
chain x V k = x (combine {2 ^ m} {n} (enc V) k)

-- Row vector times matrix.
_⊙_ : ∀ {a b} → (Fin a → Carrier) → Matrix a b → Fin b → Carrier
_⊙_ {a} x M j = sum {a} (λ i → x i ×R M i j)

δ-at : ∀ u k w k′ → δ (combine u k) (combine w k′) P.≡ D (dec {m} w) (dec {m} u) ×R I k k′
δ-at u k w k′ = P.cong₂ (λ p p′ → D (dec {m} (proj₁ p′)) (dec {m} (proj₁ p)) ×R I (proj₂ p) (proj₂ p′))
  (remQuot-combine {2 ^ m} {n} u k) (remQuot-combine {2 ^ m} {n} w k′)

open import Matrix.Base semiring using (delta-right)

δ-chain : ∀ x W k′ → (x ⊙ δ) (combine {2 ^ m} {n} (enc W) k′) ≈ apply D (λ V → chain x V k′) W
δ-chain x W k′ =
  trans (sum-combine (2 ^ m) _)
  (trans (sum-cong-≋ {2 ^ m} (λ u → trans (sum-cong-≋ {n} (λ k →
            trans (*-congˡ (≈-reflexive (δ-at u k (enc W) k′)))
                  (sym (*-assoc _ _ _))))
            (delta-right k′ (λ k → x (combine u k) ×R D (dec {m} (enc W)) (dec {m} u)))))
  (trans (sum-dec {m} _)
  (sumV-cong {m} (λ V → trans (≈-reflexive (P.cong₂ (λ s t → x (combine (enc V) k′) ×R D s t) (dec-enc W) (dec-enc V)))
                              (*-comm _ _)))))
  where
  ≈-reflexive : ∀ {a b} → a P.≡ b → a ≈ b
  ≈-reflexive P.refl = refl

open import Presentation.DeletionMatrix R using (apply-apply)
open import Presentation.SubsetIndex using (enc-dec)

-- Every flattened index is (enc V, k).
normal : ∀ j → combine {2 ^ m} {n} (enc (dec {m} (q j))) (r j) P.≡ j
normal j = P.trans (P.cong (λ u → combine {2 ^ m} {n} u (r j)) (enc-dec {m} (q j))) (combine-remQuot {2 ^ m} n j)

δ-square : (δ · δ) ≋ (λ _ _ → 0#)
δ-square i j = P.subst (λ t → (δ · δ) i t ≈ 0#) (normal j) step
  where
  W = dec {m} (q j)
  k′ = r j
  row : ∀ V k → chain (δ i) V k ≈ apply D (λ V′ → chain (I i) V′ k) V
  row V k = trans (sym (delta-left i (λ l → δ l (combine {2 ^ m} {n} (enc V) k)))) (δ-chain (I i) V k)
  step : (δ · δ) i (combine {2 ^ m} {n} (enc W) k′) ≈ 0#
  step = trans (δ-chain (δ i) W k′)
    (trans (sumV-cong {m} (λ V → *-congˡ (row V k′))) (apply-apply (λ V′ → chain (I i) V′ k′) W))
