{-# OPTIONS --safe --without-K #-}
-- Constraints of the arrangement complex: subspaces Aᵢ = ker Rᵢ ⊆ Rⁿ (Rᵢ : r × n, `Matrix.Base` convention),
-- and the constraint matrix Q on flattened chains (`Presentation.ArrangementComplex`).
--   `Q-at`: (x·Q)(V, i, j) = [i ∈ V] · (Rᵢ · chain x V)ⱼ;
--   x·Q = 0 says that the value of chain x at V satisfies the constraints of every Aᵢ, i ∈ V;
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

open import Presentation.DeletionMatrix R using (D; D-sup; apply; sumV; sumV-cong; sumV-0)
open Presentation.SubsetIndex.Sums R using (sum-dec)
import Presentation.SubsetIndex
open import Matrix.Base semiring using (sum-zero; ∑-comm; *-distribˡ-sum)

private
  sumV-as-sum : (f : Vec Bool m → Carrier) → sumV {m} f ≈ sum {2 ^ m} (λ u → f (dec {m} u))
  sumV-as-sum f = sym (trans (sum-dec {m} (λ u → f (dec {m} u))) (sumV-cong {m} (λ V → ≈-reflexive (P.cong f (dec-enc V)))))

  b-normal : ∀ b → combine {2 ^ m} {m * r} (proj₁ (remQuot {2 ^ m} (m * r) b))
                     (combine {m} {r} (proj₁ (remQuot {m} r (proj₂ (remQuot {2 ^ m} (m * r) b))))
                                      (proj₂ (remQuot {m} r (proj₂ (remQuot {2 ^ m} (m * r) b))))) P.≡ b
  b-normal b = P.trans (P.cong (combine {2 ^ m} {m * r} (proj₁ (remQuot {2 ^ m} (m * r) b))) (combine-remQuot {m} r (proj₂ (remQuot {2 ^ m} (m * r) b))))
                       (combine-remQuot {2 ^ m} (m * r) b)

  sel-lookup : ∀ V i → sel (lookup (dec {m} (enc V)) i) P.≡ sel (lookup V i)
  sel-lookup V i = P.cong (λ X → sel (lookup X i)) (dec-enc V)

δ-preserves : ∀ x → (∀ b → (x ⊙ Q) b ≈ 0#) → ∀ b → ((x ⊙ δ) ⊙ Q) b ≈ 0#
δ-preserves x h b = P.subst (λ t → ((x ⊙ δ) ⊙ Q) t ≈ 0#) (b-normal b) (step _ _ _)
  where
  step : ∀ u′ i j → ((x ⊙ δ) ⊙ Q) (combine {2 ^ m} {m * r} u′ (combine {m} {r} i j)) ≈ 0#
  step u′ i j with lookup (dec {m} u′) i in eqW
  ... | false = trans (Q-at (x ⊙ δ) u′ i j)
        (trans (sum-cong-≋ {n} (λ k → trans (*-congˡ (trans (*-congʳ (≈-reflexive (P.cong sel eqW))) (zeroˡ _))) (zeroʳ _))) (sum-zero n))
  ... | true = trans (Q-at (x ⊙ δ) u′ i j) (trans (sum-cong-≋ {n} term) total)
    where
    W = dec {m} u′
    Rk : Fin n → Carrier
    Rk k = 1# ×R Rs i j k
    term : ∀ k → (x ⊙ δ) (combine {2 ^ m} {n} u′ k) ×R G u′ k i j ≈ sumV {m} (λ V → D W V ×R chain x V k) ×R Rk k
    term k = *-cong (P.subst (λ t → (x ⊙ δ) (combine {2 ^ m} {n} t k) ≈ sumV {m} (λ V → D W V ×R chain x V k)) (enc-dec {m} u′) (δ-chain x W k))
                    (*-congʳ (≈-reflexive (P.cong sel eqW)))
    φ : Vec Bool m → Carrier
    φ V = sum {n} (λ k → chain x V k ×R Rk k)
    φ0 : ∀ V → lookup V i P.≡ true → φ V ≈ 0#
    φ0 V e = trans (sum-cong-≋ {n} (λ k → *-congˡ (*-congʳ (≈-reflexive (P.sym (P.trans (sel-lookup V i) (P.cong sel e)))))))
                   (trans (sym (Q-at x (enc V) i j)) (h _))
    total : sum {n} (λ k → sumV {m} (λ V → D W V ×R chain x V k) ×R Rk k) ≈ 0#
    total =
      trans (sum-cong-≋ {n} (λ k → trans (*-congʳ (sumV-as-sum (λ V → D W V ×R chain x V k))) (*-distribʳ-sum {2 ^ m} (Rk k) (λ u → D W (dec {m} u) ×R chain x (dec {m} u) k))))
      (trans (∑-comm {n} {2 ^ m} (λ k u → (D W (dec {m} u) ×R chain x (dec {m} u) k) ×R Rk k))
      (trans (sym (sumV-as-sum (λ V → sum {n} (λ k → (D W V ×R chain x V k) ×R Rk k))))
      (trans (sumV-cong {m} (λ V → trans (sum-cong-≋ {n} (λ k → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} (D W V) (λ k → chain x V k ×R Rk k)))))
      (trans (sumV-cong {m} each) (sumV-0 {m})))))
      where
      each : ∀ V → D W V ×R φ V ≈ 0#
      each V with lookup V i in eqV
      ... | true = trans (*-congˡ (φ0 V eqV)) (zeroʳ _)
      ... | false = trans (*-congʳ (D-sup W V i eqW eqV)) (zeroˡ _)
