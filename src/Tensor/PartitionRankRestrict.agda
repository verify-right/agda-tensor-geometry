{-# OPTIONS --safe --without-K #-}
-- Partition rank does not increase under a family of leg-wise matrices (`PR-restrict`).
--
-- `act Λ` of a product term a(i|S)·b(i|S̄) is again a product term on the same legs: the matrix of a
-- leg in S acts on a, the matrix of a leg outside S acts on b (`act-term`). The scalar
-- tables are `actIn`, `actOut`. Hence a certificate of length r maps to a certificate of length r.
-- Specialised to coordinate projections this gives monotonicity of partition rank under restriction
-- to subsets of the indices.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PartitionRankRestrict {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Tensor.Index using (Shape; Index)
open import Tensor.Finite R
open import Tensor.PartitionMask
import Tensor.PartitionRank R as P
open import Relation.Binary.Reasoning.Setoid setoid

-- The same leg subset on the output shape.
castMask : ∀ {es ds} → Maps es ds → Mask ds → Mask es
castMask []       _          = tt
castMask (A ∷ As) (b , m)    = b , castMask As m

castSome : ∀ {es ds} (Λ : Maps es ds) (m : Mask ds) → Some ds m → Some es (castMask Λ m)
castSome (A ∷ As) (true  , m) _ = tt
castSome (A ∷ As) (false , m) s = castSome As m s

-- Matrices of the legs in S act on a; matrices of the other legs act on b.
actIn : ∀ {es ds} (Λ : Maps es ds) (m : Mask ds) → (In ds m → Carrier) → In es (castMask Λ m) → Carrier
actIn []       _           a x = a x
actIn (_∷_ {d = d} A As) (true  , m) a (j , js) = sum {d} (λ i → A j i * actIn As m (λ x → a (i , x)) js)
actIn (A ∷ As) (false , m) a js       = actIn As m a js

actOut : ∀ {es ds} (Λ : Maps es ds) (m : Mask ds) → (Out ds m → Carrier) → Out es (castMask Λ m) → Carrier
actOut []       _           b y = b y
actOut (A ∷ As) (true  , m) b js       = actOut As m b js
actOut (_∷_ {d = d} A As) (false , m) b (j , js) = sum {d} (λ i → A j i * actOut As m (λ y → b (i , y)) js)

-- Factorisation of `act` across the split of the legs.
act-term : ∀ {es ds} (Λ : Maps es ds) (m : Mask ds) (a : In ds m → Carrier) (b : Out ds m → Carrier) →
  act Λ (λ i → a (inPart m i) * b (outPart m i)) ≈ᵗ
  (λ j → actIn Λ m a (inPart (castMask Λ m) j) * actOut Λ m b (outPart (castMask Λ m) j))
act-term []       _          a b tt = refl
act-term (_∷_ {d = d} A As) (true , m) a b (j , js) = begin
  sum {d} (λ i → A j i * act As (λ is → a (i , inPart m is) * b (outPart m is)) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-term As m (λ x → a (i , x)) b js)) ⟩
  sum {d} (λ i → A j i * (actIn As m (λ x → a (i , x)) (inPart (castMask As m) js) * actOut As m b (outPart (castMask As m) js)))
    ≈⟨ sum-cong-≋ {d} (λ i → sym (*-assoc _ _ _)) ⟩
  sum {d} (λ i → (A j i * actIn As m (λ x → a (i , x)) (inPart (castMask As m) js)) * actOut As m b (outPart (castMask As m) js))
    ≈⟨ sym (*-distribʳ-sum {d} _ _) ⟩
  sum {d} (λ i → A j i * actIn As m (λ x → a (i , x)) (inPart (castMask As m) js)) * actOut As m b (outPart (castMask As m) js) ∎
act-term (_∷_ {d = d} A As) (false , m) a b (j , js) = begin
  sum {d} (λ i → A j i * act As (λ is → a (inPart m is) * b (i , outPart m is)) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-term As m a (λ y → b (i , y)) js)) ⟩
  sum {d} (λ i → A j i * (actIn As m a (inPart (castMask As m) js) * actOut As m (λ y → b (i , y)) (outPart (castMask As m) js)))
    ≈⟨ sum-cong-≋ {d} (λ i → trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) refl) (*-assoc _ _ _))) ⟩
  sum {d} (λ i → actIn As m a (inPart (castMask As m) js) * (A j i * actOut As m (λ y → b (i , y)) (outPart (castMask As m) js)))
    ≈⟨ sym (*-distribˡ-sum {d} _ _) ⟩
  actIn As m a (inPart (castMask As m) js) * sum {d} (λ i → A j i * actOut As m (λ y → b (i , y)) (outPart (castMask As m) js)) ∎

-- `act` is additive (the n = 2 case of `act-sum`) and preserves 0.
act-+ : ∀ {es ds} (Λ : Maps es ds) (S T : Tensor ds) → act Λ (λ i → S i + T i) ≈ᵗ λ j → act Λ S j + act Λ T j
act-+ Λ S T j = trans (act-cong (≋ᵐ-refl {As = Λ}) (λ i → sym (+-cong refl (+-identityʳ (T i)))) j)
  (trans (act-sum Λ {2} (λ { zero → S ; (suc _) → T }) j)
         (+-cong refl (+-identityʳ _)))

act-zero : ∀ {es ds} (Λ : Maps es ds) → act Λ (λ _ → 0#) ≈ᵗ λ _ → 0#
act-zero Λ j = trans (act-cong (≋ᵐ-refl {As = Λ}) (λ _ → sym (zeroˡ 0#)) j) (trans (act-scale Λ 0# (λ _ → 0#) j) (zeroˡ _))

restrictTerm : ∀ {es ds} → Maps es ds → P.Term ds → P.Term es
restrictTerm Λ t = record
  { mask = castMask Λ mask ; nonempty = castSome Λ mask nonempty
  ; a = actIn Λ mask a ; b = actOut Λ mask b }
  where open P.Term t

restrictTerm-val : ∀ {es ds} (Λ : Maps es ds) (t : P.Term ds) → act Λ (P.termVal t) ≈ᵗ P.termVal (restrictTerm Λ t)
restrictTerm-val Λ t = act-term Λ (P.Term.mask t) (P.Term.a t) (P.Term.b t)

PR-restrict : ∀ {es ds r} (Λ : Maps es ds) {F : Tensor ds} → P.PR r F → P.PR r (act Λ F)
PR-restrict Λ (P.nil z) = P.nil (λ j → trans (act-cong (≋ᵐ-refl {As = Λ}) z j) (act-zero Λ j))
PR-restrict Λ (P.cons t p f) = P.cons (restrictTerm Λ t) (PR-restrict Λ p) λ j →
  trans (act-cong (≋ᵐ-refl {As = Λ}) f j)
  (trans (act-+ Λ _ _ j) (+-cong (restrictTerm-val Λ t j) refl))
