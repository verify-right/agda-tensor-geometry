{-# OPTIONS --safe --without-K #-}
-- Flattening ranks at arbitrary cuts of the objects of `Arithmetic.PreflatWorld.world` over ℚ.
--
-- `rankᶜ X c` is the rank of the flattening of X at the cut `c : Sel (shape X)`.  The statements are
-- those of `Arithmetic.CutRank`, `Arithmetic.UnitCutRank` and `Arithmetic.TensorFlatteningFibre`, stated on
-- `Obj` so that they have the shapes of the laws (mono), (mul), (wire), (push) of
-- `Arithmetic.Preflat.Over.Preflat`:
--
--   rank-restrict-cut   X ≲ᵒ Y → bits c ≡ bits b → rankᶜ X c ≤ rankᶜ Y b            (mono)
--   rank-kron-cutᵒ      bits c ≡ bits b → bits d ≡ bits b → rankᶜ (X ⊗ᵒ Y) d ≡ rankᶜ X b · rankᶜ Y c   (mul)
--   rank-unitᵒ          separating cut → rankᶜ ⟨m⟩ᵒ b ≡ m                              (wire)
--   rank-fibreᵒ         rankᶜ (pushᵒ ls X) (sel-all S) ≡ rankᶜ X (selLab S)            (push)
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatCutRank (k : ℕ) where

open import Data.Nat.Base using (zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Bool.Base using (Bool; true)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Arithmetic.RankPriceKron using (rk-zero)
open import Arithmetic.TensorFlatteningPure using (rk-positive)
open import Data.Nat.Properties using (<-irrefl)
open import Relation.Nullary using (¬_)
open import Arithmetic.TensorFlattening using (Sel; rk)
open import Arithmetic.TensorFlatteningFibre using (LShape; dims; fibres; push-all; sel-all; selLab; rk-fibre; rest)
open import Arithmetic.CutRank using (bits; rank-restricts-cut; rank-kron-cut)
open import Arithmetic.UnitCutRank using (hasT; hasF; rank-unit-cut)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k
open import Arithmetic.TensorFlattening using (QS)
open import Arithmetic.TensorFlatteningRegroup using (push)
open import Tensor.Finite QS using (Tensor)

open Obj using (shape; tensor; arity)

rankᶜ : (X : Obj) → Sel (shape X) → ℕ
rankᶜ X c = rk c (tensor X)

-- (mono)
rank-restrict-cut : ∀ {X Y : Obj} → X ≲ᵒ Y → (b : Sel (shape Y)) (c : Sel (shape X)) →
  bits c ≡ bits b → rankᶜ X c ≤ rankᶜ Y b
rank-restrict-cut r b c e = rank-restricts-cut r b c e

-- (mul)
rank-kron-cutᵒ : ∀ (X Y : Obj) (b : Sel (shape X)) (c : Sel (shape Y)) (d : Sel (shape (X ⊗ᵒ Y))) →
  bits c ≡ bits b → bits d ≡ bits b → rankᶜ (X ⊗ᵒ Y) d ≡ rankᶜ X b ×ₙ rankᶜ Y c
rank-kron-cutᵒ X Y b c d ec ed = rank-kron-cut (zipP X Y) (tensor X) (tensor Y) b c d ec ed

-- (wire): a cut with a row leg and a column leg.
rank-unitᵒ : ∀ m (b : Sel (shape ⟨ m ⟩ᵒ)) → hasT {m} b ≡ true → hasF {m} b ≡ true → rankᶜ ⟨ m ⟩ᵒ b ≡ m
rank-unitᵒ m b ht hf = rank-unit-cut {m} shape₀ b ht hf

-- (push): regrouping the legs of X along a labelling ls of its m legs into m fibre legs.
length-fibres : ∀ m (ls : LShape m) → length (fibres m ls) ≡ m
length-fibres zero    ls = refl
length-fibres (suc m) ls = cong suc (length-fibres m (rest ls))

pushᵒ : ∀ (ls : LShape (suc k)) → (X : Obj) → (shape X ≡ dims ls) → Obj
pushᵒ ls X e = record
  { shape = fibres (suc k) ls
  ; arity = length-fibres (suc k) ls
  ; tensor = push (push-all (suc k) ls) (subst Tensor e (tensor X))
  }

rank-fibreᵒ : ∀ (S : Fin (suc k) → Bool) (ls : LShape (suc k)) (X : Obj) (e : shape X ≡ dims ls) →
  rankᶜ (pushᵒ ls X e) (sel-all (suc k) S ls) ≡ rankᶜ X (subst Sel (sym e) (selLab S ls))
rank-fibreᵒ S ls X refl = rk-fibre (suc k) S ls (tensor X)

-- The cut selecting every output leg pulls back to a cut of the input.
-- Its rank is positive before regrouping and unchanged by regrouping.
push-nonzeroᵒ : ∀ (ls : LShape (suc k)) (X : Obj) (e : shape X ≡ dims ls) →
  ¬ IsZeroᵒ X → ¬ IsZeroᵒ (pushᵒ ls X e)
push-nonzeroᵒ ls X e nz z = <-irrefl refl (subst (1 ≤_) input-zero input-positive)
  where
  allLegs : Fin (suc k) → Bool
  allLegs _ = true

  b : Sel (shape X)
  b = subst Sel (sym e) (selLab allLegs ls)

  input-positive : 1 ≤ rankᶜ X b
  input-positive = rk-positive b (tensor X) nz

  input-zero : rankᶜ X b ≡ 0
  input-zero = trans (sym (rank-fibreᵒ allLegs ls X e))
    (rk-zero (sel-all (suc k) allLegs ls) (tensor (pushᵒ ls X e)) z)
