{-# OPTIONS --safe --without-K #-}
-- Flattening ranks at arbitrary cuts of the legs, for the laws (mono) and (mul).
--
-- A cut of a tensor of shape `ds` is a `Sel ds`: it marks each leg as row (true) or column (false).
-- Tensors related by a restriction or a Kronecker product have the same legs, so a cut of one
-- is a cut of the other when the two have the same marks, `bits c ≡ bits b`.  For every such pair:
--
--   rank-restricts-cut   Restricts S T → rk c T ≤ rk b S                       (law (mono))
--   rank-kron-cut        rk d (S ⊗ T) ≡ rk b S · rk c T                        (law (mul))
--
-- These are `Arithmetic.TensorFlatteningMono.rank-act` and `Arithmetic.TensorFlatteningKron.rank-kron`,
-- whose cuts are transported along the legwise maps (`retarget`) and the zip (`zsel₂`, `zsel₃`);
-- the transported cut has the same marks (`bits-retarget`, `bits-zsel₂`, `bits-zsel₃`), and a cut is
-- determined by its marks (`bits-inj`).  `Arithmetic.PreflatRank` is the instance for one marked leg.
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (laws (mono), (mul)),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .
module Arithmetic.CutRank where

open import Data.Nat.Base using (_≤_) renaming (_*_ to _×ₙ_)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Tensor.Index using (Shape)
open import Tensor.Legwise using (Zip; end; leg)
open import Arithmetic.TensorFlattening using (Sel; rk; retarget; QS)
open import Arithmetic.TensorFlatteningMono using (rank-act)
open import Arithmetic.TensorFlatteningKron using (zsel₂; zsel₃; rank-kron)
open import Arithmetic.TensorFlattening using (rk-cert)
open import Arithmetic.RationalRankMono using (rank-cong)
open import Arithmetic.RationalRank using (unique)
open import Tensor.Finite QS using (Tensor; Maps; _∷_; []; act)
open import Tensor.Restriction QS using (Restricts; restricts)
import Tensor.Legwise
open Tensor.Legwise.Ops QS using (kron)

-- Pointwise equal tensors have the same rank at a cut.
rk-cong : ∀ {ds} (b : Sel ds) {S T : Tensor ds} → (∀ x → S x ≡ T x) → rk b S ≡ rk b T
rk-cong b {S} {T} e = unique (rk-cert b S) (rank-cong (λ i j → sym (e _)) (rk-cert b T))

-- The marks of a cut.
bits : ∀ {ds} → Sel ds → List Bool
bits {[]}    tt       = []
bits {_ ∷ _} (b , bs) = b ∷ bits bs

∷-head : ∀ {x y : Bool} {xs ys : List Bool} → x ∷ xs ≡ y ∷ ys → x ≡ y
∷-head refl = refl

∷-tail : ∀ {x y : Bool} {xs ys : List Bool} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
∷-tail refl = refl

-- A cut is determined by its marks.
bits-inj : ∀ {ds} (b c : Sel ds) → bits b ≡ bits c → b ≡ c
bits-inj {[]}    tt       tt       _ = refl
bits-inj {_ ∷ _} (b , bs) (c , cs) e = cong₂ _,_ (∷-head e) (bits-inj bs cs (∷-tail e))

bits-retarget : ∀ {es ds} (As : Maps es ds) (b : Sel ds) → bits (retarget As b) ≡ bits b
bits-retarget []       tt       = refl
bits-retarget (A ∷ As) (b , bs) = cong (b ∷_) (bits-retarget As bs)

bits-zsel₂ : ∀ {op ds es fs} (z : Zip op ds es fs) (b : Sel ds) → bits (zsel₂ z b) ≡ bits b
bits-zsel₂ end     tt       = refl
bits-zsel₂ (leg z) (b , bs) = cong (b ∷_) (bits-zsel₂ z bs)

bits-zsel₃ : ∀ {op ds es fs} (z : Zip op ds es fs) (b : Sel ds) → bits (zsel₃ z b) ≡ bits b
bits-zsel₃ end     tt       = refl
bits-zsel₃ (leg z) (b , bs) = cong (b ∷_) (bits-zsel₃ z bs)

rk-at : ∀ {ds} {b c : Sel ds} (T : Tensor ds) → b ≡ c → rk b T ≡ rk c T
rk-at T e = cong (λ s → rk s T) e

-- (mono): restriction does not increase the rank at any cut.
rank-restricts-cut : ∀ {ds es} {S : Tensor ds} {T : Tensor es} → Restricts S T →
  ∀ (b : Sel ds) (c : Sel es) → bits c ≡ bits b → rk c T ≤ rk b S
rank-restricts-cut {S = S} {T} (restricts As e) b c eq =
  ≤-trans (≤-reflexive (trans (sym (rk-cong c e)) (rk-at (act As S) c≡)))
          (rank-act As b S)
  where
  c≡ = bits-inj c (retarget As b) (trans eq (sym (bits-retarget As b)))

-- (mul): the rank of a Kronecker product is the product of the ranks, at every cut.
rank-kron-cut : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (S : Tensor ds) (T : Tensor es)
  (b : Sel ds) (c : Sel es) (d : Sel fs) → bits c ≡ bits b → bits d ≡ bits b →
  rk d (kron z S T) ≡ rk b S ×ₙ rk c T
rank-kron-cut z S T b c d ec ed =
  trans (rk-at (kron z S T) (bits-inj d (zsel₃ z b) (trans ed (sym (bits-zsel₃ z b)))))
  (trans (rank-kron z b S T)
         (cong (rk b S ×ₙ_) (rk-at T (bits-inj (zsel₂ z b) c (trans (bits-zsel₂ z b) (sym ec))))))
