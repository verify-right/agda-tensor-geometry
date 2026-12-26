{-# OPTIONS --safe --without-K #-}
-- A fixed right factor, with an approximation of explicit error exponent and copy number.
--
-- `Arithmetic.DyadicFixedBlock.fixed-block` starts from `Approx h _ c j X Y`, which fixes the number m of copies by
-- m ≤ 2^j and the error exponent by c·j.  The pivot construction of `Arithmetic.DyadicPivotApprox` uses
-- m = R^j copies, R the number of indices of the shape, and an error exponent e′ unrelated to j.  This module
-- repeats the argument of `fixed-block` for an `ApproxK h _ e′ j (Yʲ) (Xʲ)` with m ≤ 2^ν:
--     k·a + e ≤ e′ ,  k·β + e ≤ e′ ,  Z `Bounded a β`
--     ⇒  ApproxK (h + (ν + σj) + (k + σ′k)) s e (j + k) (Yʲ ⊗ Zᵏ) (Xʲ ⊗ Zᵏ)
-- when Xʲ = P + G + L with P a restriction of m copies of Yʲ.  The Zᵏ factor is one copy of itself, Div2 loses k·a
-- bits and Small loses k·β bits (`Div2-kronʳ`, `Small-kronʳ`).  The shape dimension bound uses ν in place of j.
module Arithmetic.DyadicFixedBlockK where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (map)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base as ℚ using ()
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Approx)
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono; Small-mono; Dims-power; copies-le)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionCopiesKron using (copies-kron)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts→Ht)
open import Arithmetic.DyadicRestrictionOtimes using (HtRestricts-kron)
open import Arithmetic.DyadicRestrictionOtimes3
open import Arithmetic.DyadicRestrictionOtimes4 using (Dims-zip; scaleShape; scaleZ)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; unpair; module Ops)
open Ops CS using (kron; power)
import Data.Rational.Properties as QP
open import Arithmetic.DyadicRestrictionRefl using (Approx-refl)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK; block)

fixed-block-K : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β h sA s e e′ ν n j k}
  {X Y : Tensor ds} {Z : Tensor es} →
  Dims σ ds → Dims σ′ es → Bounded a β Z →
  k ×ₙ a +ₙ e ≤ e′ → k ×ₙ β +ₙ e ≤ e′ →
  (A : ApproxK h sA e′ n (power Y j) (power X j)) → ApproxK.m A ≤ 2 ^ ν →
  (ApproxK.m A ×ₙ 1) ^ suc s ≤ 2 ^ (j +ₙ k) →
  ApproxK (((h +ₙ 0) +ₙ 0) +ₙ ((ν +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k))) s e (j +ₙ k) (block z j k Y Z) (block z j k X Z)
fixed-block-K {ds} {es} z {σ} {σ′} {a} {β} {h} {sA} {s} {e} {e′} {ν} {n} {j} {k} {X} {Y} {Z}
  dσ dσ′ bZ hd hs A le₁ mb = record
  { m = m₁ ×ₙ m₂
  ; m-bound = mb
  ; Pₙ = kron pz A.Pₙ (power Z k)
  ; Gₙ = kron pz A.Gₙ (power Z k)
  ; Lₙ = kron pz A.Lₙ (power Z k)
  ; restr = HtRestricts-trans dT2 R1 R2
  ; high = Div2-kronʳ {k = k ×ₙ a} pz {A.Gₙ} {power Z k}
      (λ i → Div2-mono hd (A.high i)) (Dy-power {a = a} {β = β} Z k bZ)
  ; low = Small-kronʳ {t = k ×ₙ β} {j = e} pz {A.Lₙ} {power Z k}
      (λ i → Small-mono hs (A.low i)) (λ i → Mag-Dy NP.≤-refl (Dy-power {a = a} {β = β} Z k bZ i))
  ; split = λ y → distribute (proj₁ (unpair pz y)) (power Z k (proj₂ (unpair pz y)))
  }
  where
  module A = ApproxK A
  module B = Approx (Approx-refl 0 0 0 k Z)
  distribute : ∀ i w → power X j i ℚ.* w ≡ A.Pₙ i ℚ.* w ℚ.+ (A.Gₙ i ℚ.* w ℚ.+ A.Lₙ i ℚ.* w)
  distribute i w = trans (cong (ℚ._* w) (A.split i))
    (trans (QP.*-distribʳ-+ w (A.Pₙ i) (A.Gₙ i ℚ.+ A.Lₙ i))
      (cong (A.Pₙ i ℚ.* w ℚ.+_) (QP.*-distribʳ-+ w (A.Gₙ i) (A.Lₙ i))))
  m₁ m₂ : ℕ
  m₁ = A.m
  m₂ = B.m
  pz : Zip _×ₙ_ (map (_^ j) ds) (map (_^ k) es) (scaleShape (_^ j) (_^ k) z)
  pz = scaleZ (_^ j) (_^ k) z
  z′ = scaleZ (m₁ ×ₙ_) (m₂ ×ₙ_) pz
  le₂ : m₂ ≤ 2 ^ k
  le₂ = copies-le {0} {m₂} {k} B.m-bound
  dT2 : Dims ((ν +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k)) (scaleShape (m₁ ×ₙ_) (m₂ ×ₙ_) pz)
  dT2 = Dims-zip {a = ν +ₙ σ ×ₙ j} {b = k +ₙ σ′ ×ₙ k} z′ (Dims-copies {ν} {σ ×ₙ j} {m₁} le₁ (Dims-power {σ} j dσ)) (Dims-copies {k} {σ′ ×ₙ k} {m₂} le₂ (Dims-power {σ′} k dσ′))
  R1 : HtRestricts 0 (copies (m₁ ×ₙ m₂) (kron pz (power Y j) (power Z k))) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Z k)))
  R1 = SelRestricts→Ht (copies-kron m₁ m₂ pz z′ (power Y j) (power Z k))
  R2 : HtRestricts (h +ₙ 0) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Z k))) (kron pz A.Pₙ B.Pₙ)
  R2 = HtRestricts-kron z′ pz A.restr B.restr
