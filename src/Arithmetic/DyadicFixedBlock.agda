{-# OPTIONS --safe --without-K #-}
-- A fixed right factor changes the error bounds only through its entries.
module Arithmetic.DyadicFixedBlock where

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
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK; block; hBudget₂; copies-bound-mix)

-- No lower bound on k and no height assumption on the source Y.
fixed-block : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β h s e c j k}
  {X Y : Tensor ds} {Z : Tensor es} →
  Dims σ ds → Dims σ′ es → Bounded a β Z →
  k ×ₙ a +ₙ e ≤ c ×ₙ j → k ×ₙ β +ₙ e ≤ c ×ₙ j →
  Approx h (s +ₙ suc s) c j X Y →
  ApproxK (hBudget₂ σ σ′ j k h 0) s e (j +ₙ k) (block z j k Y Z) (block z j k X Z)
fixed-block {ds} {es} z {σ} {σ′} {a} {β} {h} {s} {e} {c} {j} {k} {X} {Y} {Z}
  dσ dσ′ bZ hd hs ap = record
  { m = m₁ ×ₙ m₂
  ; m-bound = copies-bound-mix s m₁ m₂ j k A.m-bound B.m-bound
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
  module A = Approx ap
  module B = Approx (Approx-refl 0 (s +ₙ suc s) 0 k Z)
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
  le₁ : m₁ ≤ 2 ^ j
  le₁ = copies-le {s +ₙ suc s} {m₁} {j} A.m-bound
  le₂ : m₂ ≤ 2 ^ k
  le₂ = copies-le {s +ₙ suc s} {m₂} {k} B.m-bound
  dT2 : Dims ((j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k)) (scaleShape (m₁ ×ₙ_) (m₂ ×ₙ_) pz)
  dT2 = Dims-zip {a = j +ₙ σ ×ₙ j} {b = k +ₙ σ′ ×ₙ k} z′ (Dims-copies {j} {σ ×ₙ j} {m₁} le₁ (Dims-power {σ} j dσ)) (Dims-copies {k} {σ′ ×ₙ k} {m₂} le₂ (Dims-power {σ′} k dσ′))
  R1 : HtRestricts 0 (copies (m₁ ×ₙ m₂) (kron pz (power Y j) (power Z k))) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Z k)))
  R1 = SelRestricts→Ht (copies-kron m₁ m₂ pz z′ (power Y j) (power Z k))
  R2 : HtRestricts (h +ₙ 0) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Z k))) (kron pz A.Pₙ B.Pₙ)
  R2 = HtRestricts-kron z′ pz A.restr B.restr
