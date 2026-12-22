{-# OPTIONS --safe --without-K #-}
-- The centre-index bijection used by the source tensor of Eto's Theorem 7.8.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Arithmetic.SquareSupplyRestriction.At packs four wire labels (o, o′, p, p′)
-- toward (a, a′, b, b′) into one index of Fin (((L · L) · L) · L) using
-- Data.Fin.Base.combine, left-associated, and keeps pack private: it proves
-- only that the four projections recover the packed labels. This module
-- states and proves the bijection itself, independently of that client, by
-- Data.Fin.Properties.remQuot-combine (projections after pack) and
-- Data.Fin.Properties.combine-remQuot (pack after projections). Both
-- directions hold for arbitrary centre indices, not merely for the four
-- labels used there.
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)

module Arithmetic.SquareCentrePacking (L : ℕ) where

open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; trans)

-- Left-associated product of four copies of L, the wires toward a, a′, b, b′.
wires : ℕ
wires = L ℕ* L ℕ* L ℕ* L

pack : Fin L → Fin L → Fin L → Fin L → Fin wires
pack o o′ p p′ = combine (combine (combine o o′) p) p′

o-part : Fin wires → Fin L
o-part w = proj₁ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))))

o′-part : Fin wires → Fin L
o′-part w = proj₂ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))))

p-part : Fin wires → Fin L
p-part w = proj₂ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))

p′-part : Fin wires → Fin L
p′-part w = proj₂ (remQuot {L ℕ* L ℕ* L} L w)

o-pack : ∀ o o′ p p′ → o-part (pack o o′ p p′) ≡ o
o-pack o o′ p p′ =
  trans
    (cong (λ t → proj₁ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ t)))))
          (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
    (trans
      (cong (λ t → proj₁ (remQuot {L} L (proj₁ t)))
            (remQuot-combine {L ℕ* L} {L} (combine o o′) p))
      (cong proj₁ (remQuot-combine {L} {L} o o′)))

o′-pack : ∀ o o′ p p′ → o′-part (pack o o′ p p′) ≡ o′
o′-pack o o′ p p′ =
  trans
    (cong (λ t → proj₂ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ t)))))
          (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
    (trans
      (cong (λ t → proj₂ (remQuot {L} L (proj₁ t)))
            (remQuot-combine {L ℕ* L} {L} (combine o o′) p))
      (cong proj₂ (remQuot-combine {L} {L} o o′)))

p-pack : ∀ o o′ p p′ → p-part (pack o o′ p p′) ≡ p
p-pack o o′ p p′ =
  trans
    (cong (λ t → proj₂ (remQuot {L ℕ* L} L (proj₁ t)))
          (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
    (cong proj₂ (remQuot-combine {L ℕ* L} {L} (combine o o′) p))

p′-pack : ∀ o o′ p p′ → p′-part (pack o o′ p p′) ≡ p′
p′-pack o o′ p p′ =
  cong proj₂ (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′)

-- The four projections after pack recover the packed labels.
parts-pack : ∀ o o′ p p′ →
  (o-part (pack o o′ p p′) , o′-part (pack o o′ p p′) , p-part (pack o o′ p p′) , p′-part (pack o o′ p p′))
    ≡ (o , o′ , p , p′)
parts-pack o o′ p p′ =
  cong₂ _,_ (o-pack o o′ p p′)
    (cong₂ _,_ (o′-pack o o′ p p′)
      (cong₂ _,_ (p-pack o o′ p p′) (p′-pack o o′ p p′)))

-- pack after the four projections is the identity, the other remQuot-combine direction.
pack-parts : ∀ (w : Fin wires) → pack (o-part w) (o′-part w) (p-part w) (p′-part w) ≡ w
pack-parts w = eq3
  where
  w1 : Fin (L ℕ* L ℕ* L)
  w1 = proj₁ (remQuot {L ℕ* L ℕ* L} L w)

  w1a : Fin (L ℕ* L)
  w1a = proj₁ (remQuot {L ℕ* L} L w1)

  eq1 : combine (o-part w) (o′-part w) ≡ w1a
  eq1 = combine-remQuot {L} L w1a

  eq2 : combine (combine (o-part w) (o′-part w)) (p-part w) ≡ w1
  eq2 = trans (cong (λ t → combine t (p-part w)) eq1) (combine-remQuot {L ℕ* L} L w1)

  eq3 : combine (combine (combine (o-part w) (o′-part w)) (p-part w)) (p′-part w) ≡ w
  eq3 = trans (cong (λ t → combine t (p′-part w)) eq2) (combine-remQuot {L ℕ* L ℕ* L} L w)
