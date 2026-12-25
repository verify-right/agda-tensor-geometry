{-# OPTIONS --safe --without-K #-}
-- The order of four sites on a sector.
--
-- `orderOn m (p ∷ q ∷ s ∷ t ∷ [])` is the stable insertion sort of p, q, s, t by
-- ⟨m,·⟩ (Arithmetic.CroftonSectors). With a = ⟨m,p⟩, b = ⟨m,q⟩, c = ⟨m,s⟩,
-- d = ⟨m,t⟩ it is one of 24 lists. `Order4` records the list together with the
-- comparisons a ≤ b, b ≤ c, c ≤ d, a ≤ d, each as ≤ or ¬ ≤. These are the four
-- comparisons along the cycle p, q, s, t, p (the closing edge is p, t, with the
-- earlier site first), and a tie is resolved as the sort does: the earlier of
-- p, q, s, t comes first.
--
-- Theorem `order4`. orderOn m (p ∷ q ∷ s ∷ t ∷ []) is described by one
-- constructor of `Order4`.
--
-- `Unimodal` says that the values a, b, c, d around the cycle do not alternate
-- up, down, up, down (or down, up, down, up). For points in convex position in the
-- cyclic order p, q, s, t it holds in every direction m with no ties.
module Arithmetic.CroftonOrder4 where

open import Arithmetic.CroftonSectors using (orderOn)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_)
open import Data.Rational.Base using (ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

private
  ≤-trans : ∀ {x y z : ℚ} → x ≤ y → y ≤ z → x ≤ z
  ≤-trans = Q.≤-trans

  flipN : ∀ {x y : ℚ} → ¬ x ≤ y → y ≤ x
  flipN n = Q.<⇒≤ (Q.≰⇒> n)

  nle-≤ : ∀ {x y z : ℚ} → ¬ x ≤ z → y ≤ z → ¬ x ≤ y
  nle-≤ n yz xy = n (Q.≤-trans xy yz)

module _ (m p q s t : Vec) where
  private
    a = dot m p
    b = dot m q
    c = dot m s
    d = dot m t

  data Order4 : List Vec → Set where
    o-pqst : a ≤ b → b ≤ c → c ≤ d → a ≤ d → Order4 (p ∷ q ∷ s ∷ t ∷ [])
    o-pqts : a ≤ b → b ≤ c → ¬ c ≤ d → a ≤ d → Order4 (p ∷ q ∷ t ∷ s ∷ [])
    o-psqt : a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → Order4 (p ∷ s ∷ q ∷ t ∷ [])
    o-pstq : a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → Order4 (p ∷ s ∷ t ∷ q ∷ [])
    o-ptqs : a ≤ b → b ≤ c → ¬ c ≤ d → a ≤ d → Order4 (p ∷ t ∷ q ∷ s ∷ [])
    o-ptsq : a ≤ b → ¬ b ≤ c → ¬ c ≤ d → a ≤ d → Order4 (p ∷ t ∷ s ∷ q ∷ [])
    o-qpst : ¬ a ≤ b → b ≤ c → c ≤ d → a ≤ d → Order4 (q ∷ p ∷ s ∷ t ∷ [])
    o-qpts : ¬ a ≤ b → b ≤ c → ¬ c ≤ d → a ≤ d → Order4 (q ∷ p ∷ t ∷ s ∷ [])
    o-qspt : ¬ a ≤ b → b ≤ c → c ≤ d → a ≤ d → Order4 (q ∷ s ∷ p ∷ t ∷ [])
    o-qstp : ¬ a ≤ b → b ≤ c → c ≤ d → ¬ a ≤ d → Order4 (q ∷ s ∷ t ∷ p ∷ [])
    o-qtps : ¬ a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (q ∷ t ∷ p ∷ s ∷ [])
    o-qtsp : ¬ a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (q ∷ t ∷ s ∷ p ∷ [])
    o-spqt : a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → Order4 (s ∷ p ∷ q ∷ t ∷ [])
    o-sptq : a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → Order4 (s ∷ p ∷ t ∷ q ∷ [])
    o-sqpt : ¬ a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → Order4 (s ∷ q ∷ p ∷ t ∷ [])
    o-sqtp : ¬ a ≤ b → ¬ b ≤ c → c ≤ d → ¬ a ≤ d → Order4 (s ∷ q ∷ t ∷ p ∷ [])
    o-stpq : a ≤ b → ¬ b ≤ c → c ≤ d → ¬ a ≤ d → Order4 (s ∷ t ∷ p ∷ q ∷ [])
    o-stqp : ¬ a ≤ b → ¬ b ≤ c → c ≤ d → ¬ a ≤ d → Order4 (s ∷ t ∷ q ∷ p ∷ [])
    o-tpqs : a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ p ∷ q ∷ s ∷ [])
    o-tpsq : a ≤ b → ¬ b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ p ∷ s ∷ q ∷ [])
    o-tqps : ¬ a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ q ∷ p ∷ s ∷ [])
    o-tqsp : ¬ a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ q ∷ s ∷ p ∷ [])
    o-tspq : a ≤ b → ¬ b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ s ∷ p ∷ q ∷ [])
    o-tsqp : ¬ a ≤ b → ¬ b ≤ c → ¬ c ≤ d → ¬ a ≤ d → Order4 (t ∷ s ∷ q ∷ p ∷ [])

  Unimodal : Set
  Unimodal = (a ≤ b → ¬ b ≤ c → c ≤ d → a ≤ d → ⊥) × (¬ a ≤ b → b ≤ c → ¬ c ≤ d → ¬ a ≤ d → ⊥)

  order4 : Order4 (orderOn m (p ∷ q ∷ s ∷ t ∷ []))
  order4 with c Q.≤? d
  order4 | yes h1 with b Q.≤? c
  order4 | yes h1 | yes h2 with a Q.≤? b
  order4 | yes h1 | yes h2 | yes h3 = o-pqst h3 h2 h1 (≤-trans h3 (≤-trans h2 h1))
  order4 | yes h1 | yes h2 | no h3 with a Q.≤? c
  order4 | yes h1 | yes h2 | no h3 | yes h4 = o-qpst h3 h2 h1 (≤-trans h4 h1)
  order4 | yes h1 | yes h2 | no h3 | no h4 with a Q.≤? d
  order4 | yes h1 | yes h2 | no h3 | no h4 | yes h5 = o-qspt h3 h2 h1 h5
  order4 | yes h1 | yes h2 | no h3 | no h4 | no h5 = o-qstp h3 h2 h1 h5
  order4 | yes h1 | no h2 with b Q.≤? d
  order4 | yes h1 | no h2 | yes h6 with a Q.≤? c
  order4 | yes h1 | no h2 | yes h6 | yes h7 = o-psqt (≤-trans h7 (flipN h2)) h2 h1 (≤-trans h7 h1)
  order4 | yes h1 | no h2 | yes h6 | no h7 with a Q.≤? b
  order4 | yes h1 | no h2 | yes h6 | no h7 | yes h8 = o-spqt h8 h2 h1 (≤-trans h8 h6)
  order4 | yes h1 | no h2 | yes h6 | no h7 | no h8 with a Q.≤? d
  order4 | yes h1 | no h2 | yes h6 | no h7 | no h8 | yes h9 = o-sqpt h8 h2 h1 h9
  order4 | yes h1 | no h2 | yes h6 | no h7 | no h8 | no h9 = o-sqtp h8 h2 h1 h9
  order4 | yes h1 | no h2 | no h6 with a Q.≤? c
  order4 | yes h1 | no h2 | no h6 | yes h10 = o-pstq (≤-trans h10 (flipN h2)) h2 h1 (≤-trans h10 h1)
  order4 | yes h1 | no h2 | no h6 | no h10 with a Q.≤? d
  order4 | yes h1 | no h2 | no h6 | no h10 | yes h11 = o-sptq (≤-trans h11 (flipN h6)) h2 h1 h11
  order4 | yes h1 | no h2 | no h6 | no h10 | no h11 with a Q.≤? b
  order4 | yes h1 | no h2 | no h6 | no h10 | no h11 | yes h12 = o-stpq h12 h2 h1 h11
  order4 | yes h1 | no h2 | no h6 | no h10 | no h11 | no h12 = o-stqp h12 h2 h1 h11
  order4 | no h1 with b Q.≤? d
  order4 | no h1 | yes h13 with a Q.≤? b
  order4 | no h1 | yes h13 | yes h14 = o-pqts h14 (≤-trans h13 (flipN h1)) h1 (≤-trans h14 h13)
  order4 | no h1 | yes h13 | no h14 with a Q.≤? d
  order4 | no h1 | yes h13 | no h14 | yes h15 = o-qpts h14 (≤-trans h13 (flipN h1)) h1 h15
  order4 | no h1 | yes h13 | no h14 | no h15 with a Q.≤? c
  order4 | no h1 | yes h13 | no h14 | no h15 | yes h16 = o-qtps h14 (≤-trans h13 (flipN h1)) h1 h15
  order4 | no h1 | yes h13 | no h14 | no h15 | no h16 = o-qtsp h14 (≤-trans h13 (flipN h1)) h1 h15
  order4 | no h1 | no h13 with b Q.≤? c
  order4 | no h1 | no h13 | yes h17 with a Q.≤? d
  order4 | no h1 | no h13 | yes h17 | yes h18 = o-ptqs (≤-trans h18 (flipN h13)) h17 h1 h18
  order4 | no h1 | no h13 | yes h17 | no h18 with a Q.≤? b
  order4 | no h1 | no h13 | yes h17 | no h18 | yes h19 = o-tpqs h19 h17 h1 h18
  order4 | no h1 | no h13 | yes h17 | no h18 | no h19 with a Q.≤? c
  order4 | no h1 | no h13 | yes h17 | no h18 | no h19 | yes h20 = o-tqps h19 h17 h1 h18
  order4 | no h1 | no h13 | yes h17 | no h18 | no h19 | no h20 = o-tqsp h19 h17 h1 h18
  order4 | no h1 | no h13 | no h17 with a Q.≤? d
  order4 | no h1 | no h13 | no h17 | yes h21 = o-ptsq (≤-trans h21 (flipN h13)) h17 h1 h21
  order4 | no h1 | no h13 | no h17 | no h21 with a Q.≤? c
  order4 | no h1 | no h13 | no h17 | no h21 | yes h22 = o-tpsq (≤-trans h22 (flipN h17)) h17 h1 h21
  order4 | no h1 | no h13 | no h17 | no h21 | no h22 with a Q.≤? b
  order4 | no h1 | no h13 | no h17 | no h21 | no h22 | yes h23 = o-tspq h23 h17 h1 h21
  order4 | no h1 | no h13 | no h17 | no h21 | no h22 | no h23 = o-tsqp h23 h17 h1 h21
