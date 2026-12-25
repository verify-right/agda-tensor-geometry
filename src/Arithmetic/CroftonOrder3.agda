{-# OPTIONS --safe --without-K #-}
-- The order of three sites on a sector.
--
-- `orderOn m (p ∷ q ∷ s ∷ [])` is the stable insertion sort of p, q, s by
-- ⟨m,·⟩ (Arithmetic.CroftonSectors). With a = ⟨m,p⟩, b = ⟨m,q⟩, c = ⟨m,s⟩ it is
-- one of six lists. `Order3` records the list together with the three
-- comparisons a ≤ b, b ≤ c, a ≤ c that determine it, each as ≤ or ¬ ≤.
--
-- Theorem `order3`. orderOn m (p ∷ q ∷ s ∷ []) is described by one of the six
-- constructors of `Order3`. Ties are resolved as the sort does: the site
-- earlier in the list p, q, s comes first.
module Arithmetic.CroftonOrder3 where

open import Arithmetic.CroftonSectors using (orderOn)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

module _ (m p q s : Vec) where
  private
    a = dot m p
    b = dot m q
    c = dot m s

  data Order3 : List Vec → Set where
    o-pqs :   a ≤ b →   b ≤ c →   a ≤ c → Order3 (p ∷ q ∷ s ∷ [])
    o-qps : ¬ a ≤ b →   b ≤ c →   a ≤ c → Order3 (q ∷ p ∷ s ∷ [])
    o-qsp : ¬ a ≤ b →   b ≤ c → ¬ a ≤ c → Order3 (q ∷ s ∷ p ∷ [])
    o-psq :   a ≤ b → ¬ b ≤ c →   a ≤ c → Order3 (p ∷ s ∷ q ∷ [])
    o-spq :   a ≤ b → ¬ b ≤ c → ¬ a ≤ c → Order3 (s ∷ p ∷ q ∷ [])
    o-sqp : ¬ a ≤ b → ¬ b ≤ c → ¬ a ≤ c → Order3 (s ∷ q ∷ p ∷ [])

  order3 : Order3 (orderOn m (p ∷ q ∷ s ∷ []))
  order3 with b Q.≤? c
  ... | yes bc with a Q.≤? b
  ...   | yes ab = o-pqs ab bc (Q.≤-trans ab bc)
  ...   | no ¬ab with a Q.≤? c
  ...     | yes ac = o-qps ¬ab bc ac
  ...     | no ¬ac = o-qsp ¬ab bc ¬ac
  order3 | no ¬bc with a Q.≤? c
  ... | yes ac = o-psq (Q.≤-trans ac (Q.<⇒≤ (Q.≰⇒> ¬bc))) ¬bc ac
  ... | no ¬ac with a Q.≤? b
  ...   | yes ab = o-spq ab ¬bc ¬ac
  ...   | no ¬ab = o-sqp ¬ab ¬bc ¬ac
