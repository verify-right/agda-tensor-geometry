{-# OPTIONS --safe --without-K #-}
-- The decreasing measure of the cut tree of Eto's Lemma A.9.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 (finite sets have
-- e ≥ 0), proof of the inductive step:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Cut Z along a line ℓ that has at least two points of Z and points of Z
-- strictly on both sides. With extreme points e1, e2 of the collinear
-- seam K, the recursion continues on the hull-reduced sets
--   Y⁺ = (Z ∩ open side⁺) ∪ {e1, e2},  Y⁻ = (Z ∩ open side⁻) ∪ {e1, e2},
-- not on the closed sides Z± = (Z ∩ H±) ∪ C, which may have |Z±| ≥ |Z|.
-- Here |Y±| ≤ |Z| − 1, proved below by counting.
--
-- Sites are Fin n and signs are those of Arithmetic.CutMasks; no geometry
-- is used. The seam extremes enter only as a mask E with |E| ≤ 2.
module Arithmetic.CutTreeMeasure where

open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (_∧_)
open import Data.Fin.Subset
  using (Subset; ⁅_⁆; _∪_; Side; inside; outside; ∣_∣)
open import Data.Fin.Subset.Properties using (∣⁅x⁆∣≡1)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- The three parts of Z cut by the signs ss.

isSide : Sign → Sign → Side
isSide ⊕ ⊕ = inside
isSide 0s 0s = inside
isSide ⊖ ⊖ = inside
isSide _ _ = outside

-- Z ∩ {sign = s}.
part : Sign → Vec Sign n → Subset n → Subset n
part s [] [] = []
part s (t ∷ ss) (z ∷ Z) = (z ∧ isSide s t) ∷ part s ss Z

-- Z ∩ {sign = ⊕}, Z ∩ {sign = 0}, Z ∩ {sign = ⊖}.
open⁺ online open⁻ : Vec Sign n → Subset n → Subset n
open⁺ = part ⊕
online = part 0s
open⁻ = part ⊖

------------------------------------------------------------------------
-- Counting.

-- |Z| = |Z ∩ open side⁺| + (|Z ∩ line| + |Z ∩ open side⁻|).
size-split : (ss : Vec Sign n) (Z : Subset n) →
  ∣ Z ∣ ≡ ∣ open⁺ ss Z ∣ + (∣ online ss Z ∣ + ∣ open⁻ ss Z ∣)
size-split [] [] = refl
size-split (t ∷ ss) (outside ∷ Z) = size-split ss Z
size-split (⊕ ∷ ss) (inside ∷ Z) = cong suc (size-split ss Z)
size-split (0s ∷ ss) (inside ∷ Z) =
  trans (cong suc (size-split ss Z)) (sym (N.+-suc (∣ open⁺ ss Z ∣) _))
size-split (⊖ ∷ ss) (inside ∷ Z) =
  trans (cong suc (size-split ss Z))
    (sym (trans (cong (∣ open⁺ ss Z ∣ +_) (N.+-suc (∣ online ss Z ∣) _))
      (N.+-suc (∣ open⁺ ss Z ∣) _)))

-- |A ∪ B| ≤ |A| + |B|.
size-∪ : (A B : Subset n) → ∣ A ∪ B ∣ ≤ ∣ A ∣ + ∣ B ∣
size-∪ [] [] = z≤n
size-∪ (outside ∷ A) (outside ∷ B) = size-∪ A B
size-∪ (outside ∷ A) (inside ∷ B) = N.≤-trans (s≤s (size-∪ A B)) (N.≤-reflexive (sym (N.+-suc ∣ A ∣ ∣ B ∣)))
size-∪ (inside ∷ A) (outside ∷ B) = s≤s (size-∪ A B)
size-∪ (inside ∷ A) (inside ∷ B) = N.≤-trans (s≤s (size-∪ A B)) (s≤s (N.≤-trans (N.n≤1+n _) (N.≤-reflexive (sym (N.+-suc ∣ A ∣ ∣ B ∣)))))

-- A mask of the form {e1, e2} has at most two sites.
size-pair : (e1 e2 : Fin n) → ∣ ⁅ e1 ⁆ ∪ ⁅ e2 ⁆ ∣ ≤ 2
size-pair e1 e2 = N.≤-trans (size-∪ ⁅ e1 ⁆ ⁅ e2 ⁆)
  (N.≤-reflexive (cong₂ _+_ (∣⁅x⁆∣≡1 e1) (∣⁅x⁆∣≡1 e2)))

------------------------------------------------------------------------
-- The hull-reduced sides.

-- Y⁺ = (Z ∩ open side⁺) ∪ E and Y⁻ = (Z ∩ open side⁻) ∪ E.
Y⁺ Y⁻ : Vec Sign n → Subset n → Subset n → Subset n
Y⁺ ss Z E = open⁺ ss Z ∪ E
Y⁻ ss Z E = open⁻ ss Z ∪ E

-- If the line carries at least two points of Z and the opposite open side
-- one, then |Y⁺| ≤ |Z| − 1.
Y⁺-smaller : (ss : Vec Sign n) (Z E : Subset n) → ∣ E ∣ ≤ 2 →
  2 ≤ ∣ online ss Z ∣ → 1 ≤ ∣ open⁻ ss Z ∣ → ∣ Y⁺ ss Z E ∣ < ∣ Z ∣
Y⁺-smaller ss Z E E≤2 l≥2 m≥1 = N.≤-trans
  (s≤s (N.≤-trans (size-∪ (open⁺ ss Z) E) (N.+-monoʳ-≤ _ E≤2)))
  (N.≤-trans (N.≤-reflexive (sym (N.+-suc ∣ open⁺ ss Z ∣ 2)))
    (N.≤-trans (N.+-monoʳ-≤ ∣ open⁺ ss Z ∣ (N.+-mono-≤ l≥2 m≥1))
      (N.≤-reflexive (sym (size-split ss Z)))))

Y⁻-smaller : (ss : Vec Sign n) (Z E : Subset n) → ∣ E ∣ ≤ 2 →
  2 ≤ ∣ online ss Z ∣ → 1 ≤ ∣ open⁺ ss Z ∣ → ∣ Y⁻ ss Z E ∣ < ∣ Z ∣
Y⁻-smaller ss Z E E≤2 l≥2 p≥1 = N.≤-trans
  (s≤s (N.≤-trans (size-∪ (open⁻ ss Z) E)
    (N.≤-trans (N.+-monoʳ-≤ _ E≤2) (N.≤-reflexive (N.+-comm _ 2)))))
  (N.≤-trans (N.+-mono-≤ p≥1 (N.+-monoˡ-≤ ∣ open⁻ ss Z ∣ l≥2))
    (N.≤-reflexive (sym (size-split ss Z))))
