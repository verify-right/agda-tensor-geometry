{-# OPTIONS --safe --without-K #-}
-- Weighted meet degrees D_μ(x) = Σ_b w_b · val (x ∧ b) on a valued lattice.
--
-- Each x ↦ val (x ∧ b) is supermodular, because x ↦ x ∧ b is monotone and meets distribute
-- over the valuation's modular identity as
--     val (x∧b) + val (y∧b) = val ((x∧b)∨(y∧b)) + val ((x∧b)∧(y∧b))
--                            ≤ val ((x∨y)∧b) + val ((x∧y)∧b).
-- Non-negative weights preserve supermodularity, so D_μ is an admissible HN degree
-- (`HN.Series.Core`). With μ the uniform measure on an orbit it is the weighted loss of
-- Polishchuk–Ryan (see the Cornut study §6.5): minimising the loss is maximising D_μ − t·val.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.WeightedDegree {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive; +-mono-≤; *-monoʳ-≤; *-distribˡ-+; +-comm; +-assoc)
open import Data.Integer.Base using (ℤ; +_; +≤+) renaming (_≤_ to _≤ᶻ_; _+_ to _+ᶻ_)
open import Data.Integer.Properties using (pos-+)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)

module Core (V : Valuation) where
  open Valuation V

  val-cong : ∀ {x y} → x ≈ y → val x ≡ val y
  val-cong e = Data.Nat.Properties.≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  -- One summand is supermodular.
  meet-super : ∀ b x y → val (x ∧ b) + val (y ∧ b) ≤ₙ val ((x ∧ y) ∧ b) + val ((x ∨ y) ∧ b)
  meet-super b x y = ≤-trans (≤-reflexive (PE.sym (modular (x ∧ b) (y ∧ b))))
    (≤-trans (+-mono-≤ (val-mono j≤) (val-mono m≤)) (≤-reflexive (+-comm (val ((x ∨ y) ∧ b)) (val ((x ∧ y) ∧ b)))))
    where
    -- (x∧b)∨(y∧b) ≤ (x∨y)∧b and (x∧b)∧(y∧b) ≤ (x∧y)∧b
    j≤ : ((x ∧ b) ∨ (y ∧ b)) ≤ ((x ∨ y) ∧ b)
    j≤ = ∧-greatest (∨-least (trans (x∧y≤x x b) (x≤x∨y x y)) (trans (x∧y≤x y b) (y≤x∨y x y)))
                    (∨-least (x∧y≤y x b) (x∧y≤y y b))
    m≤ : ((x ∧ b) ∧ (y ∧ b)) ≤ ((x ∧ y) ∧ b)
    m≤ = ∧-greatest (∧-greatest (trans (x∧y≤x _ _) (x∧y≤x x b)) (trans (x∧y≤y _ _) (x∧y≤x y b)))
                    (trans (x∧y≤x _ _) (x∧y≤y x b))

  -- A weight family: pairs (w, b).
  Dℕ : List (ℕ × A) → A → ℕ
  Dℕ [] x = 0
  Dℕ ((w , b) ∷ μ) x = w * val (x ∧ b) + Dℕ μ x

  Dℕ-super : ∀ μ x y → Dℕ μ x + Dℕ μ y ≤ₙ Dℕ μ (x ∧ y) + Dℕ μ (x ∨ y)
  Dℕ-super [] x y = ≤-reflexive PE.refl
  Dℕ-super ((w , b) ∷ μ) x y = ≤-trans (≤-reflexive (rearr (w * val (x ∧ b)) (Dℕ μ x) (w * val (y ∧ b)) (Dℕ μ y)))
    (≤-trans (+-mono-≤ (≤-trans (≤-reflexive (PE.sym (*-distribˡ-+ w _ _))) (≤-trans (*-monoʳ-≤ w (meet-super b x y)) (≤-reflexive (*-distribˡ-+ w _ _)))) (Dℕ-super μ x y))
      (≤-reflexive (PE.sym (rearr (w * val ((x ∧ y) ∧ b)) (Dℕ μ (x ∧ y)) (w * val ((x ∨ y) ∧ b)) (Dℕ μ (x ∨ y))))))
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    open +-*-Solver
    rearr : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
    rearr = solve 4 (λ p q r s → (p :+ q) :+ (r :+ s) := (p :+ r) :+ (q :+ s)) PE.refl

  meet-cong : ∀ b {x y} → x ≈ y → val (x ∧ b) ≡ val (y ∧ b)
  meet-cong b e = ≤-antisym
    (val-mono (∧-greatest (trans (x∧y≤x _ b) (reflexive e)) (x∧y≤y _ b)))
    (val-mono (∧-greatest (trans (x∧y≤x _ b) (reflexive (Eq.sym e))) (x∧y≤y _ b)))

  Dℕ-cong : ∀ μ {x y} → x ≈ y → Dℕ μ x ≡ Dℕ μ y
  Dℕ-cong [] e = PE.refl
  Dℕ-cong ((w , b) ∷ μ) e = PE.cong₂ _+_ (PE.cong (w *_) (meet-cong b e)) (Dℕ-cong μ e)

  -- The integer-valued degree used by the HN modules.
  Dμ : List (ℕ × A) → A → ℤ
  Dμ μ x = + Dℕ μ x

  Dμ-cong : ∀ μ {x y} → x ≈ y → Dμ μ x ≡ Dμ μ y
  Dμ-cong μ e = PE.cong +_ (Dℕ-cong μ e)

  Dμ-super : ∀ μ x y → Dμ μ x +ᶻ Dμ μ y ≤ᶻ Dμ μ (x ∧ y) +ᶻ Dμ μ (x ∨ y)
  Dμ-super μ x y = ≤ᶻ-trans (≤ᶻ-reflexive (PE.sym (pos-+ (Dℕ μ x) (Dℕ μ y))))
    (≤ᶻ-trans (+≤+ (Dℕ-super μ x y)) (≤ᶻ-reflexive (pos-+ (Dℕ μ (x ∧ y)) (Dℕ μ (x ∨ y)))))
    where open import Data.Integer.Properties using () renaming (≤-trans to ≤ᶻ-trans; ≤-reflexive to ≤ᶻ-reflexive)
