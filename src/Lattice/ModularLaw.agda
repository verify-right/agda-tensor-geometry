{-# OPTIONS --safe --without-K #-}
-- The modular law in a strictly valued lattice.
--
-- A modular ℕ-valuation that is strict (a ≤ b and val a ≡ val b imply a ≈ b) forces the modular law
--     m ≤ c  ⇒  (x ∨ m) ∧ c ≈ m ∨ (x ∧ c).
-- Proof. L = m ∨ (x∧c) ≤ R = (x∨m) ∧ c by lattice laws. Valuation modularity, applied to
-- (m, x∧c), (x∨m, c), (x, c) and (x, m), gives
--     val L + val (x∧m) = val m + val (x∧c) = val R + val (x∧m).
-- Cancel val (x∧m); strictness gives L ≈ R. No further lattice axiom is used.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.ModularLaw {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (≤-antisym; +-cancelʳ-≡)
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)

module _ (V : Valuation) (strict : Strict V) where
  open Valuation V

  val-cong : ∀ {x y} → x ≈ y → val x ≡ val y
  val-cong e = ≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  private
    -- additive identities on the two sides, as balanced natural-number equations
    lhs-eq : ∀ m x c → m ≤ c → val (m ∨ (x ∧ c)) + val (x ∧ m) ≡ val m + val (x ∧ c)
    lhs-eq m x c m≤c = PE.trans (PE.cong (val (m ∨ (x ∧ c)) +_) (PE.sym meet≡)) (modular m (x ∧ c))
      where
      meet≡ : val (m ∧ (x ∧ c)) ≡ val (x ∧ m)
      meet≡ = ≤-antisym
        (val-mono (∧-greatest (trans (x∧y≤y _ _) (x∧y≤x _ _)) (x∧y≤x _ _)))
        (val-mono (∧-greatest (x∧y≤y _ _) (∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) m≤c))))

    open +-*-Solver using (solve; _:+_; _:=_)

    arith : ∀ xvc xc xvm xm R x m c → xvc + xc ≡ x + c → xvc + R ≡ xvm + c → xvm + xm ≡ x + m → R + xm ≡ m + xc
    arith xvc xc xvm xm R x m c hA hB hC = +-cancelʳ-≡ (xvc + xc) _ _
      (PE.trans (solve 5 (λ xvc xc xm R z → (R :+ xm) :+ (xvc :+ xc) := (xvc :+ R) :+ (xm :+ xc)) PE.refl xvc xc xm R 0)
        (PE.trans (PE.cong (_+ (xm + xc)) hB)
          (PE.trans (solve 5 (λ xvm c xm xc z → (xvm :+ c) :+ (xm :+ xc) := (xvm :+ xm) :+ (c :+ xc)) PE.refl xvm c xm xc 0)
            (PE.trans (PE.cong (_+ (c + xc)) hC)
              (PE.trans (solve 5 (λ x m c xc z → (x :+ m) :+ (c :+ xc) := m :+ ((x :+ c) :+ xc)) PE.refl x m c xc 0)
                (PE.trans (PE.sym (PE.cong (λ t → m + (t + xc)) hA))
                  (solve 5 (λ m xvc xc z w → m :+ ((xvc :+ xc) :+ xc) := (m :+ xc) :+ (xvc :+ xc)) PE.refl m xvc xc 0 0)))))))

    rhs-eq : ∀ m x c → m ≤ c → val ((x ∨ m) ∧ c) + val (x ∧ m) ≡ val m + val (x ∧ c)
    rhs-eq m x c m≤c = arith (val (x ∨ c)) (val (x ∧ c)) (val (x ∨ m)) (val (x ∧ m)) (val ((x ∨ m) ∧ c)) (val x) (val m) (val c)
      (modular x c) (PE.subst (λ t → t + val ((x ∨ m) ∧ c) ≡ val (x ∨ m) + val c) join≡ (modular (x ∨ m) c)) (modular x m)
      where
      join≡ : val ((x ∨ m) ∨ c) ≡ val (x ∨ c)
      join≡ = ≤-antisym (val-mono (∨-least (∨-least (x≤x∨y _ _) (trans m≤c (y≤x∨y x c))) (y≤x∨y _ _)))
                        (val-mono (∨-least (trans (x≤x∨y x m) (x≤x∨y _ _)) (y≤x∨y _ _)))

  -- Balanced form of the modular law: ρ((x∨m)∧c) − ρ m = ρ(x∧c) − ρ(x∧m).
  shift : ∀ m x c → m ≤ c → val ((x ∨ m) ∧ c) + val (x ∧ m) ≡ val m + val (x ∧ c)
  shift = rhs-eq

  -- Modular law.
  modular-law : ∀ {m c} x → m ≤ c → ((x ∨ m) ∧ c) ≈ (m ∨ (x ∧ c))
  modular-law {m} {c} x m≤c = Eq.sym (strict L≤R (+-cancelʳ-≡ (val (x ∧ m)) _ _ (PE.trans (lhs-eq m x c m≤c) (PE.sym (rhs-eq m x c m≤c)))))
    where
    L≤R : (m ∨ (x ∧ c)) ≤ ((x ∨ m) ∧ c)
    L≤R = ∨-least (∧-greatest (y≤x∨y x m) m≤c) (∧-greatest (trans (x∧y≤x _ _) (x≤x∨y x m)) (x∧y≤y _ _))
