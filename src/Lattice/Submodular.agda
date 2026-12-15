{-# OPTIONS --safe --without-K #-}
-- Exact submodularity defect of the directed gaps of a modular valued lattice.
--
-- Fix a. Let g(x) = val (a ∧ x). With u = a ∧ x, w = a ∧ y the modular identity gives
--     val (u ∨ w) + val (a ∧ x ∧ y) = val (a ∧ x) + val (a ∧ y),
-- and u ∨ w ≤ a ∧ (x ∨ y). Hence the *defect*
--     δ(a; x, y) = val (a ∧ (x ∨ y)) − val ((a ∧ x) ∨ (a ∧ y))      (≥ 0, exact)
-- satisfies the balanced identity (`defect-identity`)
--     val (a ∧ x) + val (a ∧ y) + δ = val (a ∧ (x ∧ y)) + val (a ∧ (x ∨ y)).
-- Equivalently, for the directed gap d(a,x) = val a − val (a ∧ x) = rel a x:
--     d(a,x) + d(a,y) − d(a,x∧y) − d(a,x∨y) = δ(a; x, y).
-- So x ↦ rel a x is submodular, as is x ↦ rel x a (join with a), and so is the
-- symmetric distance; submodular functions are closed under sums and natural multiples.
-- Source: the submodularity step of the Polishchuk–Ryan almost-invariant-subspace argument;
-- the identity above is an exact form of it (no truncated subtraction in `defect-identity`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Submodular {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L

-- f is submodular.
Submod : (A → ℕ) → Set (c)
Submod f = ∀ x y → f (x ∧ y) + f (x ∨ y) ≤ₙ f x + f y

Submod-+ : ∀ {f g} → Submod f → Submod g → Submod (λ x → f x + g x)
Submod-+ {f} {g} sf sg x y = ≤-trans (≤-reflexive eq₁) (≤-trans (+-mono-≤ (sf x y) (sg x y)) (≤-reflexive eq₂))
  where
  open +-*-Solver
  eq₁ : (f (x ∧ y) + g (x ∧ y)) + (f (x ∨ y) + g (x ∨ y)) ≡ (f (x ∧ y) + f (x ∨ y)) + (g (x ∧ y) + g (x ∨ y))
  eq₁ = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) PE.refl (f (x ∧ y)) (g (x ∧ y)) (f (x ∨ y)) (g (x ∨ y))
  eq₂ : (f x + f y) + (g x + g y) ≡ (f x + g x) + (f y + g y)
  eq₂ = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) PE.refl (f x) (f y) (g x) (g y)

Submod-scale : ∀ k {f} → Submod f → Submod (λ x → k * f x)
Submod-scale k {f} sf x y = ≤-trans (≤-reflexive (PE.sym (*-distribˡ-+ k _ _))) (≤-trans (*-monoʳ-≤ k (sf x y)) (≤-reflexive (*-distribˡ-+ k _ _)))

module _ (V : Valuation) where
  open Valuation V
  open +-*-Solver

  -- Subtracting a bound preserves a balanced inequality (join side).
  sub-low : ∀ cc g₁ g₂ g₃ g₄ → cc ≤ₙ g₁ → cc ≤ₙ g₂ → g₁ + g₂ ≤ₙ g₃ + g₄ →
            (g₁ ∸ cc) + (g₂ ∸ cc) ≤ₙ (g₃ ∸ cc) + (g₄ ∸ cc)
  sub-low cc g₁ g₂ g₃ g₄ c1 c2 h = +-cancelʳ-≤ (cc + cc) _ _ (≤-trans (≤-reflexive lhs) (≤-trans h (≤-trans rhs (≤-reflexive rhs′))))
    where
    lhs : ((g₁ ∸ cc) + (g₂ ∸ cc)) + (cc + cc) ≡ g₁ + g₂
    lhs = PE.trans (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) PE.refl (g₁ ∸ cc) (g₂ ∸ cc) cc cc)
                   (PE.cong₂ _+_ (m∸n+n≡m c1) (m∸n+n≡m c2))
    rhs : g₃ + g₄ ≤ₙ ((g₃ ∸ cc) + cc) + ((g₄ ∸ cc) + cc)
    rhs = +-mono-≤ (≤-trans (m≤n+m∸n g₃ cc) (≤-reflexive (+-comm cc _))) (≤-trans (m≤n+m∸n g₄ cc) (≤-reflexive (+-comm cc _)))
    rhs′ : ((g₃ ∸ cc) + cc) + ((g₄ ∸ cc) + cc) ≡ ((g₃ ∸ cc) + (g₄ ∸ cc)) + (cc + cc)
    rhs′ = solve 4 (λ a b c d → (a :+ c) :+ (b :+ d) := (a :+ b) :+ (c :+ d)) PE.refl (g₃ ∸ cc) (g₄ ∸ cc) cc cc

  -- Complementing against an upper bound reverses a balanced inequality (meet side).
  sub-high : ∀ T p q r s → p ≤ₙ T → q ≤ₙ T → r ≤ₙ T → s ≤ₙ T → r + s ≤ₙ p + q →
             (T ∸ p) + (T ∸ q) ≤ₙ (T ∸ r) + (T ∸ s)
  sub-high T p q r s hp hq hr hs h = +-cancelʳ-≤ (p + q) _ _ (≤-trans (≤-reflexive lhs) (≤-trans (≤-reflexive (PE.sym rhs)) (+-monoʳ-≤ ((T ∸ r) + (T ∸ s)) h)))
    where
    lhs : ((T ∸ p) + (T ∸ q)) + (p + q) ≡ (T ∸ p) + p + ((T ∸ q) + q)
    lhs = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) PE.refl (T ∸ p) (T ∸ q) p q
    rhs : ((T ∸ r) + (T ∸ s)) + (r + s) ≡ (T ∸ p) + p + ((T ∸ q) + q)
    rhs = PE.trans (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) PE.refl (T ∸ r) (T ∸ s) r s)
                   (PE.trans (PE.cong₂ _+_ (m∸n+n≡m hr) (m∸n+n≡m hs)) (PE.sym (PE.cong₂ _+_ (m∸n+n≡m hp) (m∸n+n≡m hq))))

  ------------------------------------------------------------------
  -- Meeting with a fixed element a.

  -- (a ∧ x) ∨ (a ∧ y) ≤ a ∧ (x ∨ y): the distributivity gap.
  sub-dist : ∀ a x y → ((a ∧ x) ∨ (a ∧ y)) ≤ (a ∧ (x ∨ y))
  sub-dist a x y = ∨-least (∧-greatest (x∧y≤x a x) (trans (x∧y≤y a x) (x≤x∨y x y)))
                           (∧-greatest (x∧y≤x a y) (trans (x∧y≤y a y) (y≤x∨y x y)))

  -- The exact defect.
  defect : A → A → A → ℕ
  defect a x y = val (a ∧ (x ∨ y)) ∸ val ((a ∧ x) ∨ (a ∧ y))

  -- Balanced identity: no truncated subtraction.
  defect-identity : ∀ a x y →
    (val (a ∧ x) + val (a ∧ y)) + defect a x y ≡ val (a ∧ (x ∧ y)) + val (a ∧ (x ∨ y))
  defect-identity a x y = PE.trans (PE.cong (_+ defect a x y) (PE.sym mod)) step
    where
    u = a ∧ x
    w = a ∧ y
    meet≈ : (u ∧ w) ≈ (a ∧ (x ∧ y))
    meet≈ = antisym
      (∧-greatest (trans (x∧y≤x u w) (x∧y≤x a x))
        (∧-greatest (trans (x∧y≤x u w) (x∧y≤y a x)) (trans (x∧y≤y u w) (x∧y≤y a y))))
      (∧-greatest (∧-greatest (x∧y≤x a (x ∧ y)) (trans (x∧y≤y a (x ∧ y)) (x∧y≤x x y)))
                  (∧-greatest (x∧y≤x a (x ∧ y)) (trans (x∧y≤y a (x ∧ y)) (x∧y≤y x y))))
    mod : val (u ∨ w) + val (u ∧ w) ≡ val u + val w
    mod = modular u w
    J = val (a ∧ (x ∨ y))
    Vv = val (u ∨ w)
    δ+V : defect a x y + Vv ≡ J
    δ+V = m∸n+n≡m (val-mono (sub-dist a x y))
    step : (Vv + val (u ∧ w)) + defect a x y ≡ val (a ∧ (x ∧ y)) + J
    step = PE.trans (solve 3 (λ v m d → (v :+ m) :+ d := m :+ (d :+ v)) PE.refl Vv (val (u ∧ w)) (defect a x y))
             (PE.trans (PE.cong₂ _+_ (val-cong V meet≈) δ+V) PE.refl)

  -- x ↦ val (a ∧ x) is supermodular.
  meet-supermod : ∀ a x y → val (a ∧ x) + val (a ∧ y) ≤ₙ val (a ∧ (x ∧ y)) + val (a ∧ (x ∨ y))
  meet-supermod a x y = ≤-trans (m≤m+n _ (defect a x y)) (≤-reflexive (defect-identity a x y))

  -- The directed gap rel a x = val a − val (a ∧ x) is submodular in x.
  rel-left-submod : ∀ a → Submod (rel V a)
  rel-left-submod a x y = PE.subst₂ _≤ₙ_ (PE.sym (PE.cong₂ _+_ (rel-meet V a (x ∧ y)) (rel-meet V a (x ∨ y))))
    (PE.sym (PE.cong₂ _+_ (rel-meet V a x) (rel-meet V a y)))
    (sub-high (val a) _ _ _ _ (val-mono (x∧y≤x a _)) (val-mono (x∧y≤x a _)) (val-mono (x∧y≤x a _)) (val-mono (x∧y≤x a _))
      (meet-supermod a x y))

  ------------------------------------------------------------------
  -- Joining with a fixed element a.

  join-submod-nat : ∀ a x y → val ((x ∧ y) ∨ a) + val ((x ∨ y) ∨ a) ≤ₙ val (x ∨ a) + val (y ∨ a)
  join-submod-nat a x y = ≤-trans (+-mono-≤ (val-mono lo) (val-mono hi)) (≤-reflexive (PE.trans (+-comm (val ((x ∨ a) ∧ (y ∨ a))) (val ((x ∨ a) ∨ (y ∨ a)))) (modular (x ∨ a) (y ∨ a))))
    where
    lo : ((x ∧ y) ∨ a) ≤ ((x ∨ a) ∧ (y ∨ a))
    lo = ∧-greatest (∨-least (trans (x∧y≤x x y) (x≤x∨y x a)) (y≤x∨y x a))
                    (∨-least (trans (x∧y≤y x y) (x≤x∨y y a)) (y≤x∨y y a))
    hi : ((x ∨ y) ∨ a) ≤ ((x ∨ a) ∨ (y ∨ a))
    hi = ∨-least (∨-least (trans (x≤x∨y x a) (x≤x∨y _ _)) (trans (x≤x∨y y a) (y≤x∨y _ _)))
                 (trans (y≤x∨y x a) (x≤x∨y _ _))

  -- x ↦ rel x a is submodular.
  rel-right-submod : ∀ a → Submod (λ x → rel V x a)
  rel-right-submod a x y = sub-low (val a) _ _ _ _ (val-mono (y≤x∨y _ a)) (val-mono (y≤x∨y _ a)) (join-submod-nat a x y)

  -- The symmetric distance is submodular in each variable.
  dist-submod : ∀ a → Submod (dist V a)
  dist-submod a = Submod-+ {rel V a} {λ x → rel V x a} (rel-left-submod a) (rel-right-submod a)
