{-# OPTIONS --safe --without-K #-}
-- Modular ℕ-valued lattices and the relative size rel a b = val (a ∨ b) − val b.
--
-- A valuation on a lattice is a monotone map val : L → ℕ with the modular
-- identity val (a ∨ b) + val (a ∧ b) = val a + val b. Examples: dimension on
-- the subspace lattice of a finite-dimensional vector space; log-cardinality
-- on subgroups of a finite abelian group (|A+B||A∩B| = |A||B|), written
-- additively in an exponent.
-- The relative size rel a b = val (a ∨ b) − val b = val a − val (a ∧ b)
-- measures how far a exceeds b. Results: zero exactly on inclusion up to
-- val, monotone in a, antitone in b, the directed triangle inequality
-- rel a c ≤ rel a b + rel b c, and contraction under joins and meets.
-- Source: `ValuedLattice`, `rel`, `rel_triangle`, `rel_inf_le`, `rel_sup_le`
-- (alpoge-lean-deobfuscated, Edition/P/Auxiliary/V/ValuedModularLatticesAndCompleteness.lean;
-- reading edition, to be traced to the verified original). Here the valuation
-- is ℕ-valued, so no real analysis or completeness is involved.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Valued {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)

record Valuation : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
  field
    val      : A → ℕ
    val-mono : ∀ {a b} → a ≤ b → val a ≤ₙ val b
    modular  : ∀ a b → val (a ∨ b) + val (a ∧ b) ≡ val a + val b

module _ (V : Valuation) where
  open Valuation V

  -- The core of the triangle inequality.
  core : ∀ a b c → val (a ∨ c) + val b ≤ₙ val (a ∨ b) + val (b ∨ c)
  core a b c = ≤-trans (+-mono-≤ (val-mono a∨c≤) (val-mono b≤)) (≤-reflexive (modular (a ∨ b) (b ∨ c)))
    where
    a∨c≤ : (a ∨ c) ≤ ((a ∨ b) ∨ (b ∨ c))
    a∨c≤ = ∨-least (trans (x≤x∨y a b) (x≤x∨y (a ∨ b) (b ∨ c))) (trans (y≤x∨y b c) (y≤x∨y (a ∨ b) (b ∨ c)))
    b≤ : b ≤ ((a ∨ b) ∧ (b ∨ c))
    b≤ = ∧-greatest (y≤x∨y a b) (x≤x∨y b c)

  rel : A → A → ℕ
  rel a b = val (a ∨ b) ∸ val b

  -- Natural-number arithmetic behind the triangle inequality.
  tri-nat : ∀ X Y Z b c → X + b ≤ₙ Y + Z → b ≤ₙ Y → c ≤ₙ Z → X ∸ c ≤ₙ (Y ∸ b) + (Z ∸ c)
  tri-nat X Y Z b c h hb hc = m≤n+o⇒m∸n≤o X c (+-cancelʳ-≤ b X _ step)
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    u = Y ∸ b
    w = Z ∸ c
    Y≡ : u + b ≡ Y
    Y≡ = m∸n+n≡m hb
    Z≡ : w + c ≡ Z
    Z≡ = m∸n+n≡m hc
    comm : (u + b) + (w + c) ≡ (c + (u + w)) + b
    comm = +-*-Solver.solve 4 (λ u b w c → (u :+ b) :+ (w :+ c) := (c :+ (u :+ w)) :+ b) P.refl u b w c
      where open +-*-Solver
    step : X + b ≤ₙ (c + (u + w)) + b
    step = ≤-trans h (≤-trans (≤-reflexive (sym′ (cong₂′ Y≡ Z≡))) (≤-reflexive comm))
      where
      sym′ : ∀ {x y : ℕ} → x ≡ y → y ≡ x
      sym′ P.refl = P.refl
      cong₂′ : ∀ {x x′ y y′ : ℕ} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
      cong₂′ P.refl P.refl = P.refl

  rel-triangle : ∀ a b c → rel a c ≤ₙ rel a b + rel b c
  rel-triangle a b c = tri-nat (val (a ∨ c)) (val (a ∨ b)) (val (b ∨ c)) (val b) (val c)
    (core a b c) (val-mono (y≤x∨y a b)) (val-mono (y≤x∨y b c))

  rel-zero : ∀ {a b} → a ≤ b → rel a b ≡ 0
  rel-zero {a} {b} h = m≤n⇒m∸n≡0 (val-mono (∨-least h (reflexive Eq.refl)))

  rel-mono-left : ∀ {a a′} b → a ≤ a′ → rel a b ≤ₙ rel a′ b
  rel-mono-left {a} {a′} b h = ∸-monoˡ-≤ (val b) (val-mono (∨-least (trans h (x≤x∨y a′ b)) (y≤x∨y a′ b)))

  sup-nat : ∀ X Y W b → X + b ≤ₙ Y + W → b ≤ₙ Y → X ∸ W ≤ₙ Y ∸ b
  sup-nat X Y W b h hb = m≤n+o⇒m∸n≤o X W (+-cancelʳ-≤ b X _ (≤-trans h (≤-reflexive eq)))
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    u = Y ∸ b
    Y≡ : u + b ≡ Y
    Y≡ = m∸n+n≡m hb
    eq : Y + W ≡ (W + u) + b
    eq = P.trans (P.cong (_+ W) (P.sym Y≡)) (+-*-Solver.solve 3 (λ u b w → (u :+ b) :+ w := (w :+ u) :+ b) P.refl u b W)
      where open +-*-Solver

  -- Joining a common element does not increase relative size.
  rel-sup-le : ∀ a b c → rel (a ∨ c) (b ∨ c) ≤ₙ rel a b
  rel-sup-le a b c = sup-nat X (val (a ∨ b)) W (val b) step (val-mono (y≤x∨y a b))
    where
    X = val ((a ∨ c) ∨ (b ∨ c))
    W = val (b ∨ c)
    U = (a ∨ b) ∨ (b ∨ c)
    ≈U : (a ∨ c) ∨ (b ∨ c) ≤ U
    ≈U = ∨-least (∨-least (trans (x≤x∨y a b) (x≤x∨y (a ∨ b) (b ∨ c))) (trans (y≤x∨y b c) (y≤x∨y (a ∨ b) (b ∨ c))))
                 (y≤x∨y (a ∨ b) (b ∨ c))
    b≤ : b ≤ ((a ∨ b) ∧ (b ∨ c))
    b≤ = ∧-greatest (y≤x∨y a b) (x≤x∨y b c)
    step : X + val b ≤ₙ val (a ∨ b) + W
    step = ≤-trans (+-mono-≤ (val-mono ≈U) (val-mono b≤)) (≤-reflexive (modular (a ∨ b) (b ∨ c)))

  -- The two descriptions of the relative size agree: rel a b = val a − val (a ∧ b).
  rel-meet : ∀ a b → rel a b ≡ val a ∸ val (a ∧ b)
  rel-meet a b = P.trans (P.sym (m+n∸n≡m r (val (a ∧ b)))) (P.cong (_∸ val (a ∧ b)) eq)
    where
    r = rel a b
    hb : val b ≤ₙ val (a ∨ b)
    hb = val-mono (y≤x∨y a b)
    r+b : r + val b ≡ val (a ∨ b)
    r+b = m∸n+n≡m hb
    eq : r + val (a ∧ b) ≡ val a
    eq = +-cancelʳ-≡ (val b) _ _
      (P.trans (swap3 r (val (a ∧ b)) (val b)) (P.trans (P.cong (_+ val (a ∧ b)) r+b) (modular a b)))
      where
      open import Data.Nat.Solver using (module +-*-Solver)
      swap3 : ∀ x y z → (x + y) + z ≡ (x + z) + y
      swap3 = +-*-Solver.solve 3 (λ x y z → (x :+ y) :+ z := (x :+ z) :+ y) P.refl
        where open +-*-Solver

  -- Enlarging the second argument does not increase the relative size.
  rel-anti-right : ∀ a {b b′} → b ≤ b′ → rel a b′ ≤ₙ rel a b
  rel-anti-right a {b} {b′} h = P.subst₂ _≤ₙ_ (P.sym (rel-meet a b′)) (P.sym (rel-meet a b))
    (∸-monoʳ-≤ (val a) (val-mono (∧-greatest (x∧y≤x a b) (trans (x∧y≤y a b) h))))

  -- Meeting with a common element does not increase relative size.
  rel-inf-le : ∀ a b c → rel (a ∧ c) (b ∧ c) ≤ₙ rel a b
  rel-inf-le a b c =
    P.subst₂ _≤ₙ_ (P.sym (rel-meet (a ∧ c) (b ∧ c))) (P.sym (rel-meet a b))
      (≤-trans (∸-monoʳ-≤ (val (a ∧ c)) (val-mono m1≤m2))
        (sup-nat (val (a ∧ c)) (val a) (val m1) (val (a ∧ b)) step (val-mono (x∧y≤x a b))))
    where
    m1 = (a ∧ c) ∧ (a ∧ b)
    m2 = (a ∧ c) ∧ (b ∧ c)
    J  = (a ∧ c) ∨ (a ∧ b)
    m1≤m2 : m1 ≤ m2
    m1≤m2 = ∧-greatest (x∧y≤x (a ∧ c) (a ∧ b))
              (∧-greatest (trans (x∧y≤y (a ∧ c) (a ∧ b)) (x∧y≤y a b))
                          (trans (x∧y≤x (a ∧ c) (a ∧ b)) (x∧y≤y a c)))
    J≤a : J ≤ a
    J≤a = ∨-least (x∧y≤x a c) (x∧y≤x a b)
    step : val (a ∧ c) + val (a ∧ b) ≤ₙ val a + val m1
    step = ≤-trans (≤-reflexive (P.sym (modular (a ∧ c) (a ∧ b)))) (+-mono-≤ (val-mono J≤a) ≤-refl)

  -- The symmetric distance dist a b = rel a b + rel b a.
  dist : A → A → ℕ
  dist a b = rel a b + rel b a

  dist-comm : ∀ a b → dist a b ≡ dist b a
  dist-comm a b = +-comm (rel a b) (rel b a)

  dist-triangle : ∀ a b c → dist a c ≤ₙ dist a b + dist b c
  dist-triangle a b c = ≤-trans (+-mono-≤ (rel-triangle a b c) (rel-triangle c b a)) (≤-reflexive rearr)
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    rearr : (rel a b + rel b c) + (rel c b + rel b a) ≡ (rel a b + rel b a) + (rel b c + rel c b)
    rearr = +-*-Solver.solve 4 (λ w x y z → (w :+ x) :+ (y :+ z) := (w :+ z) :+ (x :+ y)) P.refl (rel a b) (rel b c) (rel c b) (rel b a)
      where open +-*-Solver

  ------------------------------------------------------------------
  -- Compatibility with the setoid, and the gap of comparable elements

  val-cong : ∀ {a b} → a ≈ b → val a ≡ val b
  val-cong e = ≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  ∨-absorb : ∀ {x y} → x ≤ y → (y ∨ x) ≈ y
  ∨-absorb h = antisym (∨-least (reflexive Eq.refl) h) (x≤x∨y _ _)

  rel-gap : ∀ {x y} → x ≤ y → rel y x ≡ val y ∸ val x
  rel-gap h = P.cong (_∸ val _) (val-cong (∨-absorb h))

  dist-self : ∀ a → dist a a ≡ 0
  dist-self a = P.cong₂ _+_ (rel-zero (reflexive Eq.refl)) (rel-zero (reflexive Eq.refl))

  -- Strictness: equal valuations on comparable elements force equality.
  -- It is not part of `Valuation`: degenerate measurements (e.g. val = 0) are legitimate,
  -- but then `dist` is only a pseudometric.
  Strict : Set (c ⊔ ℓ₁ ⊔ ℓ₂)
  Strict = ∀ {a b} → a ≤ b → val a ≡ val b → a ≈ b

  module _ (strict : Strict) where

    rel-zero⇒≤ : ∀ {a b} → rel a b ≡ 0 → a ≤ b
    rel-zero⇒≤ {a} {b} r0 = trans (x≤x∨y a b) (reflexive (Eq.sym b≈))
      where
      le : val (a ∨ b) ≤ₙ val b
      le = m∸n≡0⇒m≤n r0
      b≈ : b ≈ (a ∨ b)
      b≈ = strict (y≤x∨y a b) (≤-antisym (val-mono (y≤x∨y a b)) le)

    dist-zero⇒≈ : ∀ {a b} → dist a b ≡ 0 → a ≈ b
    dist-zero⇒≈ {a} {b} d0 = antisym (rel-zero⇒≤ (m+n≡0⇒m≡0 (rel a b) d0)) (rel-zero⇒≤ (m+n≡0⇒n≡0 (rel a b) d0))
