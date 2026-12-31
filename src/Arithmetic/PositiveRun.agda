{-# OPTIONS --safe --without-K #-}
-- n advances of a positive-part step.
--
-- A run records a starting Steps value and n advances. An advance from
-- s to t assumes old t ≡ next s, that every second coordinate of old s
-- lies in [-B, B], and that the cross sum of old s is nonpositive. The
-- quantity of the run is the positive-part square after those advances:
-- base (old s) when n is zero, and the quantity of the remaining run
-- otherwise.
--
-- Each stored step adds one cell to both next and old, so the two lists
-- have the same length. A link old t ≡ next s keeps that length, and
-- therefore keeps the coefficient
--
--   c = natℚ (length (old s)) * (B * B).
--
-- PositiveBound.grow-bound, which receives 0 ≤ B, says that one advance
-- raises the square by at most c. PositiveAdvance.advance-base identifies
-- the next square with that growth. The advances are a chain of n
-- increments of c, and BoundChain.chain-le gives
--
--   value r ≤ base (old s) + natℚ n * c.
--
-- The backward direction builds a run from its end. Given a head ps of
-- pairs that is AlignedP with the steps t of a run, lift gives the steps s
-- with old s ≡ ps and next s ≡ old t. extend then returns a run from s one
-- step longer, and extend-value shows that its value is the value of the
-- tail run.

module Arithmetic.PositiveRun where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; length; _∷_; [])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Unit.Base using (⊤; tt)
open import Arithmetic.PositiveAdvance as Adv using (Steps; old; next; advance-base)
open import Arithmetic.PositiveBound using (InBound; grow-bound)
open import Arithmetic.PositiveIncrement using (base; grow; cross)
open import Arithmetic.PositivePartSquare using (pos)
open import Arithmetic.BoundChain as BC using (Chain; chain-le)
open import Arithmetic.NatRational using (natℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

-- Both lists gain one cell per stored step.
next-length : ∀ s → length (next s) ≡ length (old s)
next-length Adv.[]              = refl
next-length (Adv.step _ _ _ s) = cong suc (next-length s)

-- A link to the advanced list preserves that common length.
link-length : ∀ {s t} → old t ≡ next s → length (old t) ≡ length (old s)
link-length {s} eq = trans (cong length eq) (next-length s)

-- A starting state and n recorded advances.
data Run (B : ℚ) : Steps → ℕ → Set where
  stop : ∀ s → Run B s zero
  more : ∀ {s t n} →
         All (InBound B) (old s) →
         cross (old s) ≤ 0ℚ →
         old t ≡ next s →
         Run B t n →
         Run B s (suc n)

-- The positive-part square after the recorded advances.
value : ∀ {B s n} → Run B s n → ℚ
value (stop s)       = base (old s)
value (more _ _ _ r) = value r

-- The advances form n increments of natℚ (length (old s)) * (B * B).
run-chain : ∀ {B s n} → 0ℚ ≤ B → (r : Run B s n) →
            Chain (natℚ (length (old s)) * (B * B))
                  (base (old s)) (value r) n
run-chain _ (stop _) = BC.stop
run-chain {B} 0≤B (more {s = s} {t = t} {n = n} bd c≤0 link tail) =
  BC.step inc moved
  where
  inc : grow (old s) ≤ base (old s) + natℚ (length (old s)) * (B * B)
  inc = grow-bound (old s) 0≤B bd c≤0

  cEq : natℚ (length (old t)) * (B * B) ≡
        natℚ (length (old s)) * (B * B)
  cEq = cong (λ k → natℚ k * (B * B)) (link-length link)

  bEq : base (old t) ≡ grow (old s)
  bEq = trans (cong base link) (advance-base s)

  moved : Chain (natℚ (length (old s)) * (B * B))
                (grow (old s)) (value tail) n
  moved = subst₂ (λ c m → Chain c m (value tail) n) cEq bEq
                 (run-chain 0≤B tail)

-- n advances raise the positive-part square by at most n copies of c.
run-le : ∀ {B s n} → 0ℚ ≤ B → (r : Run B s n) →
         value r ≤ base (old s) + natℚ n * (natℚ (length (old s)) * (B * B))
run-le 0≤B r = chain-le (run-chain 0≤B r)

-- Backward extension. A head of pairs ps can precede the steps t when the
-- first coordinate of each pair is the advanced value of that pair and the
-- second coordinates are supplied by t. AlignedP ps t records exactly this
-- condition: pos (x + y) ≡ x' for each pair (x , y) of ps against the step
-- x' of t. Lengths agree by construction.
AlignedP : List (ℚ × ℚ) → Steps → Set
AlignedP [] Adv.[]                      = ⊤
AlignedP ((x , y) ∷ ps) (Adv.step x' _ _ t) = (pos (x + y) ≡ x') × AlignedP ps t
AlignedP _ _                                = ⊥

-- Every aligned head is the old list of some steps s whose next list is
-- the old list of t. The stored third coordinate of each new step is the
-- second coordinate of the corresponding step of t.
lift : ∀ ps t → AlignedP ps t →
       Σ Steps (λ s → (old s ≡ ps) × (next s ≡ old t))
lift [] Adv.[] _ = Adv.[] , refl , refl
lift ((x , y) ∷ ps) (Adv.step x' y' _ t) (eq , al) with lift ps t al
... | s , o , nx =
  Adv.step x y y' s , cong ((x , y) ∷_) o
    , cong₂ _∷_ (cong (λ z → (z , y')) eq) nx
lift [] (Adv.step _ _ _ _) ()
lift ((_ , _) ∷ _) Adv.[] ()

-- Prepend one head to a run. The head must satisfy the box and cross
-- conditions of more. The tail run keeps its quantity: value is unchanged.
extend : ∀ {B n} ps t → AlignedP ps t → All (InBound B) ps → cross ps ≤ 0ℚ →
         Run B t n → Σ Steps (λ s → (old s ≡ ps) × Run B s (suc n))
extend ps t al bd c≤0 r with lift ps t al
... | s , o , nx =
  s , o , more (subst (All _) (sym o) bd)
               (subst (λ z → cross z ≤ 0ℚ) (sym o) c≤0)
               (sym nx) r

-- The extension keeps the quantity of the tail run.
extend-value : ∀ {B n} ps t (al : AlignedP ps t) bd c≤0 (r : Run B t n) →
               value (proj₂ (proj₂ (extend {B} {n} ps t al bd c≤0 r))) ≡ value r
extend-value ps t al bd c≤0 r with lift ps t al
extend-value ps t al bd c≤0 r | s , o , nx = refl
