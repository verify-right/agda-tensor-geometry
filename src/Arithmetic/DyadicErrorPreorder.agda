{-# OPTIONS --safe --without-K #-}
-- The preorder of dyadic two-error budgets on integers.
--
-- An integer error pair (G , L) satisfies the budget (q , m) when
--   * the divisible error G is a multiple of 2^q, and
--   * the small error L has absolute value at most m.
-- The set of such pairs is `Err q m`. Larger q and smaller m are stronger
-- budgets, so Err is antitone for the order
--   (q , m) ⊑ (q' , m')  iff  q' ≤ q  and  m ≤ m'.
-- Results (all for integers, proved constructively):
--   * `⊑-isPreorder`      ⊑ is reflexive and transitive.
--   * `Err-mono`          (q , m) ⊑ (q' , m') gives Err q m ⊆ Err q' m'
--                         (monotone under denominator loss: a residual
--                         divisible by 2^q is divisible by any 2^b, b ≤ q).
--   * `Err-add`           errors add: Err q m + Err q' m' ⊆ Err (q ⊓ q') (m + m').
--   * `Err-scale`         multiplication by an integer a with |a| ≤ k maps
--                         Err q m into Err q (k · m).
--   * `Err-even-radix`    for an even radix D = 2k, an error divisible by
--                         D^n is divisible by 2^h for h ≤ n, so a budget in
--                         radix D implies the budget in radix 2.
--   * `Err-product-divisible` the correction of a product (X + G)(Y + G')
--                         is divisible by 2^(q ⊓ q').
-- These are the arithmetic content of the dyadic comparison preorder in
-- "Arithmetic tensor geometry" (Sections 3-5); the full asymptotic
-- definition (powers, linear height maps, positive rate tolerances) is not
-- formalized here. Divisibility transport is `Arithmetic.EvenRadixError` and
-- `Arithmetic.SplitWeaken` (`dyadic-weaken`); Err is the scalar form of
-- `Integer.TwoError.Dyadic`.
-- Source: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.DyadicErrorPreorder where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _⊓_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary using (IsPreorder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; trans; sym; subst)

open import Arithmetic.EvenRadixError
  using (two; _∣_; ∣-trans; ^-∣; _^_; even-radix-error-∣)

------------------------------------------------------------------------
-- Budgets and their order

Budget : Set
Budget = ℕ × ℕ

infix 4 _⊑_
_⊑_ : Budget → Budget → Set
(q , m) ⊑ (q' , m') = q' ≤ q × m ≤ m'

⊑-refl : ∀ {b} → b ⊑ b
⊑-refl = NP.≤-refl , NP.≤-refl

⊑-trans : ∀ {a b c} → a ⊑ b → b ⊑ c → a ⊑ c
⊑-trans (p , r) (p' , r') = NP.≤-trans p' p , NP.≤-trans r r'

⊑-isPreorder : IsPreorder _≡_ _⊑_
⊑-isPreorder = record
  { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
  ; reflexive = λ { refl → ⊑-refl }
  ; trans = ⊑-trans }

------------------------------------------------------------------------
-- Error pairs: G divisible by 2^q, |L| ≤ m

record Err (q m : ℕ) (G L : ℤ) : Set where
  constructor err
  field
    divisible : two ^ q ∣ G
    small     : ∣ L ∣ ≤ m

-- Monotonicity (denominator loss): weaker budgets contain stronger ones.
Err-mono : ∀ {q m q' m' G L} → (q , m) ⊑ (q' , m') →
  Err q m G L → Err q' m' G L
Err-mono (q'≤q , m≤m') (err d s) =
  err (∣-trans (^-∣ two q'≤q) d) (NP.≤-trans s m≤m')

------------------------------------------------------------------------
-- Divisibility is closed under sums and multiples

∣-+ : ∀ {d x y} → d ∣ x → d ∣ y → d ∣ (x ℤ.+ y)
∣-+ {d} (a , ex) (b , ey) =
  a ℤ.+ b , trans (cong₂ ℤ._+_ ex ey) (sym (ZP.*-distribʳ-+ d a b))
  where
  cong₂ : ∀ {A B C : Set} (f : A → B → C) {a a' b b'} →
          a ≡ a' → b ≡ b' → f a b ≡ f a' b'
  cong₂ f refl refl = refl

∣-mulˡ : ∀ {d x} (c : ℤ) → d ∣ x → d ∣ (c ℤ.* x)
∣-mulˡ {d} c (a , e) =
  c ℤ.* a , trans (cong (c ℤ.*_) e) (sym (ZP.*-assoc c a d))

∣-mulʳ' : ∀ {d x} (c : ℤ) → d ∣ x → d ∣ (x ℤ.* c)
∣-mulʳ' {d} {x} c h = subst (d ∣_) (ZP.*-comm c x) (∣-mulˡ c h)

------------------------------------------------------------------------
-- Compatibility with + and scalar multiplication

Err-add : ∀ {q q' m m' G G' L L'} → Err q m G L → Err q' m' G' L' →
  Err (q ⊓ q') (ℕ._+_ m m') (G ℤ.+ G') (L ℤ.+ L')
Err-add {q} {q'} {L = L} {L'} (err d s) (err d' s') =
  err (∣-+ (∣-trans (^-∣ two (NP.m⊓n≤m q q')) d)
           (∣-trans (^-∣ two (NP.m⊓n≤n q q')) d'))
      (NP.≤-trans (ZP.∣i+j∣≤∣i∣+∣j∣ L L') (NP.+-mono-≤ s s'))

Err-scale : ∀ {q m k G L} (a : ℤ) → ∣ a ∣ ≤ k → Err q m G L →
  Err q (ℕ._*_ k m) (a ℤ.* G) (a ℤ.* L)
Err-scale {L = L} a a≤k (err d s) =
  err (∣-mulˡ a d)
      (NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ a L))
                  (NP.*-mono-≤ a≤k s))

-- (X + G)(Y + G') = XY + (G·Y + X·G' + G·G'); the correction is divisible
-- by 2^(q ⊓ q').
Err-product-divisible : ∀ {q q' G G'} (X Y : ℤ) →
  two ^ q ∣ G → two ^ q' ∣ G' →
  two ^ (q ⊓ q') ∣ ((G ℤ.* Y ℤ.+ X ℤ.* G') ℤ.+ G ℤ.* G')
Err-product-divisible {q} {q'} X Y d d' =
  ∣-+ (∣-+ (∣-mulʳ' Y dq) (∣-mulˡ X dq'))
      (∣-mulʳ' _ dq)
  where
  dq  = ∣-trans (^-∣ two (NP.m⊓n≤m q q')) d
  dq' = ∣-trans (^-∣ two (NP.m⊓n≤n q q')) d'

------------------------------------------------------------------------
-- Even radix: an error divisible by D^n, D = 2k, is divisible by 2^h, h ≤ n.

Err-even-radix : ∀ k n h {m G L} → h ≤ n →
  (two ℤ.* + k) ^ n ∣ G → ∣ L ∣ ≤ m → Err h m G L
Err-even-radix k n h {G = G} h≤n d s =
  err (even-radix-error-∣ k n h G h≤n d) s
