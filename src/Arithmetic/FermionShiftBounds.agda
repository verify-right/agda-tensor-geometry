{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionShiftBounds where

-- Integer bounds on the doubled energy of the intermediate state in the
-- two products of the fermionic coefficient identity.
--
-- Source: the energy estimates inside
-- [`Fermion.coefficientIdentity_of_truncated`](
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionCutoff.lean),
-- isolated from the state type. Natural numbers e ≤ E (input weight) and
-- u, v ≤ H (left and right label weights) and the multiplier index a are
-- cast to ℤ; the shift s is an integer.
--
--   forward  (shift s − a):        e + v + 2(s − a)         ≤ E + H + 2s
--   reverse  (shift −s − 1 − L + a, a ≤ L):
--                                  e + u + 2(−s − 1 − L + a) ≤ E + H − 2s − 2
--
-- The forward bound needs only a ≥ 0, which holds for a : ℕ. When a ≤ L
-- the reverse shift is at most −s − 1, so the reverse weight is at most
-- E + H + 2(−s − 1) = E + H − 2s − 2: the reverse cutoff E + H − 2s holds
-- with 2 to spare.
--
-- The cutoffs stay in ℤ. The intermediate weight is a natural number, so
-- it exists only when its bound is nonnegative (`forward-empty`,
-- `reverse-empty`). Truncating a negative cutoff to 0 would admit the
-- vacuum, of weight 0, as an intermediate state. For E = 0, H = 1, s = 1
-- the reverse cutoff is −1 (see Arithmetic.FermionShiftBoundsExample).

open import Data.Empty using (⊥)
open import Data.Integer.Base
open import Data.Integer.Properties
  using ( ≤-trans; ≤-reflexive; ≤-<-trans; <-trans; +-mono-≤; +-monoʳ-≤
        ; +-monoˡ-≤; *-monoˡ-≤-nonNeg; i-j≤i; +-assoc; +-inverseˡ
        ; +-identityʳ; *-distribˡ-+; neg-distribʳ-*; drop‿+<+; i≤i+j
        ; module ≤-Reasoning)
open import Data.Nat.Base as ℕ using (ℕ; s≤s; z≤n)
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; cong; sym)

------------------------------------------------------------------------
-- Forward product

forward-bound : ∀ {E H e v a} (s : ℤ) → e ℕ.≤ E → v ℕ.≤ H →
  + e + + v + + 2 * (s - + a) ≤ + E + + H + + 2 * s
forward-bound {a = a} s e≤E v≤H =
  +-mono-≤ (+-mono-≤ (+≤+ e≤E) (+≤+ v≤H)) (*-monoˡ-≤-nonNeg (+ 2) (i-j≤i s (+ a)))

------------------------------------------------------------------------
-- Reverse product

-- Adding back at most what was subtracted cannot exceed the start.
reflected : ∀ x {L a} → a ℕ.≤ L → x - + L + + a ≤ x
reflected x {L} {a} a≤L = begin
  x - + L + + a     ≤⟨ +-monoʳ-≤ (x - + L) (+≤+ a≤L) ⟩
  x - + L + + L     ≡⟨ +-assoc x (- + L) (+ L) ⟩
  x + (- + L + + L) ≡⟨ cong (_+_ x) (+-inverseˡ (+ L)) ⟩
  x + 0ℤ            ≡⟨ +-identityʳ x ⟩
  x                 ∎
  where open ≤-Reasoning

-- The forward cutoff at shift −s − 1 is the reverse cutoff minus 2.
shifted-cutoff : ∀ E H s →
  + E + + H + + 2 * (- s - + 1) + + 2 ≡ + E + + H - + 2 * s
shifted-cutoff E H s = begin
  + E + + H + + 2 * (- s - + 1) + + 2     ≡⟨ +-assoc (+ E + + H) (+ 2 * (- s - + 1)) (+ 2) ⟩
  + E + + H + (+ 2 * (- s - + 1) + + 2)   ≡⟨ cong (_+_ (+ E + + H)) inner ⟩
  + E + + H - + 2 * s                     ∎
  where
  open ≡.≡-Reasoning
  inner : + 2 * (- s - + 1) + + 2 ≡ - (+ 2 * s)
  inner = begin
    + 2 * (- s - + 1) + + 2          ≡⟨ cong (λ t → t + + 2) (*-distribˡ-+ (+ 2) (- s) (- + 1)) ⟩
    + 2 * - s + - + 2 + + 2          ≡⟨ +-assoc (+ 2 * - s) (- + 2) (+ 2) ⟩
    + 2 * - s + (- + 2 + + 2)        ≡⟨ cong (_+_ (+ 2 * - s)) (+-inverseˡ (+ 2)) ⟩
    + 2 * - s + 0ℤ                   ≡⟨ +-identityʳ _ ⟩
    + 2 * - s                        ≡⟨ sym (neg-distribʳ-* (+ 2) s) ⟩
    - (+ 2 * s)                      ∎

-- Sharp form: the reverse weight plus 2 stays below the reverse cutoff.
reverse-bound-sharp : ∀ {E H L e u a} (s : ℤ) → e ℕ.≤ E → u ℕ.≤ H → a ℕ.≤ L →
  + e + + u + + 2 * (- s - + 1 - + L + + a) + + 2 ≤ + E + + H - + 2 * s
reverse-bound-sharp {E} {H} s e≤E u≤H a≤L = ≤-trans
  (+-monoˡ-≤ (+ 2)
    (+-mono-≤ (+-mono-≤ (+≤+ e≤E) (+≤+ u≤H))
              (*-monoˡ-≤-nonNeg (+ 2) (reflected (- s - + 1) a≤L))))
  (≤-reflexive (shifted-cutoff E H s))

reverse-bound : ∀ {E H L e u a} (s : ℤ) → e ℕ.≤ E → u ℕ.≤ H → a ℕ.≤ L →
  + e + + u + + 2 * (- s - + 1 - + L + + a) ≤ + E + + H - + 2 * s
reverse-bound s e≤E u≤H a≤L =
  ≤-trans (i≤i+j _ (+ 2)) (reverse-bound-sharp s e≤E u≤H a≤L)

------------------------------------------------------------------------
-- No nonnegative weight below a negative bound

nonnegative-not-negative : ∀ {w} → + w < 0ℤ → ⊥
nonnegative-not-negative (+<+ ())

forward-empty : ∀ {E H e v a} (s : ℤ) (w : ℕ) → e ℕ.≤ E → v ℕ.≤ H →
  + w ≡ + e + + v + + 2 * (s - + a) → + E + + H + + 2 * s < 0ℤ → ⊥
forward-empty s w e≤E v≤H w≡ neg = nonnegative-not-negative
  (≤-<-trans (≤-trans (≤-reflexive w≡) (forward-bound s e≤E v≤H)) neg)

-- With the saving of 2, a reverse cutoff of 0 or 1 already excludes every
-- intermediate state.
reverse-empty-sharp : ∀ {E H L e u a} (s : ℤ) (w : ℕ) →
  e ℕ.≤ E → u ℕ.≤ H → a ℕ.≤ L →
  + w ≡ + e + + u + + 2 * (- s - + 1 - + L + + a) →
  + E + + H - + 2 * s < + 2 → ⊥
reverse-empty-sharp s w e≤E u≤H a≤L w≡ small =
  ℕ.<⇒≱ (drop‿+<+ w+2<2) (ℕ.m≤n+m 2 w)
  where
  w+2<2 : + w + + 2 < + 2
  w+2<2 = ≤-<-trans
    (≤-trans (+-monoˡ-≤ (+ 2) (≤-reflexive w≡)) (reverse-bound-sharp s e≤E u≤H a≤L))
    small

reverse-empty : ∀ {E H L e u a} (s : ℤ) (w : ℕ) →
  e ℕ.≤ E → u ℕ.≤ H → a ℕ.≤ L →
  + w ≡ + e + + u + + 2 * (- s - + 1 - + L + + a) →
  + E + + H - + 2 * s < 0ℤ → ⊥
reverse-empty s w e≤E u≤H a≤L w≡ neg =
  reverse-empty-sharp s w e≤E u≤H a≤L w≡ (<-trans neg (+<+ (s≤s z≤n)))
