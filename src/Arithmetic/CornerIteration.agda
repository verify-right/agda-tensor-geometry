{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem A.11(a), several moving legs.
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- Write m = 2 p_mid, d = p00 + p11 and x = p01 + p10.
-- U t expresses (t+1)m ≤ td+x. The mixed weight is 1/(2(t+1)).
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.CornerIteration {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_; ×-homo-+; ×-homo-1)
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)
open import Data.Nat.Base using (ℕ; suc; zero; _+_)

mix : ℕ → Carrier → Carrier → Carrier
mix t d x = (t × d) ∙ x

U : ℕ → Carrier → Carrier → Carrier → Set _
U t m d x = mix t m m ≤ mix t d x

next : ℕ → ℕ
next t = suc (t + t)

-- The two copies of td are joined to d+x after the route correction.
expand : ∀ t d x → mix (next t) d x ≈ (((t × d) ∙ (t × d)) ∙ (d ∙ x))
expand t d x = trans (∙-cong (trans (∙-cong refl (×-homo-+ d t t))
  (comm d ((t × d) ∙ (t × d)))) refl) (assoc _ d x)

doubled : ∀ t m → mix (next t) m m ≈ (mix t m m ∙ mix t m m)
doubled t m = trans (expand t m m) (medial (t × m) (t × m) m m)

initial : ∀ d x → mix 1 d x ≈ (d ∙ x)
initial d x = ∙-cong (×-homo-1 d) refl

private
  average : ∀ t d x → (mix (next t) d x ∙ mix 1 d x) ≈
    (mix (suc t) d x ∙ mix (suc t) d x)
  average t d x = trans (∙-cong (expand t d x) (initial d x))
    (trans (assoc _ (d ∙ x) (d ∙ x))
    (trans (medial (t × d) (t × d) (d ∙ x) (d ∙ x)) (∙-cong rearrange rearrange)))
    where
    rearrange : ((t × d) ∙ (d ∙ x)) ≈ mix (suc t) d x
    rearrange = trans (sym (assoc (t × d) d x)) (∙-cong (comm (t × d) d) refl)

-- Averaging the halved inequality with the initial one fills the next
-- integer denominator. This avoids taking a limit of dyadic weights.
advance : (∀ a b → (a ∙ a) ≤ (b ∙ b) → a ≤ b) →
  ∀ t m d x → U (next t) m d x → U 1 m d x → U (suc t) m d x
advance halve t m d x h base = halve _ _
  (chain (ref (sym (average t m m))) (chain (mono h base) (ref (average t d x))))

-- Every instance at the same moving-leg count must be available to
-- apply the induction hypothesis to the two new split tensors.
module Family {a} (T : Set a) (m d x : T → Carrier)
  (base : ∀ v → U 1 (m v) (d v) (x v))
  (improve : ∀ t → (∀ v → U (suc t) (m v) (d v) (x v)) →
    ∀ v → U (next (suc t)) (m v) (d v) (x v))
  (halve : ∀ a b → (a ∙ a) ≤ (b ∙ b) → a ≤ b) where

  all : ∀ i v → U (suc i) (m v) (d v) (x v)
  all zero = base
  all (suc i) v = advance halve (suc i) (m v) (d v) (x v)
    (improve i (all i) v) (base v)

  midpoint : Archimedean → ∀ v → ε ≤ m v → m v ≤ d v
  midpoint arch v pos = arch (m v) (d v) (x v) λ i →
    chain (ref (sym (identityʳ (suc i × m v)))) (chain (mono (ref refl) pos) (all i v))
