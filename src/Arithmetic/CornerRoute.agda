{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem A.11(a), the two corrected mixed corners.
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- The route costs below are doubled to avoid halves. The common wire
-- charge may depend on the power. The correction and sum losses may not.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.CornerRoute {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (cancel : ∀ x y d → (x ∙ d) ≤ (y ∙ d) → x ≤ y) where

open import Arithmetic.CornerIteration M _≤_ ref chain mono
open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
open import Algebra.Properties.CommutativeMonoid.Mult M
  using (_×_; ×-assocˡ; ×-distrib-+; ×-congˡ; ×-congʳ)
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial; xy∙z≈xz∙y)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as N
open import Data.Product.Base using (proj₁; proj₂) renaming (_×_ to _×ₚ_)

private
  id≤ : ∀ {a} → a ≤ a
  id≤ = ref refl

  scale : ∀ t {a b} → a ≤ b → (t × a) ≤ (t × b)
  scale zero h = id≤
  scale (suc t) h = mono h (scale t h)

  swap : ∀ t n d → (t × (n × d)) ≈ (n × (t × d))
  swap t n d = trans (×-assocˡ d t n)
    (trans (×-congˡ (N.*-comm t n)) (sym (×-assocˡ d n t)))

  normalize : ∀ t n d x w →
    mix t ((n × (d ∙ d)) ∙ w) ((n × (d ∙ x)) ∙ w) ≈
    ((n × mix (next t) d x) ∙ mix t w w)
  normalize t n d x w = trans (∙-cong (×-distrib-+ (n × (d ∙ d)) w t) refl)
    (trans (medial (t × (n × (d ∙ d))) (t × w) (n × (d ∙ x)) w)
      (∙-cong core refl))
    where
    core : ((t × (n × (d ∙ d))) ∙ (n × (d ∙ x))) ≈ (n × mix (next t) d x)
    core = trans (∙-cong (swap t n (d ∙ d)) refl)
      (trans (sym (×-distrib-+ (t × (d ∙ d)) (d ∙ x) n))
        (×-congʳ n (trans (∙-cong (×-distrib-+ d d t) refl) (sym (expand t d x)))))

-- On the diagonal corners only the baseline wires are needed. For the
-- mixed pair the split contributes d+x in place of twice x.
route : ∀ t n d x w loss m′ d′ x′ → U t m′ d′ x′ →
  d′ ≤ ((n × (d ∙ d)) ∙ w) →
  x′ ≤ (((n × (d ∙ x)) ∙ w) ∙ loss) →
  mix t m′ m′ ≤ (((n × mix (next t) d x) ∙ mix t w w) ∙ loss)
route t n d x w loss m′ d′ x′ ih diagonal mixed = chain ih
  (chain (mono (scale t diagonal) mixed)
    (chain (ref (sym (assoc _ _ loss))) (mono (ref (normalize t n d x w)) id≤)))

-- Apply a common bound to both routes. A least-upper-bound rule suffices,
-- so there is no need to decide which price is larger.
-- Index n denotes the positive power n+1.
module Split {a} (T : Set a) (m d x : T → Carrier)
  (A B : T → ℕ → T) (wire : T → ℕ → Carrier)
  (loss penalty : T → Carrier)
  (diag : ∀ v n → let h = (suc n × (d v ∙ d v)) ∙ wire v n in
    (d (A v n) ≤ h) ×ₚ (d (B v n) ≤ h))
  (mixed : ∀ v n → let h = ((suc n × (d v ∙ x v)) ∙ wire v n) ∙ loss v in
    (x (A v n) ≤ h) ×ₚ (x (B v n) ≤ h))
  (sum : ∀ v n t z → mix t (m (A v n)) (m (A v n)) ≤ z →
    mix t (m (B v n)) (m (B v n)) ≤ z →
    let u = (suc n × (m v ∙ m v)) ∙ wire v n in mix t u u ≤ (z ∙ mix t (penalty v) (penalty v))) where

  improve : Archimedean → ∀ i → (∀ v → U (suc i) (m v) (d v) (x v)) →
    ∀ v → U (next (suc i)) (m v) (d v) (x v)
  improve arch i ih v = arch left right (loss v ∙ err) step
    where
    t = suc i
    left = mix (next t) (m v) (m v)
    right = mix (next t) (d v) (x v)
    err = mix t (penalty v) (penalty v)

    step : ∀ n → (suc n × left) ≤ ((suc n × right) ∙ (loss v ∙ err))
    step n = cancel _ _ base
      (chain (ref (sym (normalize t (suc n) (m v) (m v) w)))
      (chain (sum v n t _ (bound (A v n) (proj₁ (diag v n)) (proj₁ (mixed v n)))
        (bound (B v n) (proj₂ (diag v n)) (proj₂ (mixed v n))))
      (chain (ref (assoc ((suc n × right) ∙ base) (loss v) err))
        (ref (xy∙z≈xz∙y (suc n × right) base (loss v ∙ err))))))
      where
      w = wire v n
      base = mix t w w
      bound : ∀ u → d u ≤ ((suc n × (d v ∙ d v)) ∙ w) →
        x u ≤ (((suc n × (d v ∙ x v)) ∙ w) ∙ loss v) →
        mix t (m u) (m u) ≤ (((suc n × right) ∙ base) ∙ loss v)
      bound u = route t (suc n) (d v) (x v) w (loss v) (m u) (d u) (x u) (ih u)

  midpoint : Archimedean → (∀ a b → (a ∙ a) ≤ (b ∙ b) → a ≤ b) →
    (∀ v → U 1 (m v) (d v) (x v)) → ∀ v → ε ≤ m v → m v ≤ d v
  midpoint arch halve base = Family.midpoint T m d x base (improve arch) halve arch

-- The raw sum rule implies the repeated one provided that repetition
-- preserves the binary join. This is automatic for a total order.
module Sum (join : Carrier → Carrier → Carrier)
  (lub : ∀ a b z → a ≤ z → b ≤ z → join a b ≤ z) where

  amplify :
    (repeated : ∀ t a b → mix t (join a b) (join a b) ≤
      join (mix t a a) (mix t b b)) →
    ∀ u a b k → u ≤ (join a b ∙ k) → ∀ t z →
    mix t a a ≤ z → mix t b b ≤ z → mix t u u ≤ (z ∙ mix t k k)
  amplify repeated u a b k h t z left right =
    chain (mono (scale t h) h)
      (chain (ref (∙-cong (×-distrib-+ (join a b) k t) refl))
      (chain (ref (medial (t × join a b) (t × k) (join a b) k))
        (mono (chain (repeated t a b) (lub _ _ z left right)) id≤)))

  -- One moving leg. Both split estimates have the same baseline
  -- w and a common upper bound on the error, independent of the power.
  single : Archimedean → ∀ m d loss penalty (w a b : ℕ → Carrier) →
    (∀ i → ((suc i × m) ∙ w i) ≤ (join (a i) (b i) ∙ penalty)) →
    (∀ i → a i ≤ (((suc i × d) ∙ w i) ∙ loss)) →
    (∀ i → b i ≤ (((suc i × d) ∙ w i) ∙ loss)) → m ≤ d
  single arch m d loss penalty w a b split left right =
    arch m d (loss ∙ penalty) λ i → cancel _ _ (w i)
      (chain (split i)
      (chain (mono (lub (a i) (b i) _ (left i) (right i)) id≤)
      (chain (ref (assoc ((suc i × d) ∙ w i) loss penalty))
        (ref (xy∙z≈xz∙y (suc i × d) (w i) (loss ∙ penalty))))))
