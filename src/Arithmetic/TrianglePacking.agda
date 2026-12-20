{-# OPTIONS --safe --without-K #-}
-- A constructive family for Eto A.5, with q^k starts and q^k steps.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _<_; _≤_)
module Arithmetic.TrianglePacking (n k : ℕ) where

open import Arithmetic.Paraboloid n
open import Arithmetic.TriangleSupport using (step-sum; double)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; combine; remQuot; fromℕ<; toℕ)
import Data.Fin.Properties as F
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Bundles using (CommutativeSemiring)

count = q ^ k * q ^ k
width = capacity k + capacity k + capacity k

private
  Label = Fin count
  start slope : Label → ℕ
  start x = toℕ (proj₁ (remQuot {q ^ k} (q ^ k) x))
  slope x = code k (proj₂ (remQuot {q ^ k} (q ^ k) x))

  same : ∀ x y → start x ≡ start y → slope x ≡ slope y → x ≡ y
  same x y p r = trans (sym (F.combine-remQuot {q ^ k} (q ^ k) x))
    (trans (cong₂ combine (F.toℕ-injective p)
      (injective k (proj₂ (remQuot {q ^ k} (q ^ k) x)) (proj₂ (remQuot {q ^ k} (q ^ k) y)) r))
      (F.combine-remQuot {q ^ k} (q ^ k) y))

  lo : ∀ x → start x < capacity k
  lo x = N.<-≤-trans (F.toℕ<n (proj₁ (remQuot {q ^ k} (q ^ k) x))) (fits k)
  step : ∀ x → slope x < capacity k
  step x = bounded k (proj₂ (remQuot {q ^ k} (q ^ k) x))

  I : ∀ x → start x < width
  I x = N.<-≤-trans (lo x) (N.≤-trans (N.m≤m+n (capacity k) (capacity k))
    (N.m≤m+n (capacity k + capacity k) (capacity k)))
  J : ∀ x → start x + slope x < width
  J x = N.<-≤-trans (N.+-mono-< (lo x) (step x)) (N.m≤m+n (capacity k + capacity k) (capacity k))
  K : ∀ x → start x + slope x + slope x < width
  K x = N.+-mono-< (N.+-mono-< (lo x) (step x)) (step x)

  decode : ∀ {a b} (p : a < width) (r : b < width) → fromℕ< p ≡ fromℕ< r → a ≡ b
  decode p r eq = trans (sym (F.toℕ-fromℕ< p)) (trans (cong toℕ eq) (F.toℕ-fromℕ< r))

first middle last : Label → Fin width
first x = fromℕ< (I x)
middle x = fromℕ< (J x)
last x = fromℕ< (K x)

unique : ∀ a b c → first a ≡ first c → middle a ≡ middle b → last b ≡ last c →
  (a ≡ b) × (a ≡ c)
unique a b c fi mj lk = same a b ab uv , same a c ac uw
  where
  ac = decode (I a) (I c) fi
  mid = decode (J a) (J b) mj
  end = decode (K b) (K c) lk
  outer : start b + slope b + slope b ≡ start a + 2 * slope c
  outer = trans end (trans (N.+-assoc (start c) (slope c) (slope c))
    (cong₂ _+_ (sym ac) (sym (double (slope c)))))
  sum-eq : slope a + slope b ≡ 2 * slope c
  sum-eq = step-sum {i = start a} {j = start b + slope b} {a = slope a}
    {b = slope b} {c = slope c} (sym mid) refl outer
  slopes = free k (proj₂ (remQuot {q ^ k} (q ^ k) a) , refl)
    (proj₂ (remQuot {q ^ k} (q ^ k) b) , refl)
    (proj₂ (remQuot {q ^ k} (q ^ k) c) , refl) sum-eq
  uw = proj₁ slopes
  uv = trans uw (sym (proj₂ slopes))
  ab = N.+-cancelʳ-≡ (slope b) (start a) (start b) (trans (cong (start a +_) (sym uv)) mid)

module Witness {c ℓ} (R : CommutativeSemiring c ℓ) where
  open import Arithmetic.TriangleSelection R using (triangle; label; module Select)
  open import Tensor.Restriction R using (Restricts)

  packing : Restricts (triangle width) (label count)
  packing = Select.extract first middle last unique
