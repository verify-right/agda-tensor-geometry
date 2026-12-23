{-# OPTIONS --safe --without-K #-}
-- Spheres in ℕⁿ contain no nontrivial three-term arithmetic progression.
--
-- If x, y, z ∈ ℕⁿ satisfy x + z = 2y and ‖x‖² = ‖y‖² = ‖z‖², then x = y = z (`sphere-ap-free`).
-- Proof: coordinatewise, x + z = 2y gives x² + z² = 2y² + 2d² for d = |x − y| (`sq-split`); summing,
-- the common norm cancels and Σ d² = 0, so every d vanishes. This is the convexity of the Euclidean
-- ball (a midpoint of two distinct points on a sphere is strictly inside) in elementary form.
-- Source: the standard construction of large progression-free sets from spheres, Behrend, "On sets of
-- integers which contain no three terms in arithmetic progression", PNAS 32 (1946), doi:10.1073/pnas.32.12.331.
module Combinatorics.SphereAPFree where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- Sum over the coordinates.
sumF : ∀ n → (Fin n → ℕ) → ℕ
sumF zero    f = 0
sumF (suc n) f = f zero + sumF n (λ i → f (suc i))

sumF-cong : ∀ n {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sumF n f ≡ sumF n g
sumF-cong zero    e = refl
sumF-cong (suc n) e = cong₂ _+_ (e zero) (sumF-cong n (λ i → e (suc i)))

private
  swap₄ : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
  swap₄ = solve-∀

sumF-+ : ∀ n (f g : Fin n → ℕ) → sumF n (λ i → f i + g i) ≡ sumF n f + sumF n g
sumF-+ zero    f g = refl
sumF-+ (suc n) f g = trans (cong (f zero + g zero +_) (sumF-+ n _ _)) (swap₄ (f zero) (g zero) _ _)

sumF-scale : ∀ n k (f : Fin n → ℕ) → sumF n (λ i → k * f i) ≡ k * sumF n f
sumF-scale zero    k f = sym (*-zeroʳ k)
sumF-scale (suc n) k f = trans (cong (k * f zero +_) (sumF-scale n k _)) (sym (*-distribˡ-+ k (f zero) _))

-- A sum of naturals is zero only if every term is.
sumF-zero : ∀ n (f : Fin n → ℕ) → sumF n f ≡ 0 → ∀ i → f i ≡ 0
sumF-zero (suc n) f e zero    = m+n≡0⇒m≡0 (f zero) e
sumF-zero (suc n) f e (suc i) = sumF-zero n (λ j → f (suc j)) (m+n≡0⇒n≡0 (f zero) e) i

-- Squared norm.
norm² : ∀ n → (Fin n → ℕ) → ℕ
norm² n x = sumF n (λ i → x i * x i)

private
  cancel+ : ∀ a b → a ≡ a + b → b ≡ 0
  cancel+ a b e = +-cancelˡ-≡ a b 0 (trans (sym e) (sym (+-identityʳ a)))

-- Coordinate identity: x + z = 2y gives x² + z² = 2y² + 2d², and d = 0 forces x = y = z.
Split : ℕ → ℕ → ℕ → Set
Split x y z = Σ ℕ λ d → (x * x + z * z ≡ 2 * (y * y) + 2 * (d * d)) × (d ≡ 0 → x ≡ y × z ≡ y)

private
  core : ∀ x y z → x ≤ y → x + z ≡ 2 * y → Split x y z
  core x y z x≤y e with m≤n⇒∃[o]m+o≡n x≤y
  ... | d , refl = d , ident , λ { refl → sym (+-identityʳ x) , trans zeq (cong (x +_) refl) }
    where
    eq₀ : ∀ x d → 2 * (x + d) ≡ x + (x + 2 * d)
    eq₀ = solve-∀
    eq₁ : ∀ x d → x * x + (x + 2 * d) * (x + 2 * d) ≡ 2 * ((x + d) * (x + d)) + 2 * (d * d)
    eq₁ = solve-∀
    zeq : z ≡ x + 2 * d
    zeq = +-cancelˡ-≡ x z (x + 2 * d) (trans e (eq₀ x d))
    ident : x * x + z * z ≡ 2 * ((x + d) * (x + d)) + 2 * (d * d)
    ident = trans (cong (λ w → x * x + w * w) zeq) (eq₁ x d)

sq-split : ∀ x y z → x + z ≡ 2 * y → Split x y z
sq-split x y z e with ≤-total x y
... | inj₁ x≤y = core x y z x≤y e
... | inj₂ y≤x with core z y x (+-cancelˡ-≤ y z y (subst (y + z ≤_) (trans e (sym (2y y))) (+-monoˡ-≤ z y≤x))) (trans (+-comm z x) e)
  where 2y : ∀ y → y + y ≡ 2 * y
        2y = solve-∀
... | d , ident , zero-d = d , trans (+-comm (x * x) (z * z)) ident , λ h → proj₂ (zero-d h) , proj₁ (zero-d h)

-- No nontrivial progression on a sphere.
sphere-ap-free : ∀ n (x y z : Fin n → ℕ) → (∀ i → x i + z i ≡ 2 * y i) →
  norm² n x ≡ norm² n y → norm² n z ≡ norm² n y → (∀ i → x i ≡ y i) × (∀ i → z i ≡ y i)
sphere-ap-free n x y z ap nx nz = (λ i → proj₁ (zeroD i)) , (λ i → proj₂ (zeroD i))
  where
  split : ∀ i → Split (x i) (y i) (z i)
  split i = sq-split (x i) (y i) (z i) (ap i)
  d : Fin n → ℕ
  d i = proj₁ (split i)
  S D : ℕ
  S = norm² n y
  D = sumF n (λ i → d i * d i)
  both : S + S ≡ 2 * S + 2 * D
  both = trans (sym (trans (sumF-+ n (λ i → x i * x i) (λ i → z i * z i)) (cong₂ _+_ nx nz)))
         (trans (sumF-cong n (λ i → proj₁ (proj₂ (split i))))
           (trans (sumF-+ n (λ i → 2 * (y i * y i)) (λ i → 2 * (d i * d i)))
             (cong₂ _+_ (sumF-scale n 2 (λ i → y i * y i)) (sumF-scale n 2 (λ i → d i * d i)))))
  sumD : D ≡ 0
  sumD = m+n≡0⇒m≡0 D (cancel+ (2 * S) (2 * D) (trans (sym (twice S)) both))
    where twice : ∀ s → s + s ≡ 2 * s
          twice = solve-∀
  dd : ∀ i → d i ≡ 0
  dd i = [ (λ h → h) , (λ h → h) ]′ (m*n≡0⇒m≡0∨n≡0 (d i) (sumF-zero n (λ j → d j * d j) sumD i))
  zeroD : ∀ i → x i ≡ y i × z i ≡ y i
  zeroD i = proj₂ (proj₂ (split i)) (dd i)
