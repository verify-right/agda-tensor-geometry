{-# OPTIONS --safe --without-K #-}
-- Euclidean geometry of filtrations on one apartment.
--
-- On a common apartment the filtrations are weight vectors f : atoms → ℤ (rational weights are
-- integers after a common denominator, as in `HN.StabilityFlags`); atom k < ℓ has multiplicity
-- μ k ∈ ℕ (a rank). The pairing and squared distance are
--     ⟨f,g⟩ = Σ μ_k f_k g_k,        d²(f,g) = Σ μ_k (f_k − g_k)².
-- Convolution of filtrations on an apartment is the pointwise sum (f ⊞ g)_k = f_k + g_k, and
-- positive scaling is pointwise. All laws are exact integer identities.
--   `polarization`   d² = ‖f‖² + ‖g‖² − 2⟨f,g⟩ ;   `d2-comm`; `d2-nonneg`; `d2-zero`: d² = 0 ⇒ f_k = g_k for μ_k > 0
--   `ip-add`         ⟨f, g ⊞ h⟩ = ⟨f,g⟩ + ⟨f,h⟩ : pairing concavity holds with equality here
--   `d2-scale`       d²(cf, cg) = c² d²(f,g);   `d2-shift`: d²(f ⊞ h, g ⊞ h) = d²(f,g)
--   `stewart`        σ² d²(f, P) = σ(t d²(f,g) + s d²(f,h)) − s t d²(g,h),  P = (t g + s h)/σ,  σ = s + t
--                    (squared-distance geodesic identity; s = t = 1 is the CAT(0) midpoint inequality, with equality)
-- Concavity and the midpoint inequality for triples of filtrations without a common apartment are
-- not claimed: `⊞` is not defined there.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
module Filtration.Apartment (ℓ : ℕ) (μ : ℕ → ℕ) where

open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-zeroʳ)
open import Data.Integer.Tactic.RingSolver
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.PolarizationZero using (sumZ-nonneg; sumZ-zero; square-nonneg)

Vec : Set
Vec = ℕ → ℤ

_⊞_ : Vec → Vec → Vec
(f ⊞ g) k = f k + g k

scale : ℤ → Vec → Vec
scale c f k = c * f k

ip : Vec → Vec → ℤ
ip f g = sumZ ℓ (λ k → + μ k * (f k * g k))

d2 : Vec → Vec → ℤ
d2 f g = sumZ ℓ (λ k → + μ k * ((f k - g k) * (f k - g k)))

norm2 : Vec → ℤ
norm2 f = ip f f

polarization : ∀ f g → d2 f g ≡ norm2 f + norm2 g - (+ 2) * ip f g
polarization f g =
  PE.trans (sumZ-cong ℓ λ k _ → r (+ μ k) (f k) (g k))
    (PE.trans (sumZ-add ℓ (λ k → + μ k * (f k * f k)) (λ k → + μ k * (g k * g k) - (+ 2) * (+ μ k * (f k * g k))))
      (PE.trans (PE.cong (λ t → norm2 f + t) (PE.trans (sumZ-sub ℓ (λ k → + μ k * (g k * g k)) (λ k → (+ 2) * (+ μ k * (f k * g k))))
                                         (PE.cong (λ t → norm2 g - t) (sumZ-scale ℓ (+ 2) (λ k → + μ k * (f k * g k))))))
        (assoc (norm2 f) (norm2 g) ((+ 2) * ip f g))))
  where
  r : ∀ m x y → m * ((x - y) * (x - y)) ≡ m * (x * x) + (m * (y * y) - (+ 2) * (m * (x * y)))
  r = solve-∀
  assoc : ∀ a b c → a + (b - c) ≡ a + b - c
  assoc = solve-∀

d2-comm : ∀ f g → d2 f g ≡ d2 g f
d2-comm f g = sumZ-cong ℓ λ k _ → r (+ μ k) (f k) (g k)
  where r : ∀ m x y → m * ((x - y) * (x - y)) ≡ m * ((y - x) * (y - x))
        r = solve-∀

term-nonneg : ∀ (f g : Vec) (k : ℕ) → 0ℤ ≤ᶻ + μ k * ((f k - g k) * (f k - g k))
term-nonneg f g k = ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ μ k)))) (*-monoˡ-≤-nonNeg (+ μ k) (square-nonneg (f k - g k)))

d2-nonneg : ∀ f g → 0ℤ ≤ᶻ d2 f g
d2-nonneg f g = sumZ-nonneg ℓ _ λ k _ → term-nonneg f g k

-- separation: on atoms of positive multiplicity the weights agree
d2-zero : ∀ (f g : Vec) → d2 f g ≡ 0ℤ → ∀ k → k <ₙ ℓ → μ k ≡ 0 ⊎ f k ≡ g k
d2-zero f g e k lt = decide (sumZ-zero ℓ (λ k → + μ k * ((f k - g k) * (f k - g k))) (λ k _ → term-nonneg f g k) e k lt)
  where
  open import Data.Integer.Properties using (i*j≡0⇒i≡0∨j≡0; i-j≡0⇒i≡j; +-injective)
  decide : + μ k * ((f k - g k) * (f k - g k)) ≡ 0ℤ → μ k ≡ 0 ⊎ f k ≡ g k
  decide z with i*j≡0⇒i≡0∨j≡0 (+ μ k) z
  ... | inj₁ mz = inj₁ (+-injective mz)
  ... | inj₂ sz with i*j≡0⇒i≡0∨j≡0 (f k - g k) sz
  ...   | inj₁ d = inj₂ (i-j≡0⇒i≡j _ _ d)
  ...   | inj₂ d = inj₂ (i-j≡0⇒i≡j _ _ d)

ip-add : ∀ f g h → ip f (g ⊞ h) ≡ ip f g + ip f h
ip-add f g h = PE.trans (sumZ-cong ℓ λ k _ → r (+ μ k) (f k) (g k) (h k)) (sumZ-add ℓ (λ k → + μ k * (f k * g k)) (λ k → + μ k * (f k * h k)))
  where r : ∀ m x y z → m * (x * (y + z)) ≡ m * (x * y) + m * (x * z)
        r = solve-∀

d2-scale : ∀ c f g → d2 (scale c f) (scale c g) ≡ (c * c) * d2 f g
d2-scale c f g = PE.trans (sumZ-cong ℓ λ k _ → r c (+ μ k) (f k) (g k)) (sumZ-scale ℓ (c * c) (λ k → + μ k * ((f k - g k) * (f k - g k))))
  where r : ∀ c m x y → m * ((c * x - c * y) * (c * x - c * y)) ≡ (c * c) * (m * ((x - y) * (x - y)))
        r = solve-∀

d2-shift : ∀ f g h → d2 (f ⊞ h) (g ⊞ h) ≡ d2 f g
d2-shift f g h = sumZ-cong ℓ λ k _ → PE.cong (λ t → + μ k * (t * t)) (r (f k) (g k) (h k))
  where r : ∀ x y z → (x + z) - (y + z) ≡ x - y
        r = solve-∀

-- Stewart's theorem: P = (t g + s h)/σ, Q = Σ μ (σ f − t g − s h)² = σ² d²(f,P).
Q : ℤ → ℤ → Vec → Vec → Vec → ℤ
Q s t f g h = sumZ ℓ (λ k → + μ k * (((s + t) * f k - t * g k - s * h k) * ((s + t) * f k - t * g k - s * h k)))

stewart : ∀ s t f g h → Q s t f g h ≡ (s + t) * (t * d2 f g + s * d2 f h) - (s * t) * d2 g h
stewart s t f g h =
  PE.trans (sumZ-cong ℓ λ k _ → r s t (+ μ k) (f k) (g k) (h k))
    (PE.trans (sumZ-sub ℓ (λ k → (s + t) * (t * (+ μ k * ((f k - g k) * (f k - g k))) + s * (+ μ k * ((f k - h k) * (f k - h k)))))
                           (λ k → (s * t) * (+ μ k * ((g k - h k) * (g k - h k)))))
      (PE.cong₂ _-_ (PE.trans (sumZ-scale ℓ (s + t) _)
                       (PE.cong ((s + t) *_) (PE.trans (sumZ-add ℓ (λ k → t * (+ μ k * ((f k - g k) * (f k - g k)))) (λ k → s * (+ μ k * ((f k - h k) * (f k - h k)))))
                         (PE.cong₂ _+_ (sumZ-scale ℓ t _) (sumZ-scale ℓ s _)))))
                    (sumZ-scale ℓ (s * t) _)))
  where
  r : ∀ s t m x y z → m * (((s + t) * x - t * y - s * z) * ((s + t) * x - t * y - s * z))
        ≡ (s + t) * (t * (m * ((x - y) * (x - y))) + s * (m * ((x - z) * (x - z)))) - (s * t) * (m * ((y - z) * (y - z)))
  r = solve-∀
