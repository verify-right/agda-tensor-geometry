{-# OPTIONS --safe --without-K #-}
-- Influence identity and degree bound on the Boolean cube over ℚ (WA-4).
--
-- With Δᵢ f (x) = f(x) − f(x ⊕ eᵢ) and the unnormalised transform W,
--   2ⁿ Σₓ Δᵢ f(x)² = 4 Σ_{S∋i} (W f S)²           (influence-identity)
-- and, if W f vanishes above degree d (Fourier degree),
--   Σᵢ Σₓ Δᵢ f(x)² ≤ 4 d Σₓ f(x)².                 (total-influence-bound)
-- Dividing by 2ⁿ gives Σᵢ Infᵢ ≤ 4 d E[f²] with Infᵢ = 2⁻ⁿ Σₓ Δᵢ f².
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), Prop. 2.37
-- and Thm 2.38 (influence conventions differ by a factor of four).
module Arithmetic.CubeInfluence where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; _≤_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.RationalOrder using (square-nonneg)
open import Arithmetic.CubeBasics using (Cube; flip; flip-flip)
open import Arithmetic.CubeSums
open import Arithmetic.CubeWalsh
open import Arithmetic.CubeMultilinear using (weight)
open import Arithmetic.QOrder using (pos-mul)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Unit.Base using (tt)

------------------------------------------------------------------------
-- Flipping a coordinate

ε : Bool → ℚ
ε true  = - 1ℚ
ε false = 1ℚ

sumV-flip : ∀ {n} (i : Fin n) (h : Cube n → ℚ) → sumV (λ x → h (flip i x)) ≡ sumV h
sumV-flip {suc n} zero    h = QP.+-comm (sumV (λ x → h (true ∷ x))) (sumV (λ x → h (false ∷ x)))
sumV-flip {suc n} (suc i) h = cong₂ _+_ (sumV-flip i (λ x → h (false ∷ x))) (sumV-flip i (λ x → h (true ∷ x)))

sgn-flip : ∀ s b → sgn s (not b) ≡ ε s * sgn s b
sgn-flip false b     = sym (QP.*-identityˡ _)
sgn-flip true  false = refl
sgn-flip true  true  = refl

-- χ_S(x ⊕ eᵢ) = (−1)^{Sᵢ} χ_S(x)
χ-flip : ∀ {n} (i : Fin n) (S x : Cube n) → χ S (flip i x) ≡ ε (lookup S i) * χ S x
χ-flip zero    (s ∷ S) (b ∷ X) = trans (cong (_* χ S X) (sgn-flip s b)) (QP.*-assoc (ε s) (sgn s b) (χ S X))
χ-flip (suc i) (s ∷ S) (b ∷ X) = trans (cong (sgn s b *_) (χ-flip i S X)) (swap (sgn s b) (ε (lookup S i)) (χ S X))
  where swap : ∀ a e c → a * (e * c) ≡ e * (a * c)
        swap = solve-∀

-- Shifting the argument multiplies the transform by (−1)^{Sᵢ}.
W-flip : ∀ {n} (i : Fin n) (f : Cube n → ℚ) (S : Cube n) →
  W (λ x → f (flip i x)) S ≡ ε (lookup S i) * W f S
W-flip {n} i f S =
  trans (trans (sumV-cong {n} (λ x → sym (cong (λ u → χ S u * f (flip i x)) (flip-flip i x)))) (sumV-flip i h))
  (trans (sumV-cong {n} (λ y → trans (cong (_* f y) (χ-flip i S y)) (QP.*-assoc (ε (lookup S i)) (χ S y) (f y))))
         (sumV-scale n (ε (lookup S i)) (λ y → χ S y * f y)))
  where h : Cube n → ℚ
        h y = χ S (flip i y) * f y

------------------------------------------------------------------------
-- Influence identity

-- Discrete derivative in direction i.
Δ : ∀ {n} → Fin n → (Cube n → ℚ) → Cube n → ℚ
Δ i f x = f x - f (flip i x)

W-sub : ∀ {n} (f g : Cube n → ℚ) (S : Cube n) → W (λ x → f x - g x) S ≡ W f S - W g S
W-sub {n} f g S =
  trans (sumV-cong {n} (λ x → ring (χ S x) (f x) (g x)))
  (trans (sumV-add n (λ x → χ S x * f x) (λ x → (- 1ℚ) * (χ S x * g x)))
  (trans (cong (W f S +_) (sumV-scale n (- 1ℚ) (λ x → χ S x * g x)))
         (ring′ (W f S) (W g S))))
  where ring : ∀ c a b → c * (a - b) ≡ c * a + (- 1ℚ) * (c * b)
        ring = solve-∀
        ring′ : ∀ a b → a + (- 1ℚ) * b ≡ a - b
        ring′ = solve-∀

W-Δ : ∀ {n} (i : Fin n) (f : Cube n → ℚ) (S : Cube n) →
  W (Δ i f) S ≡ (1ℚ - ε (lookup S i)) * W f S
W-Δ i f S = trans (W-sub f (λ x → f (flip i x)) S) (trans (cong (λ u → W f S - u) (W-flip i f S)) (ring (W f S) (ε (lookup S i))))
  where ring : ∀ a e → a - e * a ≡ (1ℚ - e) * a
        ring = solve-∀

-- 1 if i ∈ S, else 0.
incl : ∀ {n} → Fin n → Cube n → ℚ
incl i S = if lookup S i then 1ℚ else 0ℚ

four : ℚ
four = (1ℚ + 1ℚ) * (1ℚ + 1ℚ)

private
  sq-case : ∀ b w → ((1ℚ - ε b) * w) * ((1ℚ - ε b) * w) ≡ four * ((if b then 1ℚ else 0ℚ) * (w * w))
  sq-case false w = ring w
    where ring : ∀ w → ((1ℚ - 1ℚ) * w) * ((1ℚ - 1ℚ) * w) ≡ four * (0ℚ * (w * w))
          ring = solve-∀
  sq-case true w = ring w
    where ring : ∀ w → ((1ℚ - (- 1ℚ)) * w) * ((1ℚ - (- 1ℚ)) * w) ≡ four * (1ℚ * (w * w))
          ring = solve-∀

-- 2ⁿ Σₓ (f(x) − f(x⊕eᵢ))² = 4 Σ_{S∋i} (Wf S)²
influence-identity : ∀ {n} (i : Fin n) (f : Cube n → ℚ) →
  pow2 n * sumV (λ x → Δ i f x * Δ i f x) ≡ four * sumV (λ S → incl i S * (W f S * W f S))
influence-identity {n} i f =
  trans (sym (parseval (Δ i f) (Δ i f)))
  (trans (sumV-cong {n} (λ S → trans (cong₂ _*_ (W-Δ i f S) (W-Δ i f S)) (sq-case (lookup S i) (W f S))))
         (sumV-scale n four (λ S → incl i S * (W f S * W f S))))

------------------------------------------------------------------------
-- Total influence and degree

sumFin : ∀ {n} → (Fin n → ℚ) → ℚ
sumFin {zero}  g = 0ℚ
sumFin {suc n} g = g zero + sumFin (λ i → g (suc i))

natQ : ℕ → ℚ
natQ zero    = 0ℚ
natQ (suc k) = 1ℚ + natQ k

sumFin-cong : ∀ {n} {g h : Fin n → ℚ} → (∀ i → g i ≡ h i) → sumFin g ≡ sumFin h
sumFin-cong {zero}  e = refl
sumFin-cong {suc n} e = cong₂ _+_ (e zero) (sumFin-cong (λ i → e (suc i)))

sumFin-scale : ∀ {n} (k : ℚ) (g : Fin n → ℚ) → sumFin (λ i → k * g i) ≡ k * sumFin g
sumFin-scale {zero}  k g = sym (QP.*-zeroʳ k)
sumFin-scale {suc n} k g = trans (cong (k * g zero +_) (sumFin-scale k (λ i → g (suc i)))) (sym (QP.*-distribˡ-+ k (g zero) _))

sumFin-scaleʳ : ∀ {n} (k : ℚ) (g : Fin n → ℚ) → sumFin (λ i → g i * k) ≡ sumFin g * k
sumFin-scaleʳ k g = trans (sumFin-cong (λ i → QP.*-comm (g i) k)) (trans (sumFin-scale k g) (QP.*-comm k _))

-- Σᵢ Σₓ = Σₓ Σᵢ
sumFin-sumV : ∀ {n m} (h : Fin n → Cube m → ℚ) →
  sumFin (λ i → sumV (h i)) ≡ sumV (λ x → sumFin (λ i → h i x))
sumFin-sumV {zero}  {m} h = sym (sumV-0 {m})
sumFin-sumV {suc n} {m} h =
  trans (cong (sumV (h zero) +_) (sumFin-sumV (λ i → h (suc i))))
        (sym (sumV-add m (h zero) (λ x → sumFin (λ i → h (suc i) x))))

-- Σᵢ [i ∈ S] = |S|
sumFin-incl : ∀ {n} (S : Cube n) → sumFin (λ i → incl i S) ≡ natQ (weight S)
sumFin-incl []           = refl
sumFin-incl (false ∷ S) = trans (QP.+-identityˡ _) (sumFin-incl S)
sumFin-incl (true ∷ S)  = cong (1ℚ +_) (sumFin-incl S)

-- Total influence in terms of the Fourier weight |S|·(Wf S)².
total-influence : ∀ {n} (f : Cube n → ℚ) →
  pow2 n * sumFin (λ i → sumV (λ x → Δ i f x * Δ i f x))
  ≡ four * sumV (λ S → natQ (weight S) * (W f S * W f S))
total-influence {n} f =
  trans (sym (sumFin-scale (pow2 n) (λ i → sumV (λ x → Δ i f x * Δ i f x))))
  (trans (sumFin-cong {n} (λ i → influence-identity i f))
  (trans (sumFin-scale four (λ i → sumV (λ S → incl i S * (W f S * W f S))))
         (cong (four *_) swap)))
  where
  w2 : Cube n → ℚ
  w2 S = W f S * W f S
  swap : sumFin (λ i → sumV (λ S → incl i S * w2 S)) ≡ sumV (λ S → natQ (weight S) * w2 S)
  swap = trans (sumFin-sumV {n} {n} (λ i S → incl i S * w2 S))
               (sumV-cong {n} (λ S → trans (sumFin-scaleʳ (w2 S) (λ i → incl i S))
                                           (cong (_* w2 S) (sumFin-incl S))))

-- The Fourier degree is at most k.
Fdeg≤ : ∀ {n} → ℕ → (Cube n → ℚ) → Set
Fdeg≤ k f = ∀ S → k ℕ.< weight S → W f S ≡ 0ℚ

private
  0≤natQ : ∀ k → 0ℚ ≤ natQ k
  0≤natQ zero    = QP.≤-refl
  0≤natQ (suc k) = QP.+-mono-≤ (toWitness {a? = 0ℚ QP.≤? 1ℚ} tt) (0≤natQ k) 

  natQ-mono : ∀ {m k} → m ℕ.≤ k → natQ m ≤ natQ k
  natQ-mono {k = k} ℕ.z≤n = 0≤natQ k
  natQ-mono (ℕ.s≤s m≤k) = QP.+-mono-≤ (QP.≤-refl {1ℚ}) (natQ-mono m≤k)

  pow2-pos : ∀ n → 0ℚ Q.< pow2 n
  pow2-pos zero    = toWitness {a? = 0ℚ QP.<? 1ℚ} tt
  pow2-pos (suc n) = pos-mul (toWitness {a? = 0ℚ QP.<? (1ℚ + 1ℚ)} tt) (pow2-pos n)

  termwise : ∀ {n} k (f : Cube n → ℚ) → Fdeg≤ k f → ∀ S →
    natQ (weight S) * (W f S * W f S) ≤ natQ k * (W f S * W f S)
  termwise k f deg S with ℕP.≤-<-connex (weight S) k
  ... | inj₁ w≤k = QP.*-monoʳ-≤-nonNeg (W f S * W f S) {{nonNegative (square-nonneg (W f S))}} (natQ-mono w≤k)
  ... | inj₂ k<w = QP.≤-reflexive (trans (cong (λ u → natQ (weight S) * (u * u)) z) (trans (ring (natQ (weight S))) (sym (trans (cong (λ u → natQ k * (u * u)) z) (ring (natQ k))))))
    where z = deg S k<w
          ring : ∀ a → a * (0ℚ * 0ℚ) ≡ 0ℚ
          ring = solve-∀

-- Σᵢ Σₓ (f(x) − f(x⊕eᵢ))² ≤ 4k Σₓ f(x)² when the Fourier degree is ≤ k.
total-influence-bound : ∀ {n} k (f : Cube n → ℚ) → Fdeg≤ k f →
  sumFin (λ i → sumV (λ x → Δ i f x * Δ i f x)) ≤ (four * natQ k) * sumV (λ x → f x * f x)
total-influence-bound {n} k f deg =
  QP.*-cancelˡ-≤-pos (pow2 n) {{positive (pow2-pos n)}}
    (QP.≤-trans (QP.≤-reflexive (total-influence f)) (QP.≤-trans step2 (QP.≤-reflexive step3)))
  where
  E = sumV (λ x → f x * f x)
  step1 : sumV (λ S → natQ (weight S) * (W f S * W f S)) ≤ natQ k * sumV (λ S → W f S * W f S)
  step1 = QP.≤-trans (sumV-mono n (termwise k f deg)) (QP.≤-reflexive ((sumV-scale n (natQ k) (λ S → W f S * W f S))))
  step2 : four * sumV (λ S → natQ (weight S) * (W f S * W f S)) ≤ four * (natQ k * sumV (λ S → W f S * W f S))
  step2 = QP.*-monoˡ-≤-nonNeg four {{nonNegative (toWitness {a? = 0ℚ QP.≤? four} tt)}} step1
  step3 : four * (natQ k * sumV (λ S → W f S * W f S)) ≡ pow2 n * ((four * natQ k) * E)
  step3 = trans (cong (λ u → four * (natQ k * u)) (parseval f f)) (ring four (natQ k) (pow2 n) E)
    where ring : ∀ a b c e → a * (b * (c * e)) ≡ c * ((a * b) * e)
          ring = solve-∀
