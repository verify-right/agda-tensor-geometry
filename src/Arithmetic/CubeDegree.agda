{-# OPTIONS --safe --without-K #-}
-- Multilinear degree bounds the Fourier degree on the Boolean cube, and
-- the parity sign-representation bound (WA-4 for multilinear P; PAR-1).
--
-- Each monomial x^T = Π_{i∈T} xᵢ equals Π_{i∈T} (1 − χ_i(x))/2, so
-- x^T = Σ_{S⊆T} 2^{−|T|}(−1)^{|S|} χ_S(x).  Hence the Walsh transform of
-- a polynomial of degree ≤ k vanishes on sets of weight > k.  A polynomial
-- of degree < n whose sign equals the parity χ_{[n]} on the whole cube
-- would have Σₓ χ_{[n]}(x)P(x) > 0 although this sum is W P([n]) = 0.
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §1.4, §3.
module Arithmetic.CubeDegree where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; ½; _+_; _*_; -_; _<_; _≤_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeSums
open import Arithmetic.CubeWalsh
open import Arithmetic.CubeMultilinear
open import Arithmetic.CubeInfluence using (Fdeg≤; sumFin; natQ; Δ; total-influence-bound; four)

-- Walsh coefficients of the monomial x^T: ρ(T,S) = [S ⊆ T]·2^{−|T|}(−1)^{|S|}.
ρk : Bool → Bool → ℚ
ρk false false = 1ℚ
ρk false true  = 0ℚ
ρk true  false = ½
ρk true  true  = - ½

χ-Kron : ∀ {n} (S x : Cube n) → χ S x ≡ Kron sgn S x
χ-Kron []       []       = refl
χ-Kron (s ∷ S) (x ∷ X) = cong (sgn s x *_) (χ-Kron S X)

ρσ : ∀ t x → ρk t false * sgn false x + ρk t true * sgn true x ≡ ζk t x
ρσ false false = refl
ρσ false true  = refl
ρσ true  false = refl
ρσ true  true  = refl

-- x^T = Σ_S ρ(T,S) χ_S(x)
mono-walsh : ∀ {n} (T x : Cube n) → sumV (λ S → Kron ρk T S * χ S x) ≡ mono T x
mono-walsh {n} T x =
  trans (sumV-cong {n} (λ S → cong₂ _*_ (sym (Kron-T ρk S T)) (χ-Kron S x)))
        (kron-contract (flipK ρk) sgn ζk ρσ T x)

-- Fourier expansion determines the transform: f = Σ a(S)χ_S ⇒ W f = 2ⁿ a.
W-expansion : ∀ {n} (f : Cube n → ℚ) (a : Cube n → ℚ) → (∀ x → f x ≡ sumV (λ S → a S * χ S x)) →
  ∀ S′ → W f S′ ≡ pow2 n * a S′
W-expansion {n} f a h S′ =
  trans (sumV-cong {n} (λ x → cong (χ S′ x *_) (h x)))
  (trans (sumV-cong {n} (λ x → sym (sumV-scale n (χ S′ x) (λ S → a S * χ S x))))
  (trans (sumV-swap n n (λ x S → χ S′ x * (a S * χ S x)))
  (trans (sumV-cong {n} (λ S → trans (sumV-cong {n} (λ x → ring (χ S′ x) (a S) (χ S x)))
                                      (trans (sumV-scale n (a S) (λ x → χ S x * χ S′ x))
                                             (cong (a S *_) (orthogonality S S′)))))
  (trans (sumV-cong {n} (λ S → shift (a S) (pow2 n) (δ S S′)))
  (trans (sumV-scale n (pow2 n) (λ S → a S * δ S S′)) (cong (pow2 n *_) (δ-applyʳ a S′)))))))
  where
  ring : ∀ p q r → p * (q * r) ≡ q * (r * p)
  ring = solve-∀
  shift : ∀ a P d → a * (P * d) ≡ P * (a * d)
  shift = solve-∀

-- Walsh coefficients of a multilinear polynomial.
W-eval : ∀ {n} (c : Cube n → ℚ) (S : Cube n) →
  W (eval c) S ≡ pow2 n * sumV (λ T → Kron ρk T S * c T)
W-eval {n} c = W-expansion (eval c) (λ S′ → sumV (λ T → Kron ρk T S′ * c T)) expand
  where
  expand : ∀ x → eval c x ≡ sumV (λ S′ → sumV (λ T → Kron ρk T S′ * c T) * χ S′ x)
  expand x =
    trans (sumV-cong {n} (λ T → cong (_* c T) (sym (mono-walsh T x))))
    (trans (sumV-cong {n} (λ T → trans (sym (sumV-scaleʳ n (c T) (λ S → Kron ρk T S * χ S x)))
                                       (sumV-cong {n} (λ S → ring (Kron ρk T S) (χ S x) (c T)))))
    (trans (sumV-swap n n (λ T S → (Kron ρk T S * c T) * χ S x))
           (sumV-cong {n} (λ S → sumV-scaleʳ n (χ S x) (λ T → Kron ρk T S * c T)))))
    where ring : ∀ p q r → (p * q) * r ≡ (p * r) * q
          ring = solve-∀

-- Monomials T have no Walsh mass above weight |T|.
ρ-zero : ∀ {n} (T S : Cube n) → weight T ℕ.< weight S → Kron ρk T S ≡ 0ℚ
ρ-zero (false ∷ T) (false ∷ S) lt = trans (cong (1ℚ *_) (ρ-zero T S lt)) (QP.*-zeroʳ 1ℚ)
ρ-zero (false ∷ T) (true ∷ S)  lt = QP.*-zeroˡ (Kron ρk T S)
ρ-zero (true ∷ T)  (false ∷ S) lt = trans (cong (½ *_) (ρ-zero T S (ℕP.<-trans (ℕP.n<1+n _) lt))) (QP.*-zeroʳ ½)
ρ-zero (true ∷ T)  (true ∷ S)  lt = trans (cong ((- ½) *_) (ρ-zero T S (ℕ.s<s⁻¹ lt))) (QP.*-zeroʳ (- ½))

-- Multilinear degree ≤ k implies Fourier degree ≤ k.
eval-Fdeg : ∀ {n} k (c : Cube n → ℚ) → Deg≤ k c → Fdeg≤ k (eval c)
eval-Fdeg {n} k c deg S k<S =
  trans (W-eval c S)
        (trans (cong (pow2 n *_) (trans (sumV-cong {n} term) (sumV-0 {n}))) (QP.*-zeroʳ (pow2 n)))
  where
  term : ∀ T → Kron ρk T S * c T ≡ 0ℚ
  term T with ℕP.≤-<-connex (weight T) k
  ... | inj₁ T≤k = trans (cong (_* c T) (ρ-zero T S (ℕP.≤-<-trans T≤k k<S))) (QP.*-zeroˡ (c T))
  ... | inj₂ k<T = trans (cong (Kron ρk T S *_) (deg T k<T)) (QP.*-zeroʳ (Kron ρk T S))

-- WA-4 for a multilinear polynomial of degree ≤ k:
-- Σᵢ Σₓ (P(x)−P(x⊕eᵢ))² ≤ 4k Σₓ P(x)².
total-influence-degree : ∀ {n} k (c : Cube n → ℚ) → Deg≤ k c →
  sumFin (λ i → sumV (λ x → Δ i (eval c) x * Δ i (eval c) x))
  ≤ (four * natQ k) * sumV (λ x → eval c x * eval c x)
total-influence-degree k c deg = total-influence-bound k (eval c) (eval-Fdeg k c deg)

------------------------------------------------------------------------
-- PAR-1: parity needs full degree

allOnes : ∀ n → Cube n
allOnes n = replicate n true

weight-allOnes : ∀ n → weight (allOnes n) ≡ n
weight-allOnes zero    = refl
weight-allOnes (suc n) = cong suc (weight-allOnes n)

-- No multilinear polynomial of degree < n has the sign of the parity
-- χ_{[n]}(x) = (−1)^{|x|} at every point of {0,1}ⁿ.
parity-degree : ∀ {n k} (c : Cube n → ℚ) → Deg≤ k c → k ℕ.< n →
  (∀ x → 0ℚ < χ (allOnes n) x * eval c x) → ⊥
parity-degree {n} {k} c deg k<n pos =
  QP.<-irrefl (sym zero≡) (sumV-pos n pos)
  where
  zero≡ : sumV (λ x → χ (allOnes n) x * eval c x) ≡ 0ℚ
  zero≡ = eval-Fdeg k c deg (allOnes n) (subst (k ℕ.<_) (sym (weight-allOnes n)) k<n)
