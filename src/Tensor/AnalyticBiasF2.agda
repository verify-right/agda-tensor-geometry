{-# OPTIONS --safe --without-K #-}
-- Additive character and signed bias over 𝔽₂; the bias of a direct sum is the product of the biases.
--
-- ψ : 𝔽₂ → ℤ, ψ(0) = 1, ψ(1) = −1, is the nontrivial additive character:
--   ψ(a + b) = ψ(a)·ψ(b)                    (`ψ-hom`)
--   Σ_{x ∈ 𝔽₂} ψ(a·x) = 2·[a = 0]          (`char-orthogonality`, cleared form of orthogonality over ℤ).
-- For a form F on N points let Z₀, Z₁ be the numbers of points with F = 0, F = 1. The signed count
--   sbias F = Z₀ − Z₁ = Σ_x ψ(F x) = 2·Z₀ − N                  (`sbias-total`; N·bias F with bias = E ψ(F))
-- is an integer, so no division or complex numbers are needed.
-- Theorem `bias-⊞`: for F on x and G on independent y, the form F x + G y has
--   sbias (F ⊞ G) = sbias F · sbias G,
-- and `bias-⊞-cleared` states it with zero counts: 2·Zero(F ⊞ G) − N₁N₂ = (2·Zero F − N₁)(2·Zero G − N₂).
-- The proof is the convolution identity of `Tensor.AnalyticBiasSum`, with no character sum over the points.
-- Reference: Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2
-- (multiplicativity of the bias under direct sum).
module Tensor.AnalyticBiasF2 where

open import Data.Nat.Base as ℕ using (ℕ; _*_; _+_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; -_; _-_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Tactic.RingSolver as NS
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_; isField)
open import Counting.Finite using (count; size; to; indicator)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid as NS′
import Algebra.Properties.CommutativeMonoid.Sum ZP.+-0-commutativeMonoid as ZS
open import Counting.CountProduct using (finite-×)
open import Tensor.Index using (Index)
open import Tensor.AnalyticBias isField using (evalT; points; N)
open import Tensor.AnalyticBiasSum isField

------------------------------------------------------------------------
-- The character

ψ : F → ℤ
ψ o = + 1
ψ i = - (+ 1)

ψ-hom : ∀ a b → ψ (a ⊕ b) ≡ ψ a *ᶻ ψ b
ψ-hom o o = refl
ψ-hom o i = refl
ψ-hom i o = refl
ψ-hom i i = refl

δ : F → ℕ
δ o = 1
δ i = 0

-- Σ_{x ∈ 𝔽₂} ψ(a·x) = 2·[a = 0].
char-orthogonality : ∀ a → ψ (a ⊗ o) +ᶻ ψ (a ⊗ i) ≡ (+ 2) *ᶻ (+ δ a)
char-orthogonality o = refl
char-orthogonality i = refl

------------------------------------------------------------------------
-- Signed counts

sbias : ∀ {ds} → (Index ds → F) → ℤ
sbias T = (+ Dist T o) - (+ Dist T i)

-- Σ_{x} ψ(T x) = Dist o − Dist i: each point contributes ψ of its value.
-- Z₀ + Z₁ = N.
dist-total₂ : ∀ {ds} (T : Index ds → F) → Dist T o + Dist T i ≡ N ds
dist-total₂ T = trans (cong (λ n → Dist T o + n) (sym (NP.+-identityʳ (Dist T i)))) (dist-total T)

-- sbias = 2·Z₀ − N.
sbias-total : ∀ {ds} (T : Index ds → F) → sbias T ≡ (+ (2 * Dist T o)) - (+ N ds)
sbias-total {ds} T = trans (sym (lemma (Dist T o) (Dist T i))) (cong (λ n → (+ (2 * Dist T o)) - (+ n)) (dist-total₂ T))
  where
  lemma : ∀ a b → (+ (2 * a)) - (+ (a + b)) ≡ (+ a) - (+ b)
  lemma a b = trans (cong₂ _-_ (cast-2 a) (ZP.pos-+ a b)) (solve-ℤ (+ a) (+ b))
    where
    solve-ℤ : ∀ x y → ((+ 2) *ᶻ x) - (x +ᶻ y) ≡ x - y
    solve-ℤ = solve-∀
    cast-2 : ∀ n → + (2 * n) ≡ (+ 2) *ᶻ (+ n)
    cast-2 n = ZP.pos-* 2 n

------------------------------------------------------------------------
-- Direct sum

-- Number of pairs (x, y) with F x + G y = 1.
OneSum : ∀ {ds₁ ds₂} → (Index ds₁ → F) → (Index ds₂ → F) → ℕ
OneSum {ds₁} {ds₂} P Q = count (finite-× (points ds₁) (points ds₂)) (λ { (x , y) → (evalT P x ⊕ evalT Q y) ≟ i })

one-sum : ∀ {ds₁ ds₂} (P : Index ds₁ → F) (Q : Index ds₂ → F) →
  OneSum P Q ≡ Dist P o * Dist Q i + (Dist P i * Dist Q o + 0)
one-sum {ds₁} {ds₂} P Q = count-convolution (points ds₁) (points ds₂) (evalT P) (evalT Q) i

zero-sum₂ : ∀ {ds₁ ds₂} (P : Index ds₁ → F) (Q : Index ds₂ → F) →
  ZeroSum P Q ≡ Dist P o * Dist Q o + (Dist P i * Dist Q i + 0)
zero-sum₂ = zero-sum

-- bias-⊞.
bias-⊞ : ∀ {ds₁ ds₂} (P : Index ds₁ → F) (Q : Index ds₂ → F) →
  (+ ZeroSum P Q) - (+ OneSum P Q) ≡ sbias P *ᶻ sbias Q
bias-⊞ P Q = trans (cong₂ (λ u v → (+ u) - (+ v)) (zero-sum₂ P Q) (one-sum P Q)) (lemma (Dist P o) (Dist P i) (Dist Q o) (Dist Q i))
  where
  lemma : ∀ a₀ a₁ b₀ b₁ →
    (+ (a₀ * b₀ + (a₁ * b₁ + 0))) - (+ (a₀ * b₁ + (a₁ * b₀ + 0))) ≡ ((+ a₀) - (+ a₁)) *ᶻ ((+ b₀) - (+ b₁))
  lemma a₀ a₁ b₀ b₁ = trans (cong₂ _-_ (cast a₀ a₁ b₀ b₁) (cast′ a₀ a₁ b₀ b₁)) (alg (+ a₀) (+ a₁) (+ b₀) (+ b₁))
    where
    cast : ∀ a₀ a₁ b₀ b₁ → + (a₀ * b₀ + (a₁ * b₁ + 0)) ≡ ((+ a₀) *ᶻ (+ b₀)) +ᶻ (((+ a₁) *ᶻ (+ b₁)) +ᶻ (+ 0))
    cast a₀ a₁ b₀ b₁ = trans (ZP.pos-+ (a₀ * b₀) _) (cong₂ _+ᶻ_ (ZP.pos-* a₀ b₀) (trans (ZP.pos-+ (a₁ * b₁) 0) (cong (_+ᶻ + 0) (ZP.pos-* a₁ b₁))))
    cast′ : ∀ a₀ a₁ b₀ b₁ → + (a₀ * b₁ + (a₁ * b₀ + 0)) ≡ ((+ a₀) *ᶻ (+ b₁)) +ᶻ (((+ a₁) *ᶻ (+ b₀)) +ᶻ (+ 0))
    cast′ a₀ a₁ b₀ b₁ = cast a₀ a₁ b₁ b₀
    alg : ∀ x₀ x₁ y₀ y₁ → ((x₀ *ᶻ y₀) +ᶻ ((x₁ *ᶻ y₁) +ᶻ (+ 0))) - ((x₀ *ᶻ y₁) +ᶻ ((x₁ *ᶻ y₀) +ᶻ (+ 0))) ≡ (x₀ - x₁) *ᶻ (y₀ - y₁)
    alg = solve-∀

-- bias-⊞ with zero counts: 2·Zero(F ⊞ G) − N₁N₂ = (2·Zero F − N₁)(2·Zero G − N₂).
bias-⊞-cleared : ∀ {ds₁ ds₂} (P : Index ds₁ → F) (Q : Index ds₂ → F) →
  (+ (2 * ZeroSum P Q)) - (+ (N ds₁ * N ds₂)) ≡ ((+ (2 * Dist P o)) - (+ N ds₁)) *ᶻ ((+ (2 * Dist Q o)) - (+ N ds₂))
bias-⊞-cleared {ds₁} {ds₂} P Q = trans (sbias-total′ (ZeroSum P Q) (OneSum P Q) (N ds₁ * N ds₂) total-pairs)
  (trans (bias-⊞ P Q) (cong₂ _*ᶻ_ (sbias-total P) (sbias-total Q)))
  where
  sbias-total′ : ∀ z w n → z + w ≡ n → (+ (2 * z)) - (+ n) ≡ (+ z) - (+ w)
  sbias-total′ z w n e = trans (cong (λ m → (+ (2 * z)) - (+ m)) (sym e))
    (trans (cong₂ _-_ (ZP.pos-* 2 z) (ZP.pos-+ z w)) (alg (+ z) (+ w)))
    where
    alg : ∀ x y → ((+ 2) *ᶻ x) - (x +ᶻ y) ≡ x - y
    alg = solve-∀
  -- Z₀ + Z₁ = N₁N₂ on pairs: the two fibres of the sum exhaust the pairs.
  total-pairs : ZeroSum P Q + OneSum P Q ≡ N ds₁ * N ds₂
  total-pairs = trans (cong₂ _+_ (zero-sum₂ P Q) (one-sum P Q))
    (trans (nat-alg (Dist P o) (Dist P i) (Dist Q o) (Dist Q i)) (cong₂ _*_ (dist-total₂ P) (dist-total₂ Q)))
    where
    nat-alg : ∀ a₀ a₁ b₀ b₁ → (a₀ * b₀ + (a₁ * b₁ + 0)) + (a₀ * b₁ + (a₁ * b₀ + 0)) ≡ (a₀ + a₁) * (b₀ + b₁)
    nat-alg = NS.solve-∀

------------------------------------------------------------------------
-- The signed count is the character sum Σ_x ψ(T x).

private
  sum-pos : ∀ n (f : Fin n → ℕ) → ZS.sum {n} (λ k → + f k) ≡ + (NS′.sum {n} f)
  sum-pos ℕ.zero f = refl
  sum-pos (ℕ.suc n) f = trans (cong (λ v → (+ f zero) +ᶻ v) (sum-pos n (λ k → f (suc k)))) (sym (ZP.pos-+ (f zero) _))

  sum-neg : ∀ n (f : Fin n → ℤ) → ZS.sum {n} (λ k → - f k) ≡ - ZS.sum {n} f
  sum-neg ℕ.zero f = refl
  sum-neg (ℕ.suc n) f = trans (cong (λ v → (- f zero) +ᶻ v) (sum-neg n (λ k → f (suc k)))) (sym (ZP.neg-distrib-+ (f zero) _))

  ψ-split : ∀ v → ψ v ≡ (+ indicator (does (v ≟ o))) +ᶻ (- (+ indicator (does (v ≟ i))))
  ψ-split o = refl
  ψ-split i = refl

character-sum : ∀ {ds} (T : Index ds → F) → ZS.sum {N ds} (λ k → ψ (evalT T (to (points ds) k))) ≡ sbias T
character-sum {ds} T = trans (ZS.sum-cong-≋ {n = N ds} (λ k → ψ-split (evalT T (to (points ds) k))))
  (trans (ZS.∑-distrib-+ {n = N ds} (λ k → + indicator (does (evalT T (to (points ds) k) ≟ o))) (λ k → - (+ indicator (does (evalT T (to (points ds) k) ≟ i)))))
  (cong₂ _+ᶻ_ (sum-pos (N ds) (λ k → indicator (does (evalT T (to (points ds) k) ≟ o))))
    (trans (sum-neg (N ds) (λ k → + indicator (does (evalT T (to (points ds) k) ≟ i)))) (cong -_ (sum-pos (N ds) (λ k → indicator (does (evalT T (to (points ds) k) ≟ i))))))))
