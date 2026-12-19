{-# OPTIONS --safe --without-K #-}
-- Equality in the monotonicity of pairings.
--
-- Let a ≥ b be tables with the same boundary and let the weights γ, δ be strictly increasing (Δγᵢ > 0 for 0 < i < p,
-- Δδⱼ > 0 for 0 < j < q).  If pair γ δ a = pair γ δ b then a i j = b i j for 0 < i < p and 0 < j < q (and, by the common
-- boundary, for all i ≤ p, j ≤ q).  Taken with `Lattice.Rearrangement` this characterizes the extremal couplings:
-- a Fréchet-bounded table whose pairing equals that of `upper` (or `lower`) coincides with it.
-- Proof. With ρ = a − b ≥ 0 and zero boundary, pair ρ = Σⱼ Σᵢ (Δδⱼ Δγᵢ) ρᵢⱼ (`Lattice.PairingMonotone.abel`) is a sum of
-- nonnegative terms; it vanishes only if every term does, and the weights are nonzero.
module Lattice.RearrangementEquality where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; _+_; _-_; _*_; _≤_; _<_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Lattice.PairingMonotone

private
  sum0 : ∀ {x y : ℤ} → 0ℤ ≤ x → 0ℤ ≤ y → x + y ≡ 0ℤ → x ≡ 0ℤ × y ≡ 0ℤ
  sum0 {x} {y} hx hy e = ZP.≤-antisym x≤0 hx , ZP.≤-antisym y≤0 hy
    where
    x≤0 : x ≤ 0ℤ
    x≤0 = ZP.≤-trans (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ x))) (ZP.+-monoʳ-≤ x hy)) (ZP.≤-reflexive e)
    y≤0 : y ≤ 0ℤ
    y≤0 = ZP.≤-trans (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityˡ y))) (ZP.+-monoˡ-≤ y hx)) (ZP.≤-reflexive e)

Σ<-zero⇒ : ∀ n {f : ℕ → ℤ} → (∀ i → 0ℤ ≤ f i) → Σ< n f ≡ 0ℤ → ∀ i → i <ₙ n → f i ≡ 0ℤ
Σ<-zero⇒ zero hf e i ()
Σ<-zero⇒ (suc n) {f} hf e i lt with sum0 (Σ<-nonneg n hf) (hf n) e
... | (s0 , fn0) with NP.<-cmp i n
...   | tri< lt′ _ _ = Σ<-zero⇒ n hf s0 i lt′
...   | tri≈ _ eq _ = trans (cong f eq) fn0
...   | tri> _ _ gt = ⊥-elim (NP.<⇒≱ gt (NP.≤-pred lt))

private
  cancelL : ∀ x y → x + y ≡ x + 0ℤ → y ≡ 0ℤ
  cancelL x y e = trans (sym (aux x y)) (trans (cong (λ (z : ℤ) → z - x) {x + y} {x + 0ℤ} e) (aux x 0ℤ))
    where aux : ∀ u v → (u + v) - u ≡ v
          aux = solve-∀

  nz : ∀ {x : ℤ} → 0ℤ < x → x ≡ 0ℤ → ⊥
  nz {x} p e = ZP.<-irrefl refl (subst (0ℤ <_) e p)


module _ (p q : ℕ) (γ δ : ℕ → ℤ) (a b : ℕ → ℕ → ℤ)
  (e0 : ∀ j → a 0 j ≡ b 0 j) (e0′ : ∀ i → a i 0 ≡ b i 0) (ep : ∀ j → a p j ≡ b p j) (eq : ∀ i → a i q ≡ b i q)
  (hγ : ∀ i → 0ℤ ≤ Δ γ i) (hδ : ∀ j → 0ℤ ≤ Δ δ j)
  (sγ : ∀ i → 0 <ₙ i → i <ₙ p → 0ℤ < Δ γ i) (sδ : ∀ j → 0 <ₙ j → j <ₙ q → 0ℤ < Δ δ j)
  (ab : ∀ i j → b i j ≤ a i j) where

  private
    ρ : ℕ → ℕ → ℤ
    ρ i j = a i j - b i j
    sub0 : ∀ {x y : ℤ} → x ≡ y → x - y ≡ 0ℤ
    sub0 = ZP.i≡j⇒i-j≡0
    back : ∀ i j → a i j ≡ b i j + ρ i j
    back i j = sym (back′ (b i j) (a i j))
      where back′ : ∀ u v → u + (v - u) ≡ v
            back′ = solve-∀

  pair-eq⇒ : pair p q γ δ a ≡ pair p q γ δ b → ∀ i j → 0 <ₙ i → i <ₙ p → 0 <ₙ j → j <ₙ q → a i j ≡ b i j
  pair-eq⇒ heq i j 0<i i<p 0<j j<q = sub-zero (cancel-mul (Σ<-zero⇒ p (λ i′ → T≥ i′ j) (Σ<-zero⇒ q outer≥ pρ0 j j<q) i i<p))
    where
    T : ℕ → ℕ → ℤ
    T i′ j′ = (Δ δ j′ * Δ γ i′) * ρ i′ j′
    T≥ : ∀ i′ j′ → 0ℤ ≤ T i′ j′
    T≥ i′ j′ = mul-nonneg (mul-nonneg (hδ j′) (hγ i′)) (ZP.i≤j⇒0≤j-i (ab i′ j′))
    outer≥ : ∀ j′ → 0ℤ ≤ Σ< p (λ i′ → T i′ j′)
    outer≥ j′ = Σ<-nonneg p (λ i′ → T≥ i′ j′)
    ab-eq = abel p q γ δ ρ (λ j′ → sub0 (e0 j′)) (λ i′ → sub0 (e0′ i′)) (λ j′ → sub0 (ep j′)) (λ i′ → sub0 (eq i′))
    split-pair : pair p q γ δ a ≡ pair p q γ δ b + pair p q γ δ ρ
    split-pair = trans (pair-ext p q γ δ back) (pair-add p q γ δ b ρ)
    pρ0′ : pair p q γ δ b + pair p q γ δ ρ ≡ pair p q γ δ b + 0ℤ
    pρ0′ = trans (sym split-pair) (trans heq (sym (ZP.+-identityʳ _)))
    pρ0 : Σ< q (λ j′ → Σ< p (λ i′ → T i′ j′)) ≡ 0ℤ
    pρ0 = trans (sym ab-eq) (cancelL (pair p q γ δ b) (pair p q γ δ ρ) pρ0′)
    cancel-mul : T i j ≡ 0ℤ → ρ i j ≡ 0ℤ
    cancel-mul t with ZP.i*j≡0⇒i≡0∨j≡0 (Δ δ j * Δ γ i) t
    ... | inj₂ r0 = r0
    ... | inj₁ pr with ZP.i*j≡0⇒i≡0∨j≡0 (Δ δ j) pr
    ...   | inj₁ d0 = ⊥-elim (nz (sδ j 0<j j<q) d0)
    ...   | inj₂ g0 = ⊥-elim (nz (sγ i 0<i i<p) g0)
    sub-zero : ρ i j ≡ 0ℤ → a i j ≡ b i j
    sub-zero r0 = ZP.i-j≡0⇒i≡j _ _ r0
