{-# OPTIONS --safe --without-K #-}
-- Norms are constant along a family (report degen_semicontinu, T5(1)).
--
-- For a single descending chain F₀ ⊇ F₁ ⊇ … with dimensions cᵢ = dim Fᵢ, the intersection table is
-- r i j = dim (Fᵢ ∩ Fⱼ) = c (max i j), so the joint grade w i j vanishes off the diagonal and w i i = cᵢ − cᵢ₊₁
-- (`w-chain`). Hence ‖f‖² = pair γ γ r = Σᵢ γᵢ² (cᵢ − cᵢ₊₁) (`norm-chain`), which depends only on the weights and the step
-- dimensions: it is constant along a family with fixed dimensions (`norm-const`).
module Lattice.PairingChain where

open import Data.Nat.Base using (ℕ; zero; suc; _⊔_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; 0ℤ)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Finite.SumZ using (sumZ-cong)
open import Finite.SumZOrder using (sumZ-zeros; sumZ-single)
open import Lattice.PairingMonotone using (Σ<; Σ<-cong; w; pair)

-- Table of a single chain.
chainTable : (ℕ → ℤ) → ℕ → ℕ → ℤ
chainTable c i j = c (i ⊔ j)

private

w-above : ∀ c i j → i < j → w (chainTable c) i j ≡ 0ℤ
w-above c i j lt rewrite NP.m≤n⇒m⊔n≡n (NP.<⇒≤ lt) | NP.m≤n⇒m⊔n≡n lt
  | NP.m≤n⇒m⊔n≡n (NP.m≤n⇒m≤1+n (NP.<⇒≤ lt)) | NP.m≤n⇒m⊔n≡n (s≤s (NP.<⇒≤ lt)) = ring (c j) (c (suc j))
  where ring : ∀ a b → a - a - b + b ≡ 0ℤ
        ring = solve-∀

w-below : ∀ c i j → j < i → w (chainTable c) i j ≡ 0ℤ
w-below c i j lt rewrite NP.m≥n⇒m⊔n≡m (NP.<⇒≤ lt) | NP.m≥n⇒m⊔n≡m (NP.m≤n⇒m≤1+n (NP.<⇒≤ lt))
  | NP.m≥n⇒m⊔n≡m lt | NP.m≥n⇒m⊔n≡m (s≤s (NP.<⇒≤ lt)) = ring (c i) (c (suc i))
  where ring : ∀ a b → a - b - a + b ≡ 0ℤ
        ring = solve-∀

w-diag : ∀ c i → w (chainTable c) i i ≡ c i - c (suc i)
w-diag c i rewrite NP.⊔-idem i | NP.m≥n⇒m⊔n≡m (NP.n≤1+n i) | NP.m≤n⇒m⊔n≡n (NP.n≤1+n i) | NP.⊔-idem (suc i) = ring (c i) (c (suc i))
  where ring : ∀ a b → a - b - b + b ≡ a - b
        ring = solve-∀

private
  mul0 : ∀ x → x * 0ℤ ≡ 0ℤ
  mul0 = solve-∀

-- ‖f‖² of a single chain with dimensions cᵢ and weights γᵢ.
norm-chain : ∀ p γ c → pair p p γ γ (chainTable c) ≡ Σ< p (λ i → (γ i * γ i) * (c i - c (suc i)))
norm-chain p γ c = sumZ-cong p (λ i lt → trans (sumZ-single p _ i lt (λ j _ ne → off i j ne)) (cong ((γ i * γ i) *_) (w-diag c i)))
  where
  off : ∀ i j → (j ≡ i → ⊥) → (γ i * γ j) * w (chainTable c) i j ≡ 0ℤ
  off i j ne with NP.<-cmp i j
  ... | tri< lt _ _ = trans (cong ((γ i * γ j) *_) (w-above c i j lt)) (mul0 (γ i * γ j))
  ... | tri≈ _ e _ = ⊥-elim (ne (sym e))
  ... | tri> _ _ gt = trans (cong ((γ i * γ j) *_) (w-below c i j gt)) (mul0 (γ i * γ j))

-- The norm depends only on the step dimensions: it is constant along a family with fixed dimensions.
norm-const : ∀ p γ (c c′ : ℕ → ℤ) → (∀ i → i < p → c i ≡ c′ i) → (∀ i → i < p → c (suc i) ≡ c′ (suc i)) →
  pair p p γ γ (chainTable c) ≡ pair p p γ γ (chainTable c′)
norm-const p γ c c′ e e′ = trans (norm-chain p γ c) (trans (sumZ-cong p (λ i lt → cong ((γ i * γ i) *_) (cong₂ _-_ (e i lt) (e′ i lt)))) (sym (norm-chain p γ c′)))

-- Margins (T4(3)): the row sums of the joint grade telescope to the difference of the boundary columns, so they are
-- fixed when the boundary dimensions r i 0 and r i q are fixed.
row-sum : ∀ q (r : ℕ → ℕ → ℤ) i → Σ< q (λ j → w r i j) ≡ (r i 0 - r (suc i) 0) - (r i q - r (suc i) q)
row-sum zero r i = ring (r i 0) (r (suc i) 0)
  where ring : ∀ a b → 0ℤ ≡ (a - b) - (a - b)
        ring = solve-∀
row-sum (suc q) r i = trans (cong (_+ w r i q) (row-sum q r i)) (ring (r i 0) (r (suc i) 0) (r i q) (r (suc i) q) (r i (suc q)) (r (suc i) (suc q)))
  where ring : ∀ a b c d e f → ((a - b) - (c - d)) + (c - d - e + f) ≡ (a - b) - (e - f)
        ring = solve-∀

col-sum : ∀ p (r : ℕ → ℕ → ℤ) j → Σ< p (λ i → w r i j) ≡ (r 0 j - r 0 (suc j)) - (r p j - r p (suc j))
col-sum zero r j = ring (r 0 j) (r 0 (suc j))
  where ring : ∀ a b → 0ℤ ≡ (a - b) - (a - b)
        ring = solve-∀
col-sum (suc p) r j = trans (cong (_+ w r p j) (col-sum p r j)) (ring (r 0 j) (r 0 (suc j)) (r p j) (r p (suc j)) (r (suc p) j) (r (suc p) (suc j)))
  where ring : ∀ a b c d e f → ((a - b) - (c - d)) + (c - e - d + f) ≡ (a - b) - (e - f)
        ring = solve-∀
