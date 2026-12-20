{-# OPTIONS --safe --without-K #-}
-- Absolute bounds on integer dot products from bounds on the listed entries.
--
-- If every entry of xs has absolute value at most b, every entry of ys at most c, and xs has length n,
-- then ∣xs · ys∣ ≤ n · b · c (`bound-dot-∈`). The proof is the induction behind
-- `Arithmetic.HeightCalculus.bound-dot`, using `bound-+` and `bound-*` at each step, but the entry
-- hypotheses quantify over list membership. `bound-dot` quantifies over all integers, and no natural
-- number bounds every integer (`uniform-bound-absurd`), so its premises can never be supplied.
--
-- Dyadic form. With b = 2^a, c = 2^c′ and n ≤ 2^h the bound is 2^((a+c′)+h) (`low-error-dot`).
-- Equal lengths are not needed: `dot` truncates to the shorter list, so only the length of xs counts.
--
-- Precision form. Arithmetic tensor geometry §9.2 calls a term with entries of absolute value at most
-- 2^(−z) a low error at level z, and requires the sum of absolute path weights to an output entry to be
-- bounded. Over a common denominator 2^D, a numerator ℓ represents such an entry when 2^z · ∣ℓ∣ ≤ 2^D. A
-- dot product with integer weights of absolute value at most 2^a and length at most 2^h preserves this
-- form with D replaced by (a + D) + h (`low-error-dot-cleared`): the weights cost a + h bits of
-- precision. Stating it with the denominator cleared avoids subtracting exponents.
-- Source: Arithmetic tensor geometry (December 11, 2026), §9.2 "How substitution affects precision",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
-- The paper uses the estimate without stating it as a lemma; this module states the finite bound.
module Arithmetic.LowErrorDot where

open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.HeightCalculus using (Bound; bound-+; bound-*; bound-mono; dot)

-- No natural number bounds every integer: b + 1 is a counterexample.
uniform-bound-absurd : ∀ b → ¬ (∀ x → Bound b x)
uniform-bound-absurd b h = NP.<-irrefl PE.refl (h (+ ℕ.suc b))

-- ∣xs · ys∣ ≤ length xs · (b · c) from bounds on the entries that occur.
bound-dot-∈ : ∀ xs ys b c → (∀ {x} → x ∈ xs → Bound b x) → (∀ {y} → y ∈ ys → Bound c y) →
              Bound (length xs * (b * c)) (dot xs ys)
bound-dot-∈ []       ys       b c _  _  = NP.≤-refl
bound-dot-∈ (x ∷ xs) []       b c _  _  = ℕ.z≤n
bound-dot-∈ (x ∷ xs) (y ∷ ys) b c hx hy =
  bound-+ (x *ᶻ y) (dot xs ys) (bound-* x y (hx (here PE.refl)) (hy (here PE.refl)))
          (bound-dot-∈ xs ys b c (λ m → hx (there m)) (λ m → hy (there m)))

-- n · (2^a · 2^c) ≤ 2^((a + c) + h) when n ≤ 2^h.
dyadic-budget : ∀ a c h n → n ≤ 2 ^ h → n * (2 ^ a * 2 ^ c) ≤ 2 ^ ((a + c) + h)
dyadic-budget a c h n le = begin
  n * (2 ^ a * 2 ^ c)     ≤⟨ NP.*-monoˡ-≤ (2 ^ a * 2 ^ c) le ⟩
  2 ^ h * (2 ^ a * 2 ^ c) ≡⟨ PE.cong (2 ^ h *_) (PE.sym (NP.^-distribˡ-+-* 2 a c)) ⟩
  2 ^ h * 2 ^ (a + c)     ≡⟨ NP.*-comm (2 ^ h) (2 ^ (a + c)) ⟩
  2 ^ (a + c) * 2 ^ h     ≡⟨ PE.sym (NP.^-distribˡ-+-* 2 (a + c) h) ⟩
  2 ^ ((a + c) + h)       ∎
  where open NP.≤-Reasoning

-- Dyadic entry bounds 2^a, 2^c and length at most 2^h give the bound 2^((a + c) + h).
low-error-dot : ∀ a c h xs ys → length xs ≤ 2 ^ h →
                (∀ {x} → x ∈ xs → Bound (2 ^ a) x) → (∀ {y} → y ∈ ys → Bound (2 ^ c) y) →
                Bound (2 ^ ((a + c) + h)) (dot xs ys)
low-error-dot a c h xs ys len hx hy =
  bound-mono {x = dot xs ys} (dyadic-budget a c h (length xs) len) (bound-dot-∈ xs ys (2 ^ a) (2 ^ c) hx hy)

-- Scaling the second list scales the dot product.
dot-scaleʳ : ∀ k xs ys → dot xs (map (k *ᶻ_) ys) ≡ k *ᶻ dot xs ys
dot-scaleʳ k []       ys       = PE.sym (ZP.*-zeroʳ k)
dot-scaleʳ k (x ∷ xs) []       = PE.sym (ZP.*-zeroʳ k)
dot-scaleʳ k (x ∷ xs) (y ∷ ys) = begin
  x *ᶻ (k *ᶻ y) +ᶻ dot xs (map (k *ᶻ_) ys) ≡⟨ PE.cong₂ _+ᶻ_ (swap x k y) (dot-scaleʳ k xs ys) ⟩
  k *ᶻ (x *ᶻ y) +ᶻ k *ᶻ dot xs ys          ≡⟨ PE.sym (ZP.*-distribˡ-+ k (x *ᶻ y) (dot xs ys)) ⟩
  k *ᶻ (x *ᶻ y +ᶻ dot xs ys)               ∎
  where
  open PE.≡-Reasoning
  swap : ∀ x k y → x *ᶻ (k *ᶻ y) ≡ k *ᶻ (x *ᶻ y)
  swap x k y = PE.trans (PE.sym (ZP.*-assoc x k y))
                        (PE.trans (PE.cong (_*ᶻ y) (ZP.*-comm x k)) (ZP.*-assoc k x y))

-- A numerator ℓ over denominator 2^D is a low error at level z: 2^z · ∣ℓ∣ ≤ 2^D.
LowError : ℕ → ℕ → ℤ → Set
LowError z D ℓ = 2 ^ z * ∣ ℓ ∣ ≤ 2 ^ D

private
  scaled : ∀ z ℓ → ∣ + (2 ^ z) *ᶻ ℓ ∣ ≡ 2 ^ z * ∣ ℓ ∣
  scaled z ℓ = ZP.∣i*j∣≡∣i∣*∣j∣ (+ (2 ^ z)) ℓ

-- Weights bounded by 2^a, at most 2^h of them, applied to low errors at level z over 2^D, give a low
-- error at level z over 2^((a + D) + h).
low-error-dot-cleared : ∀ a z D h ws ℓs → length ws ≤ 2 ^ h →
                        (∀ {w} → w ∈ ws → Bound (2 ^ a) w) → (∀ {ℓ} → ℓ ∈ ℓs → LowError z D ℓ) →
                        LowError z ((a + D) + h) (dot ws ℓs)
low-error-dot-cleared a z D h ws ℓs len hw hℓ =
  PE.subst (_≤ 2 ^ ((a + D) + h))
           (PE.trans (PE.cong ∣_∣ (dot-scaleʳ (+ (2 ^ z)) ws ℓs)) (scaled z (dot ws ℓs)))
           (low-error-dot a D h ws (map (+ (2 ^ z) *ᶻ_) ℓs) len hw hm)
  where
  hm : ∀ {y} → y ∈ map (+ (2 ^ z) *ᶻ_) ℓs → Bound (2 ^ D) y
  hm m with ∈-map⁻ (+ (2 ^ z) *ᶻ_) m
  ... | ℓ , m′ , PE.refl = PE.subst (_≤ 2 ^ D) (PE.sym (scaled z ℓ)) (hℓ m′)
