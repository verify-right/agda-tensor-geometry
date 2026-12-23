{-# OPTIONS --safe --without-K #-}
-- Cleared character orthogonality for a prime field on Fin q, by counting.
--
-- For h : A → 𝔽_q on a finite set A, let D_h(c) = #{x | h x = c} (an element of the group semiring ℕ[𝔽_q, +],
-- with convolution (d ⊛ e)(c) = Σ_k d(k)·e(c − k)). For a ∈ 𝔽_q the "twisted distribution" D_{a·h} is the
-- image of D_h under the endomorphism x^k ↦ x^{ak} of the group ring; it plays the role of the character
-- sum Σ_x ζ^{a·h x} of ℤ[ζ_q], without constructing ζ. Two results:
--
--   character-orthogonality:   Σ_a D_{a·h}(c) + Z = |A| + q·[c = 0]·Z,   Z = D_h(0)
--       (c = 0: Σ_a #{a·h x = 0} = q·Z + (|A| − Z); c ≠ 0: Σ_a #{a·h x = c} = |A| − Z, since
--        a·u = c has exactly one solution a for u ≠ 0 and none for u = 0.)
--   cleared-bias-⊞:            Σ_a (D_{aF} ⊛ D_{aG})(c) + Z(F⊞G) = |A|·|B| + q·[c = 0]·Z(F⊞G)
--       where F⊞G (x, y) = F x + G y.  (D_{a(F⊞G)} = D_{aF} ⊛ D_{aG} by `count-convolution` and distributivity.)
--
-- Reading in ℤ[ζ_q]: q·Z(F⊞G) − |A||B| = Σ_{a ≠ 0} ψ_a(F)·ψ_a(G), the cleared form of
-- "the bias of a direct sum is a sum of products of character sums". Contrary to q = 2 there is no
-- product formula for the single quantity q·Z − N when q > 2.
-- Hypothesis `inv`: every nonzero element has a multiplicative inverse (a field).
-- Reference: Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2
-- (Fourier expansion of the bias); here the characters are replaced by counting twisted distributions.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AnalyticBiasCharacter {q : ℕ} {_+F_ _*F_ : Fin q → Fin q → Fin q} { -F_ : Fin q → Fin q} {0F 1F : Fin q}
  (isF : IsCommutativeRing _≡_ _+F_ _*F_ -F_ 0F 1F)
  (inv : ∀ u → u ≢ 0F → Σ (Fin q) (λ v → (u *F v) ≡ 1F)) where

import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; does)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring using (*-distribˡ-sum)
open import Counting.Finite using (Finite; size; to; count; indicator; does-⇔)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
open ≡-Reasoning
open import Counting.CountProduct using (finite-×)
open import Counting.CountConvolution using (sum-point)
open import Counting.CountSlices using (count-cong)
open import Tensor.AnalyticBiasSum isF using (sub; count-convolution)
open IsCommutativeRing isF using (zeroʳ; *-assoc; *-comm; *-identityʳ; distribˡ)

private
  ι : ∀ {a} {P : Set a} → Dec P → ℕ
  ι d = indicator (does d)

sum-const : ∀ n m → sum {n} (λ _ → m) ≡ n * m
sum-const zero m = refl
sum-const (suc n) m = cong (m +_) (sum-const n m)

-- a·u = c has the unique solution a = c·u⁻¹ when u·u⁻¹ = 1.
solve-⇔ : ∀ u v c a → (u *F v) ≡ 1F → ((c *F v) ≡ a) → ((a *F u) ≡ c)
solve-⇔ u v c a uv e = begin
  a *F u ≡⟨ cong (_*F u) (sym e) ⟩
  (c *F v) *F u ≡⟨ *-assoc c v u ⟩
  c *F (v *F u) ≡⟨ cong (c *F_) (*-comm v u) ⟩
  c *F (u *F v) ≡⟨ cong (c *F_) uv ⟩
  c *F 1F ≡⟨ *-identityʳ c ⟩
  c ∎

solve-⇐ : ∀ u v c a → (u *F v) ≡ 1F → ((a *F u) ≡ c) → ((c *F v) ≡ a)
solve-⇐ u v c a uv e = begin
  c *F v ≡⟨ cong (_*F v) (sym e) ⟩
  (a *F u) *F v ≡⟨ *-assoc a u v ⟩
  a *F (u *F v) ≡⟨ cong (a *F_) uv ⟩
  a *F 1F ≡⟨ *-identityʳ a ⟩
  a ∎

-- Σ_a [a·u = c] = 1 for u invertible.
sum-unit : ∀ u v c → (u *F v) ≡ 1F → sum {q} (λ a → ι ((a *F u) ≟ c)) ≡ 1
sum-unit u v c uv = trans
  (sum-cong-≋ {n = q} (λ a → sym (trans (NP.*-identityʳ _)
     (cong indicator (does-⇔ (λ e → solve-⇔ u v c a uv e) (λ e → solve-⇐ u v c a uv e) ((c *F v) ≟ a) ((a *F u) ≟ c))))))
  (sum-point (c *F v) (λ _ → 1))

-- Σ_a [a·0 = c] = q·[c = 0].
sum-zero-point : ∀ c → sum {q} (λ a → ι ((a *F 0F) ≟ c)) ≡ q * ι (c ≟ 0F)
sum-zero-point c = trans
  (sum-cong-≋ {n = q} (λ a → cong (λ t → ι (t ≟ c)) (zeroʳ a)))
  (trans (sum-const q _) (cong (q *_) (cong indicator (does-⇔ sym sym (0F ≟ c) (c ≟ 0F)))))

-- Pointwise: Σ_a [a·u = c] + [u = 0] = 1 + q·([c = 0]·[u = 0]).
point-orthogonality : ∀ u c →
  sum {q} (λ a → ι ((a *F u) ≟ c)) + ι (u ≟ 0F) ≡ 1 + q * (ι (c ≟ 0F) * ι (u ≟ 0F))
point-orthogonality u c with u ≟ 0F
... | no u≢0 with inv u u≢0
...   | v , uv = trans (cong (_+ 0) (sum-unit u v c uv)) (cong (1 +_) (sym (trans (cong (q *_) (NP.*-zeroʳ (ι (c ≟ 0F)))) (NP.*-zeroʳ q))))
point-orthogonality u c | yes refl = trans (cong (_+ 1) (sum-zero-point c))
  (trans (NP.+-comm _ 1) (cong (1 +_) (cong (q *_) (sym (NP.*-identityʳ _)))))

-- Σ over the points of A.
character-orthogonality : ∀ {A : Set} (E : Finite A) (h : A → Fin q) (c : Fin q) →
  sum {q} (λ a → count E (λ x → (a *F h x) ≟ c)) + count E (λ x → h x ≟ 0F)
  ≡ size E + q * (ι (c ≟ 0F) * count E (λ x → h x ≟ 0F))
character-orthogonality {A} E h c = begin
  sum {q} (λ a → sum {n} (λ i → ι ((a *F h (to E i)) ≟ c))) + sum {n} (λ i → ι (h (to E i) ≟ 0F))
    ≡⟨ cong (_+ _) (∑-comm {m = q} {n = n} (λ a i → ι ((a *F h (to E i)) ≟ c))) ⟩
  sum {n} (λ i → sum {q} (λ a → ι ((a *F h (to E i)) ≟ c))) + sum {n} (λ i → ι (h (to E i) ≟ 0F))
    ≡⟨ sym (∑-distrib-+ {n = n} (λ i → sum {q} (λ a → ι ((a *F h (to E i)) ≟ c))) (λ i → ι (h (to E i) ≟ 0F))) ⟩
  sum {n} (λ i → sum {q} (λ a → ι ((a *F h (to E i)) ≟ c)) + ι (h (to E i) ≟ 0F))
    ≡⟨ sum-cong-≋ {n = n} (λ i → point-orthogonality (h (to E i)) c) ⟩
  sum {n} (λ i → 1 + q * (ι (c ≟ 0F) * ι (h (to E i) ≟ 0F)))
    ≡⟨ ∑-distrib-+ {n = n} (λ _ → 1) (λ i → q * (ι (c ≟ 0F) * ι (h (to E i) ≟ 0F))) ⟩
  sum {n} (λ _ → 1) + sum {n} (λ i → q * (ι (c ≟ 0F) * ι (h (to E i) ≟ 0F)))
    ≡⟨ cong₂ _+_ (trans (sum-const n 1) (NP.*-identityʳ n))
         (trans (sym (*-distribˡ-sum {n = n} q (λ i → ι (c ≟ 0F) * ι (h (to E i) ≟ 0F))))
                (cong (q *_) (sym (*-distribˡ-sum {n = n} (ι (c ≟ 0F)) (λ i → ι (h (to E i) ≟ 0F)))))) ⟩
  n + q * (ι (c ≟ 0F) * sum {n} (λ i → ι (h (to E i) ≟ 0F))) ∎
  where
  n = size E

-- Direct sum: D_{a(F⊞G)} = D_{aF} ⊛ D_{aG}, hence the cleared multiplicativity.
cleared-bias-⊞ : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) (F : A → Fin q) (G : B → Fin q) (c : Fin q) →
  sum {q} (λ a → sum {q} (λ k → count EA (λ x → (a *F F x) ≟ k) * count EB (λ y → (a *F G y) ≟ sub c k)))
    + count (finite-× EA EB) (λ { (x , y) → (F x +F G y) ≟ 0F })
  ≡ size EA * size EB + q * (ι (c ≟ 0F) * count (finite-× EA EB) (λ { (x , y) → (F x +F G y) ≟ 0F }))
cleared-bias-⊞ EA EB F G c = trans (cong (_+ Z) step)
  (character-orthogonality (finite-× EA EB) (λ { (x , y) → F x +F G y }) c)
  where
  Z = count (finite-× EA EB) (λ { (x , y) → (F x +F G y) ≟ 0F })
  step : sum {q} (λ a → sum {q} (λ k → count EA (λ x → (a *F F x) ≟ k) * count EB (λ y → (a *F G y) ≟ sub c k)))
    ≡ sum {q} (λ a → count (finite-× EA EB) (λ { (x , y) → (a *F (F x +F G y)) ≟ c }))
  step = sum-cong-≋ {n = q} (λ a → trans
    (sym (count-convolution EA EB (λ x → a *F F x) (λ y → a *F G y) c))
    (sym (count-cong (finite-× EA EB) (λ { (x , y) → (a *F (F x +F G y)) ≟ c }) (λ { (x , y) → ((a *F F x) +F (a *F G y)) ≟ c })
       (λ { (x , y) → cong (λ t → does (t ≟ c)) (distribˡ a (F x) (G y)) }))))
