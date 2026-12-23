{-# OPTIONS --safe --without-K #-}
-- Newton–Girard identities over a commutative ring.
--
-- For a list xs of ring elements let eₖ(xs) be the elementary symmetric
-- function, defined by  e [] = 1, 0, 0, …  and  e (x ∷ xs) = e xs + x · shift (e xs).
-- With the sign-twisted power sums  Qᵢ(xs) = Σ_{y∈xs} y(−y)ⁱ = (−1)ⁱ p_{i+1}(xs)
-- the identity is
--
--   (n+1) · e_{n+1}(xs) = Σ_{a+i=n} e_a(xs) · Qᵢ(xs)          (`newton`)
--
-- i.e.  k eₖ = Σ_{i=1..k} (−1)^{i−1} e_{k−i} pᵢ  for k = n+1  (`newton-signed`).
-- Index sets are pairs a + i = n, so no truncated subtraction occurs.
--
-- Reference: Macdonald, Symmetric Functions and Hall Polynomials, I (2.11').
open import Algebra.Bundles using (CommutativeRing)
module Algebra.NewtonGirard {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR renaming (Carrier to R)
open import Algebra.Properties.Ring ring using (-1*x≈-x)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing CR (λ _ → nothing))

Seq : Set c
Seq = ℕ → R

-- Natural-number multiples and powers.
n# : ℕ → R
n# zero = 0#
n# (suc k) = 1# + n# k

pw : R → ℕ → R
pw y zero = 1#
pw y (suc i) = y * pw y i

-- Shift and Cauchy convolution  conv f g n = Σ_{a+b=n} f a · g b.
shift : Seq → Seq
shift f zero = 0#
shift f (suc a) = f a

conv : Seq → Seq → ℕ → R
conv f g zero = f 0 * g 0
conv f g (suc n) = f 0 * g (suc n) + conv (λ a → f (suc a)) g n

-- Elementary symmetric functions and sign-twisted power sums.
e : List R → Seq
e [] zero = 1#
e [] (suc k) = 0#
e (x ∷ xs) a = e xs a + x * shift (e xs) a

Q : List R → Seq
Q [] i = 0#
Q (x ∷ xs) i = Q xs i + x * pw (- x) i

-- Ordinary power sums.
p : List R → ℕ → R
p [] i = 0#
p (x ∷ xs) i = p xs i + pw x i

------------------------------------------------------------------------
-- Convolution laws

conv-+ˡ : ∀ f g h n → conv (λ a → f a + g a) h n ≈ conv f h n + conv g h n
conv-+ˡ f g h zero = distribʳ _ _ _
conv-+ˡ f g h (suc n) = begin
  (f 0 + g 0) * h (suc n) + conv (λ a → f (suc a) + g (suc a)) h n
    ≈⟨ +-cong (distribʳ _ _ _) (conv-+ˡ (λ a → f (suc a)) (λ a → g (suc a)) h n) ⟩
  (f 0 * h (suc n) + g 0 * h (suc n)) + (conv (λ a → f (suc a)) h n + conv (λ a → g (suc a)) h n)
    ≈⟨ solve 4 (λ a b c d → ((a ⊕ b) ⊕ (c ⊕ d)) ⊜ ((a ⊕ c) ⊕ (b ⊕ d))) refl _ _ _ _ ⟩
  (f 0 * h (suc n) + conv (λ a → f (suc a)) h n) + (g 0 * h (suc n) + conv (λ a → g (suc a)) h n) ∎

conv-+ʳ : ∀ f g h n → conv f (λ a → g a + h a) n ≈ conv f g n + conv f h n
conv-+ʳ f g h zero = distribˡ _ _ _
conv-+ʳ f g h (suc n) = begin
  f 0 * (g (suc n) + h (suc n)) + conv (λ a → f (suc a)) (λ a → g a + h a) n
    ≈⟨ +-cong (distribˡ _ _ _) (conv-+ʳ (λ a → f (suc a)) g h n) ⟩
  (f 0 * g (suc n) + f 0 * h (suc n)) + (conv (λ a → f (suc a)) g n + conv (λ a → f (suc a)) h n)
    ≈⟨ solve 4 (λ a b c d → ((a ⊕ b) ⊕ (c ⊕ d)) ⊜ ((a ⊕ c) ⊕ (b ⊕ d))) refl _ _ _ _ ⟩
  (f 0 * g (suc n) + conv (λ a → f (suc a)) g n) + (f 0 * h (suc n) + conv (λ a → f (suc a)) h n) ∎

conv-*ˡ : ∀ y f g n → conv (λ a → y * f a) g n ≈ y * conv f g n
conv-*ˡ y f g zero = *-assoc _ _ _
conv-*ˡ y f g (suc n) = begin
  (y * f 0) * g (suc n) + conv (λ a → y * f (suc a)) g n
    ≈⟨ +-cong (*-assoc _ _ _) (conv-*ˡ y (λ a → f (suc a)) g n) ⟩
  y * (f 0 * g (suc n)) + y * conv (λ a → f (suc a)) g n
    ≈⟨ sym (distribˡ _ _ _) ⟩
  y * (f 0 * g (suc n) + conv (λ a → f (suc a)) g n) ∎

conv-*ʳ : ∀ y f g n → conv f (λ a → y * g a) n ≈ y * conv f g n
conv-*ʳ y f g zero = solve 3 (λ y a b → (a ⊗ (y ⊗ b)) ⊜ (y ⊗ (a ⊗ b))) refl y (f 0) (g 0)
conv-*ʳ y f g (suc n) = begin
  f 0 * (y * g (suc n)) + conv (λ a → f (suc a)) (λ a → y * g a) n
    ≈⟨ +-cong (solve 3 (λ y a b → (a ⊗ (y ⊗ b)) ⊜ (y ⊗ (a ⊗ b))) refl y (f 0) (g (suc n)))
              (conv-*ʳ y (λ a → f (suc a)) g n) ⟩
  y * (f 0 * g (suc n)) + y * conv (λ a → f (suc a)) g n
    ≈⟨ sym (distribˡ _ _ _) ⟩
  y * (f 0 * g (suc n) + conv (λ a → f (suc a)) g n) ∎

conv-zeroʳ : ∀ f n → conv f (λ _ → 0#) n ≈ 0#
conv-zeroʳ f zero = zeroʳ _
conv-zeroʳ f (suc n) = trans (+-cong (zeroʳ _) (conv-zeroʳ (λ a → f (suc a)) n)) (+-identityˡ _)

-- Peeling the last term instead of the first.
conv-snoc : ∀ f g n → conv f g (suc n) ≈ f (suc n) * g 0 + conv f (λ i → g (suc i)) n
conv-snoc f g zero = +-comm _ _
conv-snoc f g (suc n) = begin
  f 0 * g (suc (suc n)) + conv (λ a → f (suc a)) g (suc n)
    ≈⟨ +-congˡ (conv-snoc (λ a → f (suc a)) g n) ⟩
  f 0 * g (suc (suc n)) + (f (suc (suc n)) * g 0 + conv (λ a → f (suc a)) (λ i → g (suc i)) n)
    ≈⟨ solve 3 (λ a b c → (a ⊕ (b ⊕ c)) ⊜ (b ⊕ (a ⊕ c))) refl _ _ _ ⟩
  f (suc (suc n)) * g 0 + (f 0 * g (suc (suc n)) + conv (λ a → f (suc a)) (λ i → g (suc i)) n) ∎

conv-shift-zero : ∀ f g → conv (shift f) g 0 ≈ 0#
conv-shift-zero f g = zeroˡ _

conv-shift-suc : ∀ f g n → conv (shift f) g (suc n) ≈ conv f g n
conv-shift-suc f g n = trans (+-congˡ refl) (trans (+-cong (zeroˡ _) refl) (+-identityˡ _))

------------------------------------------------------------------------
-- Inductive step: adjoining a variable x.

module Step (x : R) (E Qs : Seq) where
  E′ Q′ Rx : Seq
  E′ a = E a + x * shift E a
  Rx i = pw (- x) i
  Q′ i = Qs i + x * Rx i

  -- S_{m+1} + x S_m = E_{m+1}  for S_m = Σ_{a+i=m} E_a (−x)ⁱ.
  S-rec : ∀ m → conv E Rx (suc m) + x * conv E Rx m ≈ E (suc m)
  S-rec m = begin
    conv E Rx (suc m) + x * conv E Rx m
      ≈⟨ +-congʳ (trans (conv-snoc E Rx m) (+-cong (*-identityʳ _) (conv-*ʳ (- x) E Rx m))) ⟩
    (E (suc m) + (- x) * conv E Rx m) + x * conv E Rx m
      ≈⟨ trans (+-assoc _ _ _) (trans (+-congˡ (trans (sym (distribʳ _ _ _)) (trans (*-congʳ (-‿inverseˡ x)) (zeroˡ _)))) (+-identityʳ _)) ⟩
    E (suc m) ∎

  expand : ∀ n → conv E′ Q′ n ≈
    conv E Qs n + x * conv E Rx n + (x * conv (shift E) Qs n + x * (x * conv (shift E) Rx n))
  expand n = begin
    conv E′ Q′ n
      ≈⟨ conv-+ˡ E (λ a → x * shift E a) Q′ n ⟩
    conv E Q′ n + conv (λ a → x * shift E a) Q′ n
      ≈⟨ +-cong (conv-+ʳ E Qs (λ i → x * Rx i) n) (conv-*ˡ x (shift E) Q′ n) ⟩
    (conv E Qs n + conv E (λ i → x * Rx i) n) + x * conv (shift E) Q′ n
      ≈⟨ +-cong (+-congˡ (conv-*ʳ x E Rx n)) (*-congˡ (conv-+ʳ (shift E) Qs (λ i → x * Rx i) n)) ⟩
    (conv E Qs n + x * conv E Rx n) + x * (conv (shift E) Qs n + conv (shift E) (λ i → x * Rx i) n)
      ≈⟨ +-congˡ (*-congˡ (+-congˡ (conv-*ʳ x (shift E) Rx n))) ⟩
    (conv E Qs n + x * conv E Rx n) + x * (conv (shift E) Qs n + x * conv (shift E) Rx n)
      ≈⟨ +-congˡ (distribˡ _ _ _) ⟩
    (conv E Qs n + x * conv E Rx n) + (x * conv (shift E) Qs n + x * (x * conv (shift E) Rx n)) ∎

  step : (∀ n → n# (suc n) * E (suc n) ≈ conv E Qs n)
       → ∀ n → n# (suc n) * E′ (suc n) ≈ conv E′ Q′ n
  step ih zero = begin
    (1# + 0#) * (E 1 + x * E 0)
      ≈⟨ trans (*-congʳ (+-identityʳ 1#)) (*-identityˡ _) ⟩
    E 1 + x * E 0
      ≈⟨ +-cong (trans (sym (*-identityˡ _)) (trans (*-congʳ (sym (+-identityʳ 1#))) (ih 0))) (*-congˡ (sym (*-identityʳ _))) ⟩

    conv E Qs 0 + x * conv E Rx 0
      ≈⟨ sym (trans (+-congˡ zeros) (+-identityʳ _)) ⟩
    (conv E Qs 0 + x * conv E Rx 0) + (x * conv (shift E) Qs 0 + x * (x * conv (shift E) Rx 0))
      ≈⟨ sym (expand 0) ⟩
    conv E′ Q′ 0 ∎
    where
      zeros : x * conv (shift E) Qs 0 + x * (x * conv (shift E) Rx 0) ≈ 0#
      zeros = trans (+-cong (trans (*-congˡ (conv-shift-zero E Qs)) (zeroʳ x))
                            (trans (*-congˡ (trans (*-congˡ (conv-shift-zero E Rx)) (zeroʳ x))) (zeroʳ x)))
                    (+-identityˡ 0#)
  step ih (suc m) = begin
    n# (suc (suc m)) * (E (suc (suc m)) + x * E (suc m))
      ≈⟨ solve 5 (λ o n a x b → ((o ⊕ n) ⊗ (a ⊕ x ⊗ b)) ⊜ (((o ⊕ n) ⊗ a) ⊕ (x ⊗ (n ⊗ b) ⊕ o ⊗ (x ⊗ b))))
               refl 1# (n# (suc m)) (E (suc (suc m))) x (E (suc m)) ⟩
    n# (suc (suc m)) * E (suc (suc m)) + (x * (n# (suc m) * E (suc m)) + 1# * (x * E (suc m)))
      ≈⟨ +-congˡ (+-congˡ (*-identityˡ _)) ⟩
    n# (suc (suc m)) * E (suc (suc m)) + (x * (n# (suc m) * E (suc m)) + x * E (suc m))
      ≈⟨ +-cong (ih (suc m)) (+-cong (*-congˡ (sym eB)) (*-congˡ (sym (S-rec m)))) ⟩
    conv E Qs (suc m) + (x * conv (shift E) Qs (suc m) + x * (conv E Rx (suc m) + x * conv E Rx m))
      ≈⟨ +-congˡ (+-congˡ (*-congˡ (+-congˡ (*-congˡ (sym (conv-shift-suc E Rx m)))))) ⟩
    conv E Qs (suc m) + (x * conv (shift E) Qs (suc m) + x * (conv E Rx (suc m) + x * conv (shift E) Rx (suc m)))
      ≈⟨ solve 5 (λ a b s c y → (a ⊕ (y ⊗ b ⊕ y ⊗ (s ⊕ y ⊗ c))) ⊜ ((a ⊕ y ⊗ s) ⊕ (y ⊗ b ⊕ y ⊗ (y ⊗ c))))
               refl _ _ _ _ x ⟩
    conv E Qs (suc m) + x * conv E Rx (suc m) + (x * conv (shift E) Qs (suc m) + x * (x * conv (shift E) Rx (suc m)))
      ≈⟨ sym (expand (suc m)) ⟩
    conv E′ Q′ (suc m) ∎
    where
      eB : conv (shift E) Qs (suc m) ≈ n# (suc m) * E (suc m)
      eB = trans (conv-shift-suc E Qs m) (sym (ih m))

------------------------------------------------------------------------
-- Newton–Girard identity

newton : ∀ xs n → n# (suc n) * e xs (suc n) ≈ conv (e xs) (Q xs) n
newton [] n = trans (zeroʳ _) (sym (conv-zeroʳ (e []) n))
newton (x ∷ xs) = Step.step x (e xs) (Q xs) (newton xs)

-- Q is (−1)ⁱ p_{i+1}.
pw-neg : ∀ y i → pw (- y) i ≈ pw (- 1#) i * pw y i
pw-neg y zero = sym (*-identityˡ 1#)
pw-neg y (suc i) = begin
  (- y) * pw (- y) i                       ≈⟨ *-cong (sym (-1*x≈-x y)) (pw-neg y i) ⟩
  ((- 1#) * y) * (pw (- 1#) i * pw y i)    ≈⟨ solve 4 (λ m y a b → ((m ⊗ y) ⊗ (a ⊗ b)) ⊜ ((m ⊗ a) ⊗ (y ⊗ b))) refl (- 1#) y _ _ ⟩
  ((- 1#) * pw (- 1#) i) * (y * pw y i)    ∎

Q-signed : ∀ xs i → Q xs i ≈ pw (- 1#) i * p xs (suc i)
Q-signed [] i = sym (zeroʳ _)
Q-signed (x ∷ xs) i = trans (+-cong (Q-signed xs i) (trans (*-congˡ (pw-neg x i))
  (solve 3 (λ x m a → (x ⊗ (m ⊗ a)) ⊜ (m ⊗ (x ⊗ a))) refl x _ _)))
  (sym (distribˡ _ _ _))
