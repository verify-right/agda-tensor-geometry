{-# OPTIONS --safe --without-K #-}
-- Running maximum of two subexponential sequences.
-- pmax f g n = max(1, f 1, g 1, …, f n, g n) is nondecreasing, dominates f and g on positive indices
-- and is subexponential when f and g are.  Upper bound: below the threshold of f and g the values
-- are bounded by the constant M = pmax N₀ and M·kⁿ ≤ (k+1)ⁿ for n ≥ k·M
-- (Algebra.SubexponentialConstant.const-upper); above it f(i)·kⁿ = f(i)·kⁱ·kⁿ⁻ⁱ ≤ (k+1)ⁿ.
-- Used for the asymptotic compatibility of ≲ with sums (Algebra.AsymptoticSum); sequences:
-- Strassen 1988, "The asymptotic spectrum of tensors", §2.
module Algebra.SubexponentialMax where

open import Algebra.SubexponentialSequence using (Subexp)
open import Algebra.SubexponentialConstant using (const-upper)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; _⊔_; s≤s; z≤n)
open import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module _ (f g : ℕ → ℕ) where
  pmax : ℕ → ℕ
  pmax zero = 1
  pmax (suc n) = (pmax n ⊔ f (suc n)) ⊔ g (suc n)

  pmax-pos : ∀ n → 1 ≤ pmax n
  pmax-pos zero = s≤s z≤n
  pmax-pos (suc n) = ≤-trans (pmax-pos n) (≤-trans (m≤m⊔n _ _) (m≤m⊔n _ _))

  pmax-step : ∀ n → pmax n ≤ pmax (suc n)
  pmax-step n = ≤-trans (m≤m⊔n _ _) (m≤m⊔n _ _)

  pmax-mono : ∀ n i → i ≤ n → pmax i ≤ pmax n
  pmax-mono zero i i≤n = ≤-reflexive (cong pmax (n≤0⇒n≡0 i≤n))
  pmax-mono (suc n) i i≤n with m≤n⇒m<n∨m≡n i≤n
  ... | inj₂ refl = ≤-refl
  ... | inj₁ (s≤s i≤n′) = ≤-trans (pmax-mono n i i≤n′) (pmax-step n)

  f≤pmax : ∀ i → f (suc i) ≤ pmax (suc i)
  f≤pmax i = ≤-trans (m≤n⊔m (pmax i) _) (m≤m⊔n _ _)

  g≤pmax : ∀ i → g (suc i) ≤ pmax (suc i)
  g≤pmax i = m≤n⊔m _ _

  -- pmax n · x ≤ y once every f i · x and g i · x (1 ≤ i ≤ n) and x itself are ≤ y
  pmax-bound : ∀ n x y → x ≤ y → (∀ i → 1 ≤ i → i ≤ n → f i * x ≤ y) → (∀ i → 1 ≤ i → i ≤ n → g i * x ≤ y)
             → pmax n * x ≤ y
  pmax-bound zero x y hx _ _ = ≤-trans (≤-reflexive (*-identityˡ x)) hx
  pmax-bound (suc n) x y hx hf hg = ≤-trans (≤-reflexive (*-distribʳ-⊔ x (pmax n ⊔ f (suc n)) (g (suc n))))
    (⊔-lub (≤-trans (≤-reflexive (*-distribʳ-⊔ x (pmax n) (f (suc n))))
                    (⊔-lub (pmax-bound n x y hx (λ i i≥1 i≤n → hf i i≥1 (≤-trans i≤n (n≤1+n n)))
                                                (λ i i≥1 i≤n → hg i i≥1 (≤-trans i≤n (n≤1+n n))))
                           (hf (suc n) (s≤s z≤n) ≤-refl)))
           (hg (suc n) (s≤s z≤n) ≤-refl))

-- t(i)·kⁿ ≤ (k+1)ⁿ for all i ≤ n, given the window of t above a threshold, a bound M below it, and n ≥ k·M.
cover : (t : ℕ → ℕ) (k Nt M n : ℕ) → 1 ≤ k → (∀ m → Nt ≤ m → t m * k ^ m ≤ suc k ^ m)
      → (∀ i → 1 ≤ i → i < Nt → t i ≤ M) → k * M ≤ n → ∀ i → 1 ≤ i → i ≤ n → t i * k ^ n ≤ suc k ^ n
cover t k Nt M n k≥1 win low kM≤n i i≥1 i≤n with i <? Nt
... | yes i<Nt = ≤-trans (*-monoˡ-≤ (k ^ n) (low i i≥1 i<Nt)) (const-upper M k k≥1 n kM≤n)
... | no ¬ with m≤n⇒∃[o]m+o≡n i≤n
...   | o , refl = ≤-trans (≤-reflexive e₁) (≤-trans (*-mono-≤ (win i (≮⇒≥ ¬)) (^-monoˡ-≤ o (n≤1+n k))) (≤-reflexive (sym (^-distribˡ-+-* (suc k) i o))))
  where
  e₁ : t i * k ^ (i + o) ≡ (t i * k ^ i) * k ^ o
  e₁ = trans (cong (t i *_) (^-distribˡ-+-* k i o)) (sym (*-assoc (t i) _ _))

subexp-pmax : ∀ {f g} → Subexp f → Subexp g → Subexp (pmax f g)
subexp-pmax {f} {g} sf sg k k≥1 with sf k k≥1 | sg k k≥1
... | Nf , Hf | Ng , Hg =
  let N₀ = Nf ⊔ Ng
      M = pmax f g N₀
      lowf : ∀ i → 1 ≤ i → i < Nf → f i ≤ M
      lowf = λ { (suc i) _ i<Nf → ≤-trans (f≤pmax f g i) (pmax-mono f g N₀ (suc i) (≤-trans (n≤1+n _) (≤-trans i<Nf (m≤m⊔n Nf Ng)))) }
      lowg : ∀ i → 1 ≤ i → i < Ng → g i ≤ M
      lowg = λ { (suc i) _ i<Ng → ≤-trans (g≤pmax f g i) (pmax-mono f g N₀ (suc i) (≤-trans (n≤1+n _) (≤-trans i<Ng (m≤n⊔m Nf Ng)))) }
  in suc (N₀ ⊔ k * M) , λ where
  zero ()
  (suc j) Np≤n →
    let n = suc j
        kM≤n = ≤-trans (≤-trans (m≤n⊔m N₀ _) (n≤1+n _)) Np≤n
        Nf≤n = ≤-trans (≤-trans (m≤m⊔n Nf Ng) (≤-trans (m≤m⊔n N₀ _) (n≤1+n _))) Np≤n
    in pmax-bound f g n (k ^ n) (suc k ^ n) (^-monoˡ-≤ n (n≤1+n k))
         (cover f k Nf M n k≥1 (λ m Nf≤m → proj₁ (Hf m Nf≤m)) lowf kM≤n)
         (cover g k Ng M n k≥1 (λ m Ng≤m → proj₁ (Hg m Ng≤m)) lowg kM≤n)
     , ≤-trans (proj₂ (Hf n Nf≤n)) (*-monoˡ-≤ (suc k ^ n) (f≤pmax f g j))
