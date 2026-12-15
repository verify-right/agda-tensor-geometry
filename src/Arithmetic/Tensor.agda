{-# OPTIONS --safe --without-K #-}
-- Profiles of tensor products of diagonal matrices: diag(π^a) ⊗ diag(π^b) = diag(π^(aᵢ+bⱼ)).
--
-- The generator count satisfies the convolution law
--     C_{a⊗b}(k) = Σ_{x∈a} C_b(k − x) = Σ_{y∈b} C_a(k − y)       (`cum-⊗`, `cum-⊗ˢ`),
-- because aᵢ + bⱼ < k ⇔ bⱼ < k − aᵢ ⇔ aᵢ < k − bⱼ. Domination is therefore preserved by ⊗
-- with multiplicative cost (`⊴-⊗`).
module Arithmetic.Tensor where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _*_; _≤_)
open import Data.Nat.Properties using (+-comm; ≤-trans; ≤-reflexive; +-mono-≤; *-monoʳ-≤; *-distribˡ-+; *-assoc; *-comm; *-monoˡ-≤; 0∸n≡0)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.Profile using (ind; cum; cum-++)
open import Arithmetic.Domination using (_⊴[_]_; ⊴-trans)

-- Σ over a list.
sumL : (ℕ → ℕ) → List ℕ → ℕ
sumL f [] = 0
sumL f (x ∷ xs) = f x + sumL f xs

_⊗_ : List ℕ → List ℕ → List ℕ
a ⊗ b = concatMap (λ x → map (x +_) b) a

ind-sub : ∀ x y k → ind y (k ∸ x) ≡ ind (x + y) k
ind-sub zero y k = refl
ind-sub (suc x) y zero = z y
  where z : ∀ y → ind y 0 ≡ ind (suc x + y) 0
        z zero = refl
        z (suc y) = refl
ind-sub (suc x) y (suc k) = ind-sub x y k

cum-shift : ∀ x b k → cum (map (x +_) b) k ≡ cum b (k ∸ x)
cum-shift x [] k = refl
cum-shift x (y ∷ b) k = cong₂ _+_ (sym (ind-sub x y k)) (cum-shift x b k)

cum-⊗ : ∀ a b k → cum (a ⊗ b) k ≡ sumL (λ x → cum b (k ∸ x)) a
cum-⊗ [] b k = refl
cum-⊗ (x ∷ a) b k = trans (cum-++ (map (x +_) b) (a ⊗ b) k) (cong₂ _+_ (cum-shift x b k) (cum-⊗ a b k))

-- Symmetric form, by exchanging the two sums.
sumL-swap : ∀ (g : ℕ → ℕ → ℕ) a b → sumL (λ x → sumL (g x) b) a ≡ sumL (λ y → sumL (λ x → g x y) a) b
sumL-swap g [] b = sym (zeros b)
  where zeros : ∀ b → sumL (λ y → 0) b ≡ 0
        zeros [] = refl
        zeros (y ∷ b) = zeros b
sumL-swap g (x ∷ a) b = trans (cong (sumL (g x) b +_) (sumL-swap g a b)) (sym (sumL-+ (g x) (λ y → sumL (λ x′ → g x′ y) a) b))
  where
  sumL-+ : ∀ (f h : ℕ → ℕ) b → sumL (λ y → f y + h y) b ≡ sumL f b + sumL h b
  sumL-+ f h [] = refl
  sumL-+ f h (y ∷ b) = trans (cong ((f y + h y) +_) (sumL-+ f h b)) (rearr (f y) (h y) (sumL f b) (sumL h b))
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    open +-*-Solver
    rearr : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
    rearr = solve 4 (λ p q r s → (p :+ q) :+ (r :+ s) := (p :+ r) :+ (q :+ s)) refl

private
  cum-sumL : ∀ b k → cum b k ≡ sumL (λ y → ind y k) b
  cum-sumL [] k = refl
  cum-sumL (y ∷ b) k = cong (ind y k +_) (cum-sumL b k)

cum-⊗ˢ : ∀ a b k → cum (a ⊗ b) k ≡ sumL (λ y → cum a (k ∸ y)) b
cum-⊗ˢ a b k = trans (cum-⊗ a b k)
  (trans (sumL-cong a (λ x → trans (cum-sumL b (k ∸ x)) (sumL-cong b (λ y → ind-sub x y k))))
    (trans (sumL-swap (λ x y → ind (x + y) k) a b)
      (sumL-cong b (λ y → trans (sumL-cong a (λ x → trans (cong (λ t → ind t k) (+-comm x y)) (sym (ind-sub y x k)))) (sym (cum-sumL a (k ∸ y)))))))
  where
  sumL-cong : ∀ {f g : ℕ → ℕ} xs → (∀ x → f x ≡ g x) → sumL f xs ≡ sumL g xs
  sumL-cong [] e = refl
  sumL-cong (x ∷ xs) e = cong₂ _+_ (e x) (sumL-cong xs e)

private
  sumL-mono : ∀ {f g : ℕ → ℕ} xs → (∀ x → f x ≤ g x) → sumL f xs ≤ sumL g xs
  sumL-mono [] e = Data.Nat.Properties.≤-refl
  sumL-mono (x ∷ xs) e = +-mono-≤ (e x) (sumL-mono xs e)

  sumL-scale : ∀ r (f : ℕ → ℕ) xs → sumL (λ x → r * f x) xs ≡ r * sumL f xs
  sumL-scale r f [] = sym (Data.Nat.Properties.*-zeroʳ r)
  sumL-scale r f (x ∷ xs) = trans (cong (r * f x +_) (sumL-scale r f xs)) (sym (*-distribˡ-+ r (f x) _))

-- Domination is preserved by tensor products, with multiplicative cost.
⊴-⊗ : ∀ {a a′ b b′ r s} → a ⊴[ r ] a′ → b ⊴[ s ] b′ → (a ⊗ b) ⊴[ r * s ] (a′ ⊗ b′)
⊴-⊗ {a} {a′} {b} {b′} {r} {s} h g k =
  ≤-trans (≤-reflexive (cum-⊗ˢ a b k))
    (≤-trans (sumL-mono b (λ y → h (k ∸ y)))
      (≤-trans (≤-reflexive (sumL-scale r (λ y → cum a′ (k ∸ y)) b))
        (≤-trans (*-monoʳ-≤ r (≤-reflexive (sym (cum-⊗ˢ a′ b k))))
          (≤-trans (*-monoʳ-≤ r (≤-trans (≤-reflexive (cum-⊗ a′ b k))
              (≤-trans (sumL-mono a′ (λ x → g (k ∸ x)))
                (≤-trans (≤-reflexive (sumL-scale s (λ x → cum b′ (k ∸ x)) a′))
                  (*-monoʳ-≤ s (≤-reflexive (sym (cum-⊗ a′ b′ k))))))))
            (≤-reflexive (sym (*-assoc r s _)))))))

-- Example: diag(1,π) ⊗ diag(1,π²) has exponents [0,2,1,3].
private
  example : (0 ∷ 1 ∷ []) ⊗ (0 ∷ 2 ∷ []) ≡ 0 ∷ 2 ∷ 1 ∷ 3 ∷ []
  example = refl
