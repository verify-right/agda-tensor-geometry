{-# OPTIONS --safe --without-K #-}
-- Strassen's asymptotic comparison is compatible with sums: a ≲ᵃ b and a′ ≲ᵃ b′ give a + a′ ≲ᵃ b + b′.
-- Let aⁱ ≲ f(i)·bⁱ and a′ⁱ ≲ g(i)·b′ⁱ (i ≥ 1), H = pmax f g (Algebra.SubexponentialMax), a nondecreasing
-- subexponential bound for f and g with H ≥ 1.  For i ≤ n, aⁱ ≲ H(n)·bⁱ and a′ⁱ ≲ H(n)·b′ⁱ, so each term
-- of the multinomial expansion (Algebra.MultinomialTheorem) of (a + a′)ⁿ is ≲ H(n)²·(the matching term of
-- (b + b′)ⁿ).  Summing gives (a + a′)ⁿ ≲ H(n)²·(b + b′)ⁿ, and H² is subexponential (subexp-mul).
-- The witness is a running maximum instead of F(n) = max_i f(i)·g(n−i) because max_i f(i)·g(n−i) ≤ H(n)².
-- Source: Strassen 1988, "The asymptotic spectrum of tensors", §2.
module Algebra.AsymptoticSum where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Algebra.AsymptoticComparison using (AsymptoticLe; natCast-*)
open import Algebra.SubexponentialSequence using (Subexp; subexp-mul)
open import Algebra.SubexponentialMax using (pmax; pmax-pos; pmax-mono; f≤pmax; g≤pmax; subexp-pmax)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Preorder)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Arithmetic.Multinomial as M

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R renaming (zero to *-zero)
  open IsStrassenPreorder S
  open import Algebra.MultinomialTheorem R using (lsum; ι; mon; comps; comps-sum; term; multinomial-theorem; lsum-map-*; swap3)
  open import Algebra.Properties.Semiring.Exp semiring using (_^_)
  open import Algebra.Solver.CommutativeMonoid *-commutativeMonoid using (solve; _⊕_; id; _⊜_)
  private
    nat = natCast R
    preorder : Preorder c ℓ ℓ′
    preorder = record { isPreorder = isPreorder }

  ^≈pow : ∀ x n → (x ^ n) ≈ pow R x n
  ^≈pow x zero = refl
  ^≈pow x (suc n) = *-cong refl (^≈pow x n)

  lsum-mono : ∀ {A : Set} {u v : A → Carrier} {xs} → All (λ x → u x ≲ v x) xs → lsum (map u xs) ≲ lsum (map v xs)
  lsum-mono [] = ≲-refl
  lsum-mono (p ∷ ps) = add-mono p (lsum-mono ps)

  -- 1 ≤ h gives 1 ≲ ⟨h⟩
  one≲nat : ∀ h → 1 ℕ.≤ h → 1# ≲ nat h
  one≲nat h h≥1 = ≲-trans (≲-reflexive (sym (+-identityʳ 1#))) (natCast-monotone h≥1)

  -- aⁱ ≲ ⟨H(n)⟩·bⁱ for i ≤ n, from the hypothesis for t ≤ pmax
  pw : ∀ {x y} (t : ℕ → ℕ) (T : ℕ → ℕ) → (∀ i → 1 ℕ.≤ i → t i ℕ.≤ T i) → (∀ i → 1 ℕ.≤ i → pow R x i ≲ (nat (t i) * pow R y i))
     → (∀ n → 1 ℕ.≤ T n) → (∀ i n → i ℕ.≤ n → T i ℕ.≤ T n)
     → ∀ n i → i ℕ.≤ n → pow R x i ≲ (nat (T n) * pow R y i)
  pw t T t≤T h T≥1 Tmono n zero _ = ≲-trans (≲-reflexive (sym (*-identityˡ 1#)))
    (≲-trans (mul-mono (one≲nat (T n) (T≥1 n)) ≲-refl) ≲-refl)
  pw t T t≤T h T≥1 Tmono n (suc i) i≤n =
    ≲-trans (h (suc i) (s≤s z≤n)) (mul-mono (natCast-monotone (NP.≤-trans (t≤T (suc i) (s≤s z≤n)) (Tmono (suc i) n i≤n))) ≲-refl)

  module _ {a b a′ b′} (f g : ℕ → ℕ)
           (hf : ∀ i → 1 ℕ.≤ i → pow R a i ≲ (nat (f i) * pow R b i))
           (hg : ∀ i → 1 ℕ.≤ i → pow R a′ i ≲ (nat (g i) * pow R b′ i)) (n : ℕ) where
    private
      P = pmax f g
      X = nat (P n)
      one≲X : 1# ≲ X
      one≲X = one≲nat (P n) (pmax-pos f g n)
      f≤P : ∀ i → 1 ℕ.≤ i → f i ℕ.≤ P i
      f≤P (suc i) _ = f≤pmax f g i
      g≤P : ∀ i → 1 ℕ.≤ i → g i ℕ.≤ P i
      g≤P (suc i) _ = g≤pmax f g i
      pwA = pw {a} {b} f P f≤P hf (pmax-pos f g) (λ i m → pmax-mono f g m i) n
      pwA′ = pw {a′} {b′} g P g≤P hg (pmax-pos f g) (λ i m → pmax-mono f g m i) n

      -- X·y ≲ X²·y
      sq : ∀ y → (X * y) ≲ ((X * X) * y)
      sq y = ≲-trans (≲-reflexive (*-cong (sym (*-identityʳ X)) refl)) (mul-mono (mul-mono ≲-refl one≲X) ≲-refl)

      mon-bound : ∀ cs → M.sum cs ≡ n → mon (a ∷ a′ ∷ []) cs ≲ ((X * X) * mon (b ∷ b′ ∷ []) cs)
      mon-bound [] _ = ≲-trans (≲-reflexive (sym (*-identityˡ 1#)))
        (≲-trans (mul-mono one≲X one≲X) (≲-reflexive (sym (*-identityʳ (X * X)))))
      mon-bound (i ∷ []) sc = ≲-trans (≲-reflexive (trans (*-cong (^≈pow a i) refl) (*-identityʳ _)))
        (≲-trans (pwA i (≡.subst (i ℕ.≤_) sc (NP.m≤m+n i 0)))
        (≲-trans (sq _) (≲-reflexive (*-cong refl (sym (trans (*-cong (^≈pow b i) refl) (*-identityʳ _)))))))
      mon-bound (i ∷ j ∷ rest) sc =
        ≲-trans (≲-reflexive (*-cong (^≈pow a i) (*-cong (^≈pow a′ j) refl)))
        (≲-trans (mul-mono (pwA i i≤n) (mul-mono (pwA′ j j≤n) ≲-refl))
        (≲-reflexive (trans (solve 3 (λ x u v → (x ⊕ u) ⊕ ((x ⊕ v) ⊕ id) ⊜ (x ⊕ x) ⊕ (u ⊕ (v ⊕ id))) refl X (pow R b i) (pow R b′ j))
                            (*-cong refl (sym (*-cong (^≈pow b i) (*-cong (^≈pow b′ j) refl)))))))
        where
        i≤n : i ℕ.≤ n
        i≤n = ≡.subst (i ℕ.≤_) sc (NP.m≤m+n i _)
        j≤n : j ℕ.≤ n
        j≤n = ≡.subst (j ℕ.≤_) sc (NP.≤-trans (NP.m≤m+n j (M.sum rest)) (NP.m≤n+m _ i))

      term-bound : ∀ cs → M.sum cs ≡ n → term (a ∷ a′ ∷ []) cs ≲ ((X * X) * term (b ∷ b′ ∷ []) cs)
      term-bound cs sc = ≲-trans (mul-mono ≲-refl (mon-bound cs sc)) (≲-reflexive (swap3 _ _ _))

    -- (a + a′)ⁿ ≲ ⟨P(n)⟩²·(b + b′)ⁿ
    sum-bound : pow R (a + a′) n ≲ ((nat (P n ℕ.* P n)) * pow R (b + b′) n)
    sum-bound =
      ≲-trans (pow-mono n (≲-reflexive (sym (+-cong refl (+-identityʳ a′)))))
      (≲-trans (≲-reflexive (trans (sym (^≈pow _ n)) (multinomial-theorem (a ∷ a′ ∷ []) n)))
      (≲-trans (lsum-mono (All.map (λ {cs} sc → term-bound cs sc) (comps-sum 2 n)))
      (≲-trans (≲-reflexive (sym (lsum-map-* (X * X) (term (b ∷ b′ ∷ [])) (comps 2 n))))
      (≲-trans (mul-mono ≲-refl (≲-reflexive (trans (sym (multinomial-theorem (b ∷ b′ ∷ []) n)) (^≈pow _ n))))
      (≲-trans (mul-mono ≲-refl (pow-mono n (≲-reflexive (+-cong refl (+-identityʳ b′)))))
               (≲-reflexive (*-cong (sym (natCast-* R (P n) (P n))) refl)))))))

  asymptotic-add : ∀ {a b a′ b′} → AsymptoticLe R isPreorder mul-mono a b → AsymptoticLe R isPreorder mul-mono a′ b′
                 → AsymptoticLe R isPreorder mul-mono (a + a′) (b + b′)
  asymptotic-add (f , sf , hf) (g , sg , hg) =
    (λ n → pmax f g n ℕ.* pmax f g n) , subexp-mul {pmax f g} {pmax f g} (subexp-pmax sf sg) (subexp-pmax sf sg) ,
    λ n _ → sum-bound f g hf hg n
