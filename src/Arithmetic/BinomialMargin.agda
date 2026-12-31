{-# OPTIONS --safe --without-K #-}
-- A rational x cannot satisfy both
--   x^k ≤ 2^k B + 1/2   and   2(2+x)^n ≤ (x²)^n + 1/2
-- when k = 4nj and B < 2^j. The proof uses x = t/b throughout.
module Arithmetic.BinomialMargin where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _^_; _≤_; _<_; s≤s; z≤n; >-nonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)

private
  -- Cancel the common denominator A = b^n. Here S = (2b+t)^n,
  -- X = (t²)^n. Spend the error term using A ≤ S.
  cancel : ∀ A S X → 1 ≤ A → A ≤ S →
    2 * ((A * A) * (2 * S)) ≤ 2 * ((1 * A) * X) + (1 * A) * (A * A) →
    3 * (A * S) ≤ 2 * X
  cancel A S X p le h = +-cancelˡ-≤ (A * S) _ _ (*-cancelˡ-≤ A {{>-nonZero p}}
    (≤-trans (≤-reflexive (lhs A S)) (≤-trans h
      (≤-trans (+-monoʳ-≤ _ (*-monoʳ-≤ (1 * A) (*-monoʳ-≤ A le))) (≤-reflexive (rhs A S X))))))
    where
    lhs : ∀ a s → a * (a * s + 3 * (a * s)) ≡ 2 * ((a * a) * (2 * s))
    lhs = solve-∀
    rhs : ∀ a s x → 2 * ((1 * a) * x) + (1 * a) * (a * s) ≡ a * (a * s + 2 * x)
    rhs = solve-∀

  small : ∀ b t → t ≤ 2 * b → t * t ≤ b * (2 * b + t)
  small b t le = ≤-trans (*-monoˡ-≤ t le)
    (≤-trans (≤-reflexive (split b t)) (*-monoʳ-≤ b (+-monoˡ-≤ t le)))
    where
    split : ∀ b t → 2 * b * t ≡ b * (t + t)
    split = solve-∀

  -- On x ≤ 2 the query already contradicts (x²)^n ≤ (2+x)^n.
  -- Otherwise 2+x ≥ 4, so (x/2)^(2n) ≥ 3/2.
  ratio : ∀ b t n → 1 ≤ b →
    3 * ((b * (2 * b + t)) ^ n) ≤ 2 * ((t * t) ^ n) →
    3 * (((2 * b) * (2 * b)) ^ n) ≤ 2 * ((t * t) ^ n)
  ratio b t n p h with ≤-total t (2 * b)
  ... | inj₂ le = ≤-trans (*-monoʳ-≤ 3 (^-monoˡ-≤ n
      (≤-trans (≤-reflexive (split b)) (*-monoʳ-≤ b (+-monoʳ-≤ (2 * b) le))))) h
    where
    split : ∀ b → (2 * b) * (2 * b) ≡ b * (2 * b + 2 * b)
    split = solve-∀
  ... | inj₁ le = ⊥-elim (≤⇒≯
      (≤-trans h (*-monoʳ-≤ 2 (^-monoˡ-≤ n (small b t le))))
      (*-monoˡ-< (z ^ n) {{>-nonZero (m^n>0 z {{>-nonZero zp}} n)}} {2} {3} ≤-refl))
    where
    z = b * (2 * b + t)
    zp : 1 ≤ z
    zp = *-mono-≤ p (≤-trans p (≤-trans (m≤n*m b 2) (m≤m+n (2 * b) t)))

  square : ∀ y x → 3 * y ≤ 2 * x → 2 * (y * y) ≤ x * x
  square y x h = *-cancelˡ-≤ 4
    (≤-trans (≤-reflexive (lhs y))
    (≤-trans (*-monoˡ-≤ (y * y) (n≤1+n 8))
    (≤-trans (≤-reflexive (middle y))
    (≤-trans (*-mono-≤ h h) (≤-reflexive (rhs x))))))
    where
    lhs : ∀ a → 4 * (2 * (a * a)) ≡ 8 * (a * a)
    lhs = solve-∀
    middle : ∀ a → 9 * (a * a) ≡ 3 * a * (3 * a)
    middle = solve-∀
    rhs : ∀ a → 2 * a * (2 * a) ≡ 4 * (a * a)
    rhs = solve-∀

  twice : ∀ x → x * x ≡ x ^ 2
  twice x = cong (x *_) (sym (*-identityʳ x))

  flatten : ∀ x n j → ((x * x) ^ n * (x * x) ^ n) ^ j ≡ x ^ (2 * (n * (2 * j)))
  flatten x n j = trans (cong (_^ j) (twice ((x * x) ^ n)))
    (trans (^-*-assoc ((x * x) ^ n) 2 j)
    (trans (^-*-assoc (x * x) n (2 * j))
    (trans (cong (_^ (n * (2 * j))) (twice x)) (^-*-assoc x 2 (n * (2 * j))))))

  amplify : ∀ y x n j → 3 * ((y * y) ^ n) ≤ 2 * ((x * x) ^ n) →
    2 ^ j * y ^ (2 * (n * (2 * j))) ≤ x ^ (2 * (n * (2 * j)))
  amplify y x n j h = subst₂ _≤_ (trans (^-distribʳ-* j 2 (Y * Y))
    (cong (2 ^ j *_) (flatten y n j))) (flatten x n j)
    (^-monoˡ-≤ j (square Y X h))
    where
    Y = (y * y) ^ n
    X = (x * x) ^ n

  -- The tolerated half-unit is strictly smaller than 2^k.
  cap : ∀ b t k j B → 1 ≤ b → B < 2 ^ j →
    2 * (1 * t ^ k) ≤ 2 * (b ^ k * (2 ^ k * B)) + b ^ k * 1 →
    t ^ k < 2 ^ j * (2 * b) ^ k
  cap b t k j B p le h = *-cancelˡ-< 2 _ _
    (≤-<-trans (≤-trans (≤-reflexive (cong (2 *_) (sym (*-identityˡ (t ^ k))))) h)
    (<-≤-trans (+-mono-≤-< ≤-refl pad)
    (≤-trans (≤-reflexive (sum (b ^ k) (2 ^ k) B))
    (≤-trans (*-monoʳ-≤ 2 (*-monoˡ-≤ (2 ^ k * b ^ k) le))
      (≤-reflexive (cong (λ u → 2 * (2 ^ j * u)) (sym (^-distribʳ-* k 2 b))))))))
    where
    pad : b ^ k * 1 < 2 * (b ^ k * 2 ^ k)
    pad = ≤-<-trans (≤-reflexive (*-identityʳ (b ^ k)))
      (≤-<-trans (m≤m*n (b ^ k) (2 ^ k) {{>-nonZero (m^n>0 2 k)}})
        (≤-<-trans (≤-reflexive (sym (*-identityˡ (b ^ k * 2 ^ k))))
          (*-monoˡ-< (b ^ k * 2 ^ k)
            {{>-nonZero (*-mono-≤ (m^n>0 b {{>-nonZero p}} k) (m^n>0 2 k))}} {1} {2} ≤-refl)))
    sum : ∀ a r B → 2 * (a * (r * B)) + 2 * (a * r) ≡ 2 * (suc B * (r * a))
    sum = solve-∀

exclude : ∀ b t n j B → let k = 2 * (n * (2 * j)) in
  1 ≤ b → B < 2 ^ j →
  2 * (1 * t ^ k) ≤ 2 * (b ^ k * (2 ^ k * B)) + b ^ k * 1 →
  2 * ((b * b) ^ n * (2 * ((2 * b + t) ^ n))) ≤
    2 * ((1 * b ^ n) * ((t * t) ^ n)) + (1 * b ^ n) * ((b * b) ^ n) → ⊥
exclude b t n j B p le h q = <⇒≱ (cap b t (2 * (n * (2 * j))) j B p le h)
  (amplify (2 * b) t n j (ratio b t n p (≤-trans
    (≤-reflexive (cong (3 *_) (^-distribʳ-* n b (2 * b + t)))) lower)))
  where
  lower = cancel (b ^ n) ((2 * b + t) ^ n) ((t * t) ^ n)
    (m^n>0 b {{>-nonZero p}} n) (^-monoˡ-≤ n (≤-trans (m≤n*m b 2) (m≤m+n (2 * b) t)))
    (subst₂ _≤_ (cong (λ d → 2 * (d * (2 * ((2 * b + t) ^ n)))) (^-distribʳ-* n b b))
      (cong (λ d → 2 * ((1 * b ^ n) * ((t * t) ^ n)) + (1 * b ^ n) * d)
        (^-distribʳ-* n b b)) q)
