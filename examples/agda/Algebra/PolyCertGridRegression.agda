{-# OPTIONS --safe --without-K #-}
module Algebra.PolyCertGridRegression where

open import Algebra.PolyCertSearch using (Point; point)
open import Algebra.PolyCertInterval
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _∸_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
open import Data.Empty using (⊥; ⊥-elim)

X Y U : Expr (Fin 2)
X = var zero
Y = var (suc zero)
U = (X ⊞ lit 1) ⊠ (Y ⊞ lit 1)

private
  lhs rhs : ℕ → ℕ
  lhs b = 4 * (b * b * 5)
  rhs b = 4 * (b * 1 * (b * 1) * 9) + b * 1 * (b * 1) * 1
  total prod : ℕ → ℕ → ℕ → ℕ
  total b x y = 4 * (1 * (b * x + b * y))
  prod b x y = 4 * (1 * ((1 * x + b * 1) * (1 * y + b * 1)))

  expand : ∀ b s t → 4 * (1 * ((1 * (b + s) + b * 1) * (1 * (b + t) + b * 1))) ≡ 2 * (4 * (1 * (b * (b + s) + b * (b + t)))) + 4 * (s * t)
  expand = solve-∀

  lower : ∀ b x y → b ≤ x → b ≤ y → 2 * total b x y ≤ prod b x y
  lower b x y bx by = subst (λ u → 2 * total b u y ≤ prod b u y) (N.m+[n∸m]≡n bx)
    (subst (λ v → 2 * total b (b + (x ∸ b)) v ≤ prod b (b + (x ∸ b)) v)
      (N.m+[n∸m]≡n by) (subst (2 * total b (b + (x ∸ b)) (b + (y ∸ b)) ≤_) (sym (expand b (x ∸ b) (y ∸ b))) (N.m≤m+n _ (4 * ((x ∸ b) * (y ∸ b))))))

  gap : ∀ b → 4 * (b * 1 * (b * 1) * 9) + b * 1 * (b * 1) * 1 + 2 * (1 * (b * b)) + b * b ≡ 2 * (4 * (b * b * 5))
  gap = solve-∀

  absurd : ∀ b → 1 ≤ b → 2 * lhs b ≤ rhs b + 2 * (1 * (b * b)) → ⊥
  absurd b bp le = N.1+n≰n (N.≤-trans (N.+-mono-≤ (N.*-mono-≤ bp bp) N.≤-refl)
    (subst (_≤ rhs b + 2 * (1 * (b * b))) (N.+-comm (rhs b + 2 * (1 * (b * b))) (b * b)) (subst (_≤ rhs b + 2 * (1 * (b * b))) (sym (gap b)) le)))

-- Even allowing 1/4 error on each row gives U ≥ 9.5 and U ≤ 9.25.
exclude : ∀ {M} → Point 4 M ((lit 9 , U) ∷ (X ⊞ Y , lit 5) ∷ []) → ⊥
exclude (point b bp _ (x ∷ y ∷ []) lo _ (test ∷ hyp ∷ [])) =
  absurd b bp (N.≤-trans (N.*-monoʳ-≤ 2 hyp)
    (subst (_≤ rhs b + 2 * (1 * (b * b))) (sym (N.*-distribˡ-+ 2 (total b x y) (1 * (b * b))))
      (N.+-mono-≤ (N.≤-trans (lower b x y (lo zero) (lo (suc zero))) test) N.≤-refl)))

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.PolyCertAlternative using (alternative)
open import Data.Sum.Base using ([_,_])
open import Relation.Binary.Core using (Rel)

module _ {c ℓ r} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) r}
         (S : IsStrassenPreorder R _≲_) (a : Fin 2 → CommutativeSemiring.Carrier R) where
  open CommutativeSemiring R hiding (zero) renaming (_+_ to _⊕_; _*_ to _⊗_; sym to rev)
  open IsStrassenPreorder S
  private
    n = natCast R
    f = λ i → a i ⊕ n 1

  nine : (∀ x → 0# ≲ x) → ∀ M → 1 ≤ M → (∀ i → 1# ≲ a i) →
    (∀ i → a i ≲ n M) → n 5 ≲ (a zero ⊕ a (suc zero)) →
    Σ Carrier λ k → (1# ≲ k) × ((n 9 ⊗ k) ≲ ((f zero ⊗ f (suc zero)) ⊗ k))
  nine least M mp lo hi rule =
    [ (λ p → ⊥-elim (exclude {M} p)) , (λ w → w) ]
      (alternative R S a least 4 M (s≤s z≤n) mp lo hi
        ((X ⊞ Y , lit 5) ∷ []) (rule ∷ []) U (lit 9)
        (≲-trans (≲-reflexive (rev (*-identityʳ 1#))) (mul-mono (pos zero) (pos (suc zero)))))
    where
    pos : ∀ i → 1# ≲ f i
    pos i = ≲-trans (≲-reflexive (rev (+-identityʳ 1#))) (add-mono (lo i) (least (n 1)))
