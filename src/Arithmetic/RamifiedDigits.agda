{-# OPTIONS --safe --without-K #-}
-- The interpolation node t(l) = π Σᵢ lᵢπⁱ as a function of the natural number l, where lᵢ are the base-p digits of l.
--   * `integer-digits`: the n lowest digits of l < pⁿ evaluate to l at p;
--   * `node-digits`: every n with l < pⁿ gives the same node, since leading zero digits contribute nothing;
--   * `natural-node-distance`: weight (t(l) − t(m)) = 1 + vₚ(l − m) in units of w/b, for all natural numbers l and m.
-- Source: OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, node differences preceding eq:L-nodes.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9612-L9628
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _/_; s≤s; z≤n)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedDigits (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m%n<n)
open import Data.Digit using (fromDigits)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base as V using (Vec; init; last; replicate; zipWith)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import NumberTheory.Valuation q using (p)
open import NumberTheory.IntegerValuation q using (v∞)
open import Arithmetic.RamifiedWeight q prime k using (b; up; weight; step)
open import Arithmetic.RamifiedNodes q prime k using (Digits)
open import Arithmetic.RamifiedNodeDistance q prime k using (integer; evaluate; node; node-distance)
open import Arithmetic.BaseDigits p using (digits; digits-value; quotient-bound; self-bound)

integer-fromDigits : ∀ ds → integer ds ≡ + fromDigits ds
integer-fromDigits [] = refl
integer-fromDigits (d ∷ ds) = cong (λ z → + toℕ d + z)
  (trans (cong (+ p *_) (integer-fromDigits ds))
  (trans (sym (Z.pos-* p (fromDigits ds))) (cong +_ (N.*-comm p (fromDigits ds)))))

integer-digits : ∀ n l → l < p ^ n → integer (digits n l) ≡ + l
integer-digits n l lt = trans (integer-fromDigits (digits n l)) (cong +_ (digits-value n l lt))

------------------------------------------------------------------------
-- Leading zeros.

private
  init-zeros : ∀ n → init (replicate (suc n) 0ℤ) ≡ replicate n 0ℤ
  init-zeros zero = refl
  init-zeros (suc n) = cong (0ℤ V.∷_) (init-zeros n)

  last-zeros : ∀ n → last (replicate (suc n) 0ℤ) ≡ 0ℤ
  last-zeros zero = refl
  last-zeros (suc n) = last-zeros n

  step-zeros : step 0ℤ (replicate b 0ℤ) ≡ replicate b 0ℤ
  step-zeros = cong₂ V._∷_
    (trans (cong (λ z → 0ℤ + + p * z) (last-zeros k)) (trans (Z.+-identityˡ (+ p * 0ℤ)) (Z.*-zeroʳ (+ p))))
    (init-zeros k)

  evaluate-zero : ∀ n → evaluate (digits n 0) ≡ replicate b 0ℤ
  evaluate-zero zero = refl
  evaluate-zero (suc n) = trans
    (cong₂ (λ d v → step (+ d) v) (toℕ-fromℕ< (m%n<n 0 p)) (evaluate-zero n)) step-zeros

evaluate-padding : ∀ n m l → l < p ^ n → l < p ^ m → evaluate (digits n l) ≡ evaluate (digits m l)
evaluate-padding zero m zero _ _ = sym (evaluate-zero m)
evaluate-padding zero m (suc l) (s≤s ()) _
evaluate-padding (suc n) zero zero _ _ = evaluate-zero (suc n)
evaluate-padding (suc n) zero (suc l) _ (s≤s ())
evaluate-padding (suc n) (suc m) l ln lm = cong (step (+ toℕ (fromℕ< (m%n<n l p))))
  (evaluate-padding n m (l / p) (quotient-bound n l ln) (quotient-bound m l lm))

------------------------------------------------------------------------
-- Nodes of natural numbers.

private
  covered : ∀ l → l < p ^ l
  covered = self-bound (s≤s (s≤s z≤n))

-- l digits suffice for l, because l < pˡ.
natural-node : ℕ → Vec ℤ b
natural-node l = node (digits l l)

node-digits : ∀ n l → l < p ^ n → node (digits n l) ≡ natural-node l
node-digits n l lt = cong (step 0ℤ) (evaluate-padding n l l lt (covered l))

private
  pairs : ℕ → ℕ → ℕ → Digits
  pairs zero l m = []
  pairs (suc n) l m = (fromℕ< (m%n<n l p) , fromℕ< (m%n<n m p)) ∷ pairs n (l / p) (m / p)

  pairs₁ : ∀ n l m → map proj₁ (pairs n l m) ≡ digits n l
  pairs₁ zero l m = refl
  pairs₁ (suc n) l m = cong (fromℕ< (m%n<n l p) ∷_) (pairs₁ n (l / p) (m / p))

  pairs₂ : ∀ n l m → map proj₂ (pairs n l m) ≡ digits n m
  pairs₂ zero l m = refl
  pairs₂ (suc n) l m = cong (fromℕ< (m%n<n m p) ∷_) (pairs₂ n (l / p) (m / p))

digit-node-distance : ∀ n l m → l < p ^ n → m < p ^ n →
  weight (zipWith _-_ (node (digits n l)) (node (digits n m))) ≡ up (v∞ (+ l - + m))
digit-node-distance n l m ln mn = trans
  (subst₂ (λ xs ys → weight (zipWith _-_ (node xs) (node ys)) ≡ up (v∞ (integer xs - integer ys)))
    (pairs₁ n l m) (pairs₂ n l m) (node-distance (pairs n l m)))
  (cong₂ (λ x y → up (v∞ (x - y))) (integer-digits n l ln) (integer-digits n m mn))

natural-node-distance : ∀ l m →
  weight (zipWith _-_ (natural-node l) (natural-node m)) ≡ up (v∞ (+ l - + m))
natural-node-distance l m = trans
  (sym (cong₂ (λ x y → weight (zipWith _-_ x y)) (node-digits n l ln) (node-digits n m mn)))
  (digit-node-distance n l m ln mn)
  where
  n = l ℕ.+ m
  ln : l < p ^ n
  ln = N.<-≤-trans (covered l) (N.^-monoʳ-≤ p (N.m≤m+n l m))
  mn : m < p ^ n
  mn = N.<-≤-trans (covered m) (N.^-monoʳ-≤ p (N.m≤n+m m l))
