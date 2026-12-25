{-# OPTIONS --safe --without-K #-}
-- Lemma B of the C2 plan (fermionic-state-count-C2-reviewed.md §5), arithmetic part over ℕ.
--
-- Notation: j ≥ 1, g = 16j² (= k², k = 4j), h = g² = 256 j⁴ = k⁴, m = m'+1,
-- W = m·h + (m−1)·g, and the tilt p with  p ≤ h ≤ p + 4g  (x ≥ 1 − 4/k²).
-- Inputs: the Chernoff bound  cnt · p^W · (h^(n²))^m ≤ h^W · Z^m  and the window bound
-- 3 · Z · h^L ≤ 4 · (p^L · h^(n²)) · Dd  with  L + 53312 j³ = h  (L = h − 833 k³).
-- Output:  cnt ≤ (2^(53312 j + 18) · Dd)^m.  Since 53312 j + 16 ≤ 15000 k = 60000 j this is
-- below the report's (2^(15000 k + 2) · Dd)^m.
module Arithmetic.LemmaBNat where

open import Arithmetic.BlockProduct using (ratio-block)
open import Arithmetic.TiltCombine using (combine)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

-- g² ≤ p + 4g and g ≥ 8 give  g²·g ≤ p·(g+8)  and  0 < p.
ratio-pre : ∀ g p → 8 ≤ g → g * g ≤ p + 4 * g → (g * g * g ≤ p * (g + 8)) × (0 < p)
ratio-pre g p 8≤g h1 = main , pos p half
  where
  0<g : 0 < g
  0<g = <-≤-trans (s≤s z≤n) 8≤g
  e1 : ∀ g p → 8 * (p + 4 * g) ≡ 8 * p + 32 * g
  e1 = solve-∀
  e2 : ∀ g → 4 * g * g ≡ 4 * (g * g)
  e2 = solve-∀
  e3 : ∀ g → 32 * g ≡ 4 * g * 8
  e3 = solve-∀
  e4 : ∀ g → 8 * (g * g) ≡ 4 * (g * g) + 4 * (g * g)
  e4 = solve-∀
  32g≤ : 32 * g ≤ 4 * (g * g)
  32g≤ = ≤-trans (≤-reflexive (e3 g)) (≤-trans (*-monoʳ-≤ (4 * g) 8≤g) (≤-reflexive (e2 g)))
  half : 4 * (g * g) ≤ 8 * p
  half = +-cancelʳ-≤ (4 * (g * g)) (4 * (g * g)) (8 * p)
    (≤-trans (≤-reflexive (sym (e4 g)))
      (≤-trans (≤-trans (*-monoʳ-≤ 8 h1) (≤-reflexive (e1 g p)))
        (+-monoʳ-≤ (8 * p) 32g≤)))
  e5 : ∀ g p → g * (p + 4 * g) ≡ g * p + 4 * (g * g)
  e5 = solve-∀
  e6 : ∀ g p → p * (g + 8) ≡ g * p + 8 * p
  e6 = solve-∀
  e7 : ∀ g → g * g * g ≡ g * (g * g)
  e7 = solve-∀
  main : g * g * g ≤ p * (g + 8)
  main = ≤-trans (≤-reflexive (e7 g))
    (≤-trans (*-monoʳ-≤ g h1)
      (≤-trans (≤-reflexive (e5 g p))
        (≤-trans (+-monoʳ-≤ (g * p) half) (≤-reflexive (sym (e6 g p))))))
  0<gg : 0 < g * g
  0<gg = *-mono-< 0<g 0<g
  pos : ∀ p → 4 * (g * g) ≤ 8 * p → 0 < p
  pos zero    h = ⊥-elim (<⇒≱ 0<gg (≤-trans (m≤n*m (g * g) 4) h′))
    where h′ = ≤-trans h (≤-reflexive (*-zeroʳ 8))
  pos (suc p) _ = s≤s z≤n

private
  hg : ∀ j → 256 * (j * j * (j * j)) ≡ 16 * (j * j) * (16 * (j * j))
  hg = solve-∀
  c4 : ∀ j → 4 * (16 * (j * j)) ≡ 64 * (j * j)
  c4 = solve-∀
  weq : ∀ L c m' g → L * suc m' + (suc m' * c + m' * g) ≡ suc m' * (L + c) + m' * g
  weq = solve-∀
  beq : ∀ j m' → j * j * ((53312 * j + 16) * suc m') ≡ suc m' * (53312 * (j * (j * j))) + m' * (16 * (j * j)) + 16 * (j * j)
  beq = solve-∀

lemma-B-nat : ∀ j m' n p L Z Dd cnt → 0 < j →
  p ≤ 256 * (j * j * (j * j)) → 256 * (j * j * (j * j)) ≤ p + 64 * (j * j) →
  3 * Z * (256 * (j * j * (j * j))) ^ L ≤ 4 * (p ^ L * (256 * (j * j * (j * j))) ^ (n * n)) * Dd →
  L + 53312 * (j * (j * j)) ≡ 256 * (j * j * (j * j)) →
  cnt * p ^ (suc m' * (256 * (j * j * (j * j))) + m' * (16 * (j * j))) * ((256 * (j * j * (j * j))) ^ (n * n)) ^ suc m'
    ≤ (256 * (j * j * (j * j))) ^ (suc m' * (256 * (j * j * (j * j))) + m' * (16 * (j * j))) * Z ^ suc m' →
  cnt ≤ (2 ^ (53312 * j + 16 + 2) * Dd) ^ suc m'
lemma-B-nat j m' n p L Z Dd cnt 0<j p≤h h≤p win eL chern =
  combine cnt p h Z (h ^ (n * n)) Dd W L (suc m') E g (j * j) (53312 * j + 16) 0<p p≤h
    (m^n>0 h {{>-nonZero 0<h}} (n * n)) chern win
    (trans (cong (λ z → suc m' * z + m' * g) (sym eL)) (sym (weq L (53312 * (j * (j * j))) m' g)))
    (beq j m')
    (ratio-block 8 (j * j) g h p 0<g (≤-trans (≤-reflexive (cong (_* g) (hg j))) (proj₁ pre)) (≤-reflexive (e8 j)))
  where
  h = 256 * (j * j * (j * j))
  g = 16 * (j * j)
  E = suc m' * (53312 * (j * (j * j))) + m' * g
  W = suc m' * h + m' * g
  e8 : ∀ j → 2 * (8 * (j * j)) ≡ 16 * (j * j)
  e8 = solve-∀
  0<jj : 0 < j * j
  0<jj = *-mono-< 0<j 0<j
  0<g : 0 < g
  0<g = <-≤-trans 0<jj (m≤n*m (j * j) 16)
  8≤g : 8 ≤ g
  8≤g = ≤-trans (m≤m+n 8 8) (*-monoʳ-≤ 16 0<jj)
  0<h : 0 < h
  0<h = <-≤-trans (*-mono-< 0<jj 0<jj) (m≤n*m (j * j * (j * j)) 256)
  h≤' : g * g ≤ p + 4 * g
  h≤' = ≤-trans (≤-reflexive (sym (hg j))) (≤-trans h≤p (≤-reflexive (cong (p +_) (sym (c4 j)))))
  pre = ratio-pre g p 8≤g h≤'
  0<p : 0 < p
  0<p = proj₂ pre
