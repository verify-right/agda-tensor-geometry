{-# OPTIONS --safe --without-K #-}
-- Equality in the quadratic Karamata inequality forces equal types.
--
-- The weighted sum is symmetric on lists of equal length (`W-sym`). Applying `weights-mono` with the
-- weights a and then with the weights b (both decreasing) gives
--     sq a ≤ W a b = W b a ≤ sq b,
-- so `sq a ≡ sq b` forces W a b ≡ sq a ≡ sq b. Since Σ (bᵢ − aᵢ)² = sq a − 2·W a b + sq b (`diff-expand`),
-- the squared distance vanishes, and a sum of squares vanishes only when every entry does
-- (`sum-squares-zero`). Hence (`karamata-equality`) a majorized by b with equal quadratic moment are
-- equal entry by entry. This is the strict-convexity rigidity of majorization (Hardy–Littlewood–Pólya,
-- Inequalities, Thm. 108 and its equality discussion); x ↦ x² is strictly convex, so equality in the
-- Karamata inequality already pins the type down.
module Arithmetic.KaramataEquality where

open import Data.List.Base using (List; []; _∷_; length; zipWith)
open import Data.Nat.Base using (ℕ; suc; z≤n)
import Data.Integer.Base
open import Data.Nat.Properties using (suc-injective)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; -_; 0ℤ; +_; -[1+_]; +≤+) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (T)
open import Arithmetic.SortedConcat using (Decreasing)
open import Arithmetic.AbelMajorization using (W; sq; Tails; weights-mono)

W-sym : ∀ s x → length s ≡ length x → W s x ≡ W x s
W-sym [] [] _ = PE.refl
W-sym (u ∷ s) (v ∷ x) l = PE.cong₂ _+_ (ZP.*-comm u v) (W-sym s x (suc-injective l))

sub : List ℤ → List ℤ → List ℤ
sub = zipWith _-_

length-sub : ∀ b a → length a ≡ length b → length (sub b a) ≡ length a
length-sub [] [] _ = PE.refl
length-sub (y ∷ b) (x ∷ a) l = PE.cong suc (length-sub b a (suc-injective l))

-- Σ (bᵢ − aᵢ)² = sq a − 2·W a b + sq b, written without a doubling operator.
diff-expand : ∀ a b → length a ≡ length b → sq (sub b a) + (W a b + W a b) ≡ sq a + sq b
diff-expand [] [] _ = PE.refl
diff-expand (x ∷ a) (y ∷ b) l =
  PE.trans (regroup ((y - x) * (y - x)) (sq (sub b a)) (x * y) (W a b))
  (PE.trans (PE.cong₂ _+_ (entry x y) (diff-expand a b (suc-injective l)))
            (shuffle (x * x) (y * y) (sq a) (sq b)))
  where
  regroup : ∀ p q r t → p + q + (r + t + (r + t)) ≡ p + (r + r) + (q + (t + t))
  regroup = solve-∀
  entry : ∀ u v → (v - u) * (v - u) + (u * v + u * v) ≡ u * u + v * v
  entry = solve-∀
  shuffle : ∀ p q r t → p + q + (r + t) ≡ p + r + (q + t)
  shuffle = solve-∀

-- Helpers: squares are nonnegative, and a nonnegative sum vanishes only when both parts do.
nonneg-sq : ∀ i → 0ℤ ≤ᶻ i → 0ℤ ≤ᶻ i * i
nonneg-sq i 0≤i = PE.subst (λ u → u ≤ᶻ i * i) (ZP.*-zeroˡ i) (ZP.*-monoʳ-≤-nonNeg i 0≤i)
  where instance _ = Data.Integer.Base.nonNegative 0≤i

0≤i*i : ∀ i → 0ℤ ≤ᶻ i * i
0≤i*i i with ZP.≤-total 0ℤ i
... | inj₁ 0≤i = nonneg-sq i 0≤i
... | inj₂ i≤0 = PE.subst (0ℤ ≤ᶻ_) (flip i) (nonneg-sq (- i) 0≤-i)
  where
  0≤-i : 0ℤ ≤ᶻ - i
  0≤-i = ZP.neg-mono-≤ i≤0
  flip : ∀ u → (- u) * (- u) ≡ u * u
  flip = solve-∀

split-zero : ∀ i j → 0ℤ ≤ᶻ i → 0ℤ ≤ᶻ j → i + j ≡ 0ℤ → i ≡ 0ℤ × j ≡ 0ℤ
split-zero i j 0≤i 0≤j e = i0 , j0
  where
  i0 : i ≡ 0ℤ
  i0 = ZP.≤-antisym (ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ i))) (ZP.≤-trans (ZP.+-monoʳ-≤ i 0≤j) (ZP.≤-reflexive e))) 0≤i
  j0 : j ≡ 0ℤ
  j0 = PE.trans (PE.sym (ZP.+-identityˡ j)) (PE.trans (PE.cong (_+ j) (PE.sym i0)) e)

cancel-add : ∀ i j k → i + k ≡ j + k → i ≡ j
cancel-add i j k e = PE.trans (PE.sym (undo i)) (PE.trans (PE.cong (λ u → u - k) e) (undo j))
  where undo : ∀ u → u + k - k ≡ u
        undo = λ u → PE.trans (ZP.+-assoc u k (- k)) (PE.trans (PE.cong (λ v → u + v) (ZP.+-inverseʳ k)) (ZP.+-identityʳ u))

sq-nonneg : ∀ xs → 0ℤ ≤ᶻ sq xs
sq-nonneg [] = ZP.≤-refl
sq-nonneg (x ∷ xs) = ZP.+-mono-≤ (0≤i*i x) (sq-nonneg xs)

sub-zero⇒eq : ∀ a b → length a ≡ length b → sq (sub b a) ≡ 0ℤ → a ≡ b
sub-zero⇒eq [] [] _ _ = PE.refl
sub-zero⇒eq (x ∷ a) (y ∷ b) l e = PE.cong₂ _∷_ head-eq (sub-zero⇒eq a b (suc-injective l) (proj₂ parts))
  where
  parts : (y - x) * (y - x) ≡ 0ℤ × sq (sub b a) ≡ 0ℤ
  parts = split-zero _ _ (0≤i*i (y - x)) (sq-nonneg (sub b a)) e
  square-zero : ∀ u → u * u ≡ 0ℤ → u ≡ 0ℤ
  square-zero u h with ZP.i*j≡0⇒i≡0∨j≡0 u h
  ... | inj₁ p = p
  ... | inj₂ p = p
  head-eq : x ≡ y
  head-eq = PE.sym (ZP.i-j≡0⇒i≡j y x (square-zero (y - x) (proj₁ parts)))

karamata-equality : ∀ a b → length a ≡ length b → Decreasing a → Decreasing b →
                    T a ≡ T b → Tails a b → sq a ≡ sq b → a ≡ b
karamata-equality a b l da db tot tl eq = sub-zero⇒eq a b l dist-zero
  where
  low : sq a ≤ᶻ W a b
  low = weights-mono a a b l PE.refl da tot tl
  high : W b a ≤ᶻ sq b
  high = weights-mono b a b l (PE.sym l) db tot tl
  mid : W a b ≡ sq a
  mid = ZP.≤-antisym (ZP.≤-trans (ZP.≤-reflexive (W-sym a b l)) (ZP.≤-trans high (ZP.≤-reflexive (PE.sym eq)))) low
  dist-zero : sq (sub b a) ≡ 0ℤ
  dist-zero = cancel-add (sq (sub b a)) 0ℤ (W a b + W a b)
    (PE.trans (diff-expand a b l) (PE.trans (PE.cong₂ _+_ (PE.sym mid) (PE.trans (PE.sym eq) (PE.sym mid))) (PE.sym (ZP.+-identityˡ (W a b + W a b)))))
