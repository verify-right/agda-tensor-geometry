{-# OPTIONS --safe --without-K #-}
-- Splitting words into blocks.
--
-- Every word of length a + n is u ++ v with |u| = a (`split`), so a sum over words of length a + n is a
-- double sum over u and v (`box-++`), and ∏ᵢ rᵢ(wᵢ) is the product over the two blocks (`term-++`).
module Word.Blocks where

open import Data.Nat.Base using (zero; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop)
open import Data.Vec.Properties using (take++drop≡id)
open import Data.Integer.Base as ZB using (ℤ)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (box; term)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum-cong-≋)

------------------------------------------------------------------------
-- Blocks of words

box-++ : ∀ {m} a {n} (F : Vec (Fin m) (a + n) → ℤ) →
  box {d = a + n} F ≡ box {d = a} (λ u → box {d = n} (λ v → F (u ++ v)))
box-++ zero F = refl
box-++ {m} (suc a) F = sum-cong-≋ {m} (λ x → box-++ a (λ v → F (x ∷ v)))

take-++ : ∀ {m} a {n} (u : Vec (Fin m) a) (v : Vec (Fin m) n) → take a (u ++ v) ≡ u
take-++ zero [] v = refl
take-++ (suc a) (x ∷ u) v = cong (x ∷_) (take-++ a u v)

drop-++ : ∀ {m} a {n} (u : Vec (Fin m) a) (v : Vec (Fin m) n) → drop a (u ++ v) ≡ v
drop-++ zero [] v = refl
drop-++ (suc a) (x ∷ u) v = drop-++ a u v

term-++ : ∀ {m n₁ n₂} (rs : Vec (Fin m → ℤ) n₁) (rs′ : Vec (Fin m → ℤ) n₂) (x : Vec (Fin m) n₁) (y : Vec (Fin m) n₂) →
  term (rs ++ rs′) (x ++ y) ≡ term rs x ZB.* term rs′ y
term-++ [] rs′ [] y = sym (Z.*-identityˡ _)
term-++ (r ∷ rs) rs′ (a ∷ x) y = trans (cong (r a ZB.*_) (term-++ rs rs′ x y)) (sym (Z.*-assoc (r a) _ _))

-- every word of length a + n is u ++ v
split : ∀ {m} a {n} (w : Vec (Fin m) (a + n)) → w ≡ take a w ++ drop a w
split a w = sym (take++drop≡id a w)
