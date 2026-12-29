{-# OPTIONS --safe --without-K #-}
module EssentialCatalyst where

open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Arithmetic.MonomialPowers
open import Arithmetic.BalancedBinaryType
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat.Properties as N
open import Data.Vec.Base using ([]; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

x y z : Word 3
x = 1 ∷ 0 ∷ 0 ∷ []
y = 0 ∷ 1 ∷ 0 ∷ []
z = 0 ∷ 0 ∷ 1 ∷ []

S : List (Rule 3)
S = (x ∙ y , x ∙ z) ∷ (unit , x) ∷ (unit , y) ∷ (unit , z) ∷ []

yes : Catalytic S y z
yes = 0 , x , rule (here refl)

-- A product with no x or y can only be reached from one with neither.
weight : Word 3 → ℕ
weight (a ∷ b ∷ _ ∷ []) = a + b

split : ∀ p q → weight (p ∙ q) ≡ weight p + weight q
split (a ∷ b ∷ _ ∷ []) (c ∷ d ∷ _ ∷ []) =
  trans (N.+-assoc a c (b + d)) (trans (cong (a +_) (trans (sym (N.+-assoc c b d))
    (trans (cong (_+ d) (N.+-comm c b)) (N.+-assoc b c d)))) (sym (N.+-assoc a b (c + d))))

back : ∀ {p q} → Le S p q → weight q ≡ 0 → weight p ≡ 0
back id h = h
back (rule (here refl)) ()
back (rule (there (here refl))) _ = refl
back (rule (there (there (here refl)))) _ = refl
back (rule (there (there (there (here refl))))) _ = refl
back (chain f g) h = back f (back g h)
back (product {p} {q} {r} {s} f g) h = trans (split p r)
  (Relation.Binary.PropositionalEquality.cong₂ _+_
    (back f (N.m+n≡0⇒m≡0 (weight q) eq)) (back g (N.m+n≡0⇒n≡0 (weight q) eq)))
  where eq = trans (sym (split q s)) h

clean : ∀ n → weight (power n z) ≡ 0
clean zero = refl
clean (suc n) = trans (split z (power n z)) (clean n)

no : Exact S y z → ⊥
no (k , h) = impossible (trans (sym (split y (power k y))) (back h (clean (suc k))))
  where
  impossible : ∀ {n} → suc n ≡ 0 → ⊥
  impossible ()

small : 16 ≤ 30
small = balanced 2
