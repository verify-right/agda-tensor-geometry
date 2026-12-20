{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.Crossing {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _+_; _*_; semiring; sym; trans; +-cong; +-identityʳ; *-cong; refl)
open import Matrix.Base semiring using (I; sum; delta-left)
open import Arithmetic.WireRewrite R using (Rewrite)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot; zero; suc)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; uncurry)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

private variable m n r s k : ℕ

Quad : ℕ → ℕ → Set
Quad m n = (Fin m × Fin m) × (Fin n × Fin n)

rev : Quad m n → Quad m n
rev (x , y , z) = x , z , y

wirePair : Quad m n → Carrier
wirePair ((i , j) , y , z) = I i j * I y z

record Cut (m n r : ℕ) : Set c where
  constructor cut
  field left right : Fin m → Fin n → Fin r → Carrier

eval : Cut m n r → Quad m n → Carrier
eval (cut a b) ((i , j) , y , z) = sum (λ t → a i y t * b j z t)

Works : Cut m n r → Cut m n s → Set ℓ
Works f g = ∀ q → wirePair q ≈ eval f q + eval g (rev q)

-- A full row index always suffices. No rank estimate is needed.
factor : (Quad m n → Carrier) → Cut m n (m ×ₙ n)
factor {m} {n} A = cut (λ i y → I (combine i y))
  (λ j z t → uncurry (λ i y → A ((i , j) , y , z)) (remQuot {m} n t))

factor-law : (A : Quad m n → Carrier) (q : Quad m n) → eval (factor A) q ≈ A q
factor-law A ((i , j) , y , z) = trans (delta-left (combine i y) (Cut.right (factor A) j z))
  (finish _ (remQuot-combine i y))
  where
  finish : ∀ p → p ≡ (i , y) → uncurry (λ a b → A ((a , j) , b , z)) p ≈ A ((i , j) , y , z)
  finish ._ E.refl = refl

split : (A B : Quad m n → Carrier) → (∀ q → wirePair q ≈ A q + B q) →
        Works (factor A) (factor (λ q → B (rev q)))
split A B h q@((_ , _) , _ , _) = trans (h q)
  (+-cong (sym (factor-law A q)) (sym (factor-law (λ p → B (rev p)) (rev q))))

sub : (Fin k → Fin m) → Cut m n r → Cut k n r
sub e (cut a b) = cut (λ i → a (e i)) (λ i → b (e i))

restrict : (e : Fin k → Fin m) → (∀ i j → I i j ≈ I (e i) (e j)) →
           (f : Cut m n r) (g : Cut m n s) → Works f g → Works (sub e f) (sub e g)
restrict e preserves f g h ((i , j) , yz) =
  trans (*-cong (preserves i j) refl) (h ((e i , e j) , yz))

branches : (f : Cut m n r) (g : Cut m n s) → Works f g → Rewrite (Quad m n) 2
branches f g h = record
  { lhs = wirePair
  ; term = λ { zero → eval f ; (suc zero) q → eval g (rev q) }
  ; sound = λ q → trans (h q) (+-cong refl (sym (+-identityʳ _)))
  }

private
  diag : (i : Fin m) → I i i ≈ CommutativeSemiring.1# R
  diag zero = refl
  diag (suc i) = diag i

  off : (i j : Fin m) → E._≢_ i j → I i j ≈ CommutativeSemiring.0# R
  off zero zero ne = ⊥-elim (ne E.refl)
  off zero (suc j) ne = refl
  off (suc i) zero ne = refl
  off (suc i) (suc j) ne = off i j (λ p → ne (E.cong suc p))

open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no)

embedding : (e : Fin k → Fin m) → (∀ {i j} → e i ≡ e j → i ≡ j) →
            ∀ i j → I i j ≈ I (e i) (e j)
embedding e inj i j with i ≟ j
... | yes E.refl = trans (diag i) (sym (diag (e i)))
... | no ne = trans (off i j ne) (sym (off (e i) (e j) (λ p → ne (inj p))))
