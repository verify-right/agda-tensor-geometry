{-# OPTIONS --safe --without-K #-}

-- Standard Young tableaux of a rectangle.
--
-- For the a × k rectangle ν = (k, …, k) the numbers b_i = k + a − i differ
-- by b_i − b_j = j − i, so V(b) does not depend on k and equals
-- Π_{j<a} j!.  Aitken's formula (`Arithmetic.AitkenFormula.aitken`)
-- therefore gives
--
--   #SYT(k^a) · Π_{j=0}^{a−1} (k+j)!  =  (ak)! · Π_{j=0}^{a−1} j!,
--
-- the cleared form of the product formula for rectangular tableaux.  For
-- a = 2 this is the ballot number: #SYT(k,k) · k! (k+1)! = (2k)!, i.e.
-- #SYT(k,k) is the Catalan number (2k)!/(k!(k+1)!).
--
-- The general (non-rectangular) cleared formula is `aitken`.
--
-- Reference:  R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge
-- Univ. Press 1999, §7.21 and Cor. 7.21.6; Catalan numbers: Stanley,
-- Catalan Numbers, Cambridge Univ. Press 2015.

module Arithmetic.RectangularSYT where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _!; _∸_)
import Data.Nat.Properties as ℕₚ
import Data.Integer.Properties as ℤₚ
open import Data.Vec.Base using (Vec; []; _∷_; replicate; map)
import Data.Vec.Properties as Vecₚ
open import Data.Vec.Relation.Unary.Linked using ([]; [-]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Arithmetic.YoungDiagram
open import Arithmetic.AitkenRecursion using (bn; Fb; bv)
open import Arithmetic.AitkenFormula

private variable
  a k : ℕ

-- The rectangle k^a.
decr-rect : ∀ a k → Decreasing (replicate a k)
decr-rect zero          k = []
decr-rect (suc zero)    k = [-]
decr-rect (suc (suc a)) k = ℕₚ.≤-refl ∷ decr-rect (suc a) k

rect : ∀ a k → Partition a
rect a k = replicate a k , decr-rect a k

-- Π_{j<a} (k+j)!
Frect : ℕ → ℕ → ℕ
Frect k zero    = 1
Frect k (suc m) = ((k + m) !) * Frect k m

Fb-rect : ∀ a k → Fb (replicate a k) ≡ Frect k a
Fb-rect zero    k = refl
Fb-rect (suc m) k = cong (((k + m) !) *_) (Fb-rect m k)

size-rect : ∀ a k → size (replicate a k) ≡ a * k
size-rect zero    k = refl
size-rect (suc a) k = cong (k +_) (size-rect a k)

-- b(k^a) is b(0^a) shifted by k.
bn-const : ∀ a k → bn (replicate a k) ≡ map (k +_) (bn (replicate a 0))
bn-const zero    k = refl
bn-const (suc m) k = cong (k + m ∷_) (bn-const m k)

-- V is invariant under translation.
Vℕ-shift : ∀ k (b : Vec ℕ a) → Vℕ (map (k +_) b) ≡ Vℕ b
Vℕ-shift k []      = refl
Vℕ-shift k (x ∷ u) = cong₂ _*_ (Vℕ-shift k u)
  (cong ΠN (trans (sym (Vecₚ.map-∘ (λ y → (k + x) ∸ y) (k +_) u))
                  (Vecₚ.map-cong (λ y → ℕₚ.[m+n]∸[m+o]≡n∸o k x y) u)))

-- V(a−1, …, 0) = Π_{j<a} j!
Vℕ-zeros : ∀ a → Vℕ (bn (replicate a 0)) ≡ Frect 0 a
Vℕ-zeros a = trans (ℤₚ.+-injective (trans (sym (bridge (bn z) (bn-pairs z (decr-rect a 0)))) (sym (base-eq a))))
                   (Fb-rect a 0)
  where z = replicate a 0

-- #SYT(k^a) · Π_{j<a} (k+j)!  =  (ak)! · Π_{j<a} j!
rect-syt : ∀ a k → #SYT (rect a k) * Frect k a ≡ ((a * k) !) * Frect 0 a
rect-syt a k = trans (cong (#SYT (rect a k) *_) (sym (Fb-rect a k)))
  (trans (aitken (rect a k))
    (cong₂ (λ s v → (s !) * v) (size-rect a k)
      (trans (cong Vℕ (bn-const a k)) (trans (Vℕ-shift k (bn (replicate a 0))) (Vℕ-zeros a)))))

-- Ballot numbers:  #SYT(k,k) · k! (k+1)! = (2k)!.
ballot : ∀ k → #SYT (rect 2 k) * ((suc k !) * (k !)) ≡ (2 * k) !
ballot k = trans (cong (#SYT (rect 2 k) *_) (sym e))
  (trans (rect-syt 2 k) (ℕₚ.*-identityʳ _))
  where
    e : Frect k 2 ≡ (suc k !) * (k !)
    e = cong₂ _*_ (cong _! (trans (ℕₚ.+-suc k 0) (cong suc (ℕₚ.+-identityʳ k))))
                  (trans (ℕₚ.*-identityʳ _) (cong _! (ℕₚ.+-identityʳ k)))
