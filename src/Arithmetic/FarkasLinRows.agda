{-# OPTIONS --safe --without-K #-}
-- Rows of a finite rational system written with coordinate functionals.
--
-- Coordinates of x : Vec ℚ n are read by `lookup`; `unitV i` is the basis vector with
-- dot (unitV i) x = lookup x i (`dot-unitV`).  `lin3 a i b j c k` is the row vector of
-- a·xᵢ + b·xⱼ + c·x_k (`dot-lin3`); a duplicate index with a zero coefficient gives fewer terms.
-- Complements Arithmetic.FarkasComplete (agda-convex-geometry), which has no basis vectors.
module Arithmetic.FarkasLinRows where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_)
open import Data.Rational.Properties using (≤-reflexive)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)

open import Arithmetic.FarkasComplete
open import Arithmetic.FarkasRobust

-- Basis vector: 1 at coordinate i, 0 elsewhere.
unitV : ∀ {n} → Fin n → Vec ℚ n
unitV zero = 1ℚ ∷ 0ᵛ
unitV (suc i) = 0ℚ ∷ unitV i

private
  e1 : ∀ t d → 1ℚ * t + d ≡ t + d
  e1 = solve-∀
  e0 : ∀ t d → 0ℚ * t + d ≡ d
  e0 = solve-∀

dot-unitV : ∀ {n} (i : Fin n) (x : Vec ℚ n) → dot (unitV i) x ≡ lookup x i
dot-unitV zero (t ∷ x) = trans (cong₂ _+_ (refl {x = 1ℚ * t}) (dot-0 x)) (trans (e1 t 0ℚ) (solve-∀' t))
  where solve-∀' : ∀ t → t + 0ℚ ≡ t
        solve-∀' = solve-∀
dot-unitV (suc i) (t ∷ x) = trans (e0 t (dot (unitV i) x)) (dot-unitV i x)

lin3 : ∀ {n} → ℚ → Fin n → ℚ → Fin n → ℚ → Fin n → Vec ℚ n
lin3 a i b j c k = scaleᵛ a (unitV i) +ᵛ (scaleᵛ b (unitV j) +ᵛ scaleᵛ c (unitV k))

dot-lin3 : ∀ {n} a i b j c k (x : Vec ℚ n)
         → dot (lin3 a i b j c k) x ≡ a * lookup x i + (b * lookup x j + c * lookup x k)
dot-lin3 a i b j c k x =
  trans (dot-+ (scaleᵛ a (unitV i)) _ x)
    (cong₂ _+_ (trans (dot-scale a (unitV i) x) (cong (a *_) (dot-unitV i x)))
      (trans (dot-+ (scaleᵛ b (unitV j)) _ x)
        (cong₂ _+_ (trans (dot-scale b (unitV j) x) (cong (b *_) (dot-unitV j x)))
                   (trans (dot-scale c (unitV k) x) (cong (c *_) (dot-unitV k x))))))

-- A row a·xᵢ + b·xⱼ + c·x_k ≤ r, and its ε-relaxation.
row3 : ∀ {n} → ℚ → Fin n → ℚ → Fin n → ℚ → Fin n → ℚ → Row n
row3 a i b j c k r = row (lin3 a i b j c k) r

relax-row3 : ∀ {n} a i b j c k r ε (x : Vec ℚ n)
           → a * lookup x i + (b * lookup x j + c * lookup x k) ≤ r + ε → SatRelax ε x (row3 a i b j c k r)
relax-row3 a i b j c k r ε x h rewrite dot-lin3 a i b j c k x = h

sat-row3 : ∀ {n} a i b j c k r (x : Vec ℚ n)
         → a * lookup x i + (b * lookup x j + c * lookup x k) ≤ r → Sat x (row3 a i b j c k r)
sat-row3 a i b j c k r x h rewrite dot-lin3 a i b j c k x = h

unsat-row3 : ∀ {n} a i b j c k r (x : Vec ℚ n)
           → Sat x (row3 a i b j c k r) → a * lookup x i + (b * lookup x j + c * lookup x k) ≤ r
unsat-row3 a i b j c k r x h rewrite dot-lin3 a i b j c k x = h
