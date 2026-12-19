{-# OPTIONS --safe --without-K #-}
-- A chain of three subgroups of ℤ: 4ℤ ⊆ 2ℤ ⊆ ℤ, and the cycle (4, 2, −6).
--
-- `Algebra.ChainArrangement.solve` returns a chain in the arrangement whose singleton boundaries are 4, 2 and −6.
-- The bounding chain is supported on the adjacent pairs with values the inverse partial products −4 and −6, which lie
-- in 4ℤ and in 2ℤ respectively.
module Algebra.ChainArrangementExample where

open import Data.Integer.Base using (ℤ; +_; -_; _*_; _+_)
import Data.Integer.Properties as ZP
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Empty using (⊥-elim)

group = ZP.+-0-abelianGroup

open import Algebra.DeletionComplex group using (Subgroup; member; single; ∂)
open import Algebra.ChainArrangement group using (solve; prod)

multiples : ℤ → Subgroup _
multiples d = record
  { member = λ x → ∃ λ k → x ≡ d * k
  ; ε-closed = + 0 , sym (ZP.*-zeroʳ d)
  ; ∙-closed = λ { (b , e) (c , f) → b + c , trans (cong₂ _+_ e f) (sym (ZP.*-distribˡ-+ d b c)) }
  ; ⁻¹-closed = λ { (b , e) → - b , trans (cong -_ e) (ZP.neg-distribʳ-* d b) }
  ; resp = λ { refl mm → mm }
  }

-- A multiple of d is a multiple of any divisor of d.
transfer : ∀ {d e q x} → d ≡ e * q → member (multiples d) x → member (multiples e) x
transfer {d} {e} {q} eq (k , h) = q * k , trans h (trans (cong (_* k) eq) (ZP.*-assoc e q k))

As : Fin 3 → Subgroup _
As zero = multiples (+ 4)
As (suc zero) = multiples (+ 2)
As (suc (suc zero)) = multiples (+ 1)

mono : ∀ {x} (i j : Fin 3) → toℕ i ℕ.≤ toℕ j → member (As i) x → member (As j) x
mono zero zero _ h = h
mono zero (suc zero) _ h = transfer {+ 4} {+ 2} {+ 2} refl h
mono zero (suc (suc zero)) _ h = transfer {+ 4} {+ 1} {+ 4} refl h
mono (suc zero) (suc zero) _ h = h
mono (suc zero) (suc (suc zero)) _ h = transfer {+ 2} {+ 1} {+ 2} refl h
mono (suc (suc zero)) (suc (suc zero)) _ h = h
mono (suc zero) zero () h
mono (suc (suc zero)) zero () h
mono (suc (suc zero)) (suc zero) (s≤s ()) h

a : Fin 3 → ℤ
a zero = + 4
a (suc zero) = + 2
a (suc (suc zero)) = - (+ 6)

members : ∀ i → member (As i) (a i)
members zero = + 1 , refl
members (suc zero) = + 1 , refl
members (suc (suc zero)) = - (+ 6) , refl

cycle : prod a ≡ + 0
cycle = refl

witness = solve As mono a members cycle

-- The bounding chain's value on the pair {0,1} is −4, the inverse of the first partial product.
first-cell : proj₁ witness (true ∷ true ∷ false ∷ []) ≡ - (+ 4)
first-cell = refl

-- Its singleton boundaries are the given cycle.
boundary-zero : ∂ (proj₁ witness) (single zero) ≡ + 4
boundary-zero = refl
