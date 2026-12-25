{-# OPTIONS --safe --without-K #-}
-- The only possible Laurent exponent of a monochromatic normal product.
--
-- For states α, β and a list l of Hasse-derivative orders, the doubled
-- energies satisfy E α = E β + 2 b + W l whenever the coefficient of z^b in
-- the normal product (`Arithmetic.FermionModes.listMode`) is nonzero. Hence
-- the exponent is b = ⌊(E α − E β − W l) / 2⌋ (`modeDegree`).
--
--   `modeDegree-create`:    modeDegree l (erase r α) β = modeDegree (j ∷ l) α β − r + j
--   `modeDegree-annihilate`: modeDegree l α (erase r β) = modeDegree (j ∷ l) α β + r + 1 + j
--
-- for r occupied in α (respectively β).
--
-- Source: Lean `Fermion.modeDegree`, `modeDegree_of_listMode_ne_zero`
-- (WickPolynomial.lean) and the private lemmas `modeDegree_create`,
-- `modeDegree_annihilate` (WickHomogeneous.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/
-- Differences from the Lean: floor division by 2 is the explicit function
-- `half`, whose compatibility with adding even numbers is `half-+2*`;
-- states are bit vectors, energies come from `Arithmetic.FermionEnergy`.
module Arithmetic.FermionModeDegree where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; _∷_)
open import Data.Bool.Base using (true)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; 0ℤ; 1ℤ; _+_; _*_; _-_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (energy; change-delete)
open import Arithmetic.FermionModes using (occ; erase; erase-toggle; ι; listMode; listMode-shift)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Arithmetic.MatchingWeight using (W)
open +-*-Solver

-- Floor division by 2.
half : ℤ → ℤ
half (+ m)      = + (ℕ.⌊ m /2⌋)
half -[1+ m ]   = -[1+ ℕ.⌊ m /2⌋ ]

half-+2 : ∀ x → half (x + + 2) ≡ half x + 1ℤ
half-+2 (+ m)                = trans (cong (λ t → + ℕ.⌊ t /2⌋) (ℕP.+-comm m 2)) (cong (λ t → + t) (ℕP.+-comm 1 ℕ.⌊ m /2⌋))
half-+2 -[1+ zero ]          = refl
half-+2 -[1+ suc zero ]      = refl
half-+2 -[1+ suc (suc m) ]   = refl

-- Adding an even natural number.
half-+2ℕ : ∀ x m → half (x + + (2 ℕ.* m)) ≡ half x + + m
half-+2ℕ x zero    = trans (cong half (ℤP.+-identityʳ x)) (sym (ℤP.+-identityʳ (half x)))
half-+2ℕ x (suc m) =
  trans (cong half (step x m))
    (trans (half-+2 (x + + (2 ℕ.* m)))
       (trans (cong (λ t → t + 1ℤ) (half-+2ℕ x m))
          (trans (ℤP.+-assoc (half x) (+ m) 1ℤ) (cong (λ t → half x + t) (ℤP.+-comm (+ m) 1ℤ)))))
  where
    step : ∀ x m → x + + (2 ℕ.* suc m) ≡ (x + + (2 ℕ.* m)) + + 2
    step x m = trans (cong (λ t → x + + t) (trans (ℕP.*-suc 2 m) (ℕP.+-comm 2 (2 ℕ.* m))))
                 (trans (cong (λ t → x + t) (ℤP.pos-+ (2 ℕ.* m) 2)) (sym (ℤP.+-assoc x _ _)))

-- half (x + 2k) = half x + k.
half-+2* : ∀ x k → half (x + (+ 2) * k) ≡ half x + k
half-+2* x (+ m)      = trans (cong (λ t → half (x + t)) (sym (ℤP.pos-* 2 m))) (half-+2ℕ x m)
half-+2* x -[1+ m ] =
  trans (solve 2 (λ a b → a := (a :+ b) :+ :- b) refl (half y) (+ suc m))
        (cong (λ t → t + -[1+ m ]) (sym h))
  where
    y = x + (+ 2) * -[1+ m ]
    p : (+ 2) * -[1+ m ] ≡ - (+ (2 ℕ.* suc m))
    p = trans (ℤP.neg-distribʳ-* (+ 2) (+ suc m)) (cong -_ (sym (ℤP.pos-* 2 (suc m))))
    e : y + + (2 ℕ.* suc m) ≡ x
    e = trans (cong (λ t → (x + t) + + (2 ℕ.* suc m)) p)
              (solve 2 (λ a q → (a :+ :- q) :+ q := a) refl x (+ (2 ℕ.* suc m)))
    h : half x ≡ half y + + suc m
    h = trans (cong half (sym e)) (half-+2ℕ y (suc m))

------------------------------------------------------------------------
-- The exponent of a monochromatic normal product

private
  E : ∀ {n} → State n → ℤ
  E x = ι (energy x)

modeDegree : ∀ {n} → List ℕ → State n → State n → ℤ
modeDegree l α β = half (E α - E β - ι (W l))

private
  erase-energy : ∀ {n} (r : Fin n) (x : State n) → occ r x ≡ true →
                 E x ≡ E (erase r x) + ((+ 2) * ι (toℕ r) + 1ℤ)
  erase-energy r x o = cast {energy x} {energy (erase r x)} {toℕ r} (change-delete r x (erase r x) (erase-toggle r x o))
    where
      cast : ∀ {a a' k} → a ≡ a' ℕ.+ (2 ℕ.* k ℕ.+ 1) → ι a ≡ ι a' + ((+ 2) * ι k + 1ℤ)
      cast {a} {a'} {k} e = trans (cong ι e) (trans (ℤP.pos-+ a' (2 ℕ.* k ℕ.+ 1))
        (cong (λ t → ι a' + t) (trans (ℤP.pos-+ (2 ℕ.* k) 1)
          (cong (λ t → t + 1ℤ) (ℤP.pos-* 2 k)))))

  W-cast : ∀ j w → ι (W (j ∷ w)) ≡ (+ 2) * ι j + 1ℤ + ι (W w)
  W-cast j l = trans (ℤP.pos-+ (suc (2 ℕ.* j)) (W l))
    (cong (λ t → t + ι (W l)) (trans (ℤP.pos-+ 1 (2 ℕ.* j))
      (trans (cong (λ t → 1ℤ + t) (ℤP.pos-* 2 j)) (ℤP.+-comm 1ℤ ((+ 2) * ι j)))))

-- Lean `modeDegree_create`.
modeDegree-create : ∀ {n} (l : List ℕ) j (α β : State n) (r : Fin n) → occ r α ≡ true →
  modeDegree l (erase r α) β ≡ modeDegree (j ∷ l) α β - ι (toℕ r) + ι j
modeDegree-create l j α β r o =
  trans (cong half num)
    (trans (half-+2* (E α - E β - ι (W (j ∷ l))) (ι j - ι (toℕ r)))
       (solve 3 (λ h j r → h :+ (j :- r) := h :- r :+ j) refl (modeDegree (j ∷ l) α β) (ι j) (ι (toℕ r))))
  where
    e = erase-energy r α o
    w = W-cast j l
    num : E (erase r α) - E β - ι (W l) ≡ (E α - E β - ι (W (j ∷ l))) + (+ 2) * (ι j - ι (toℕ r))
    num = trans (solve 5 (λ a' b wl j r → a' :- b :- wl :=
                   ((a' :+ (con (+ 2) :* r :+ con 1ℤ)) :- b :- (con (+ 2) :* j :+ con 1ℤ :+ wl))
                     :+ con (+ 2) :* (j :- r)) refl (E (erase r α)) (E β) (ι (W l)) (ι j) (ι (toℕ r)))
                (cong₂ (λ A WJ → (A - E β - WJ) + (+ 2) * (ι j - ι (toℕ r))) (sym e) (sym w))

-- Lean `modeDegree_annihilate`.
modeDegree-annihilate : ∀ {n} (l : List ℕ) j (α β : State n) (r : Fin n) → occ r β ≡ true →
  modeDegree l α (erase r β) ≡ modeDegree (j ∷ l) α β + ι (toℕ r) + 1ℤ + ι j
modeDegree-annihilate l j α β r o =
  trans (cong half num)
    (trans (half-+2* (E α - E β - ι (W (j ∷ l))) (ι (toℕ r) + 1ℤ + ι j))
       (solve 3 (λ h j r → h :+ (r :+ con 1ℤ :+ j) := h :+ r :+ con 1ℤ :+ j) refl (modeDegree (j ∷ l) α β) (ι j) (ι (toℕ r))))
  where
    e = erase-energy r β o
    w = W-cast j l
    num : E α - E (erase r β) - ι (W l) ≡ (E α - E β - ι (W (j ∷ l))) + (+ 2) * (ι (toℕ r) + 1ℤ + ι j)
    num = trans (solve 5 (λ a b' wl j r → a :- b' :- wl :=
                   (a :- (b' :+ (con (+ 2) :* r :+ con 1ℤ)) :- (con (+ 2) :* j :+ con 1ℤ :+ wl))
                     :+ con (+ 2) :* (r :+ con 1ℤ :+ j)) refl (E α) (E (erase r β)) (ι (W l)) (ι j) (ι (toℕ r)))
                (cong₂ (λ B WJ → (E α - B - WJ) + (+ 2) * (ι (toℕ r) + 1ℤ + ι j)) (sym e) (sym w))

-- Lean `modeDegree_of_listMode_ne_zero`.
modeDegree-of-listMode : ∀ {n} (l : List ℕ) b (α β : State n) → listMode l b α β ≢ 0ℤ →
  modeDegree l α β ≡ b
modeDegree-of-listMode l b α β h =
  trans (cong half num) (trans (half-+2* 0ℤ b) (ℤP.+-identityˡ b))
  where
    s = listMode-shift l b α β h
    num : E α - E β - ι (W l) ≡ 0ℤ + (+ 2) * b
    num = trans (cong (λ A → A - E β - ι (W l)) s)
                (solve 3 (λ a b w → (a :+ con (+ 2) :* b :+ w) :- a :- w := con 0ℤ :+ con (+ 2) :* b) refl (E β) b (ι (W l)))
