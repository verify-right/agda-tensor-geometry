{-# OPTIONS --safe --without-K #-}
-- Integer matrix elements of normal-ordered fermion fields and their
-- energy shift.
--
-- A state of n modes is a bit vector (`State n`); its doubled energy is
-- `FermionEnergy.energy` (an occupied mode r contributes 2r + 1). For a
-- list l of Hasse-derivative orders, `listMode l b α β` is the coefficient
-- of z^b in the normal product with output state α and input state β. The
-- first field either creates on the output (a sum over occupied modes r of
-- α, after erasing r from α) or passes through the other fields and
-- deletes on the input (a sum over occupied modes r of β).
--
--   `listMode-shift`:   listMode l b α β ≢ 0  ⇒
--                       energy α = energy β + 2 b + W l        (in ℤ)
--   `blockMode-shift`:  blockMode I b α β ≢ 0 ⇒
--                       energy α = energy β + 2 b + energy I.
--
-- Each term of the recursion changes the energy by exactly the mode that is
-- erased (`FermionEnergy.change-delete`), and the exponent b by the same
-- amount, so the shift is additive along the recursion.
--
-- Source: Lean `Fermion.listMode`, `Fermion.blockMode`,
-- `Fermion.weight_eq_of_listMode_ne_zero`,
-- `Fermion.weight_eq_of_blockMode_ne_zero` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickModes.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickModes.lean).
-- Differences from the Lean: states have a fixed number n of modes
-- (`Finset ℕ` there); a sum over r ∈ α is a sum over `Fin n` with the term
-- guarded by occupation; `blockMode I` uses the increasing list of occupied
-- modes of I (`modes`) instead of `I.sort`; `W` is `Fermion.listWeight`
-- (`Arithmetic.MatchingWeight.W`).
module Arithmetic.FermionModes where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ; _+_; _*_; _-_)
open import Data.Integer.Properties as ℤP using (_≟_; *-zeroʳ; *-zeroˡ; +-identityˡ)
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_; _×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Data.Bool.Properties using () renaming (_≟_ to _≟B_)
open import Arithmetic.FermionBasis using (State; choose)
import Data.Nat.Properties as ℕP
open import Arithmetic.FermionEnergy using (weightFrom; energy; Toggle; delete-here; skip; change-delete)
open import Arithmetic.MatchingWeight using (W)
open +-*-Solver

private variable n : ℕ

------------------------------------------------------------------------
-- States

occ : ∀ {n} → Fin n → State n → Bool
occ zero    (t ∷ _) = t
occ (suc i) (_ ∷ x) = occ i x

erase : ∀ {n} → Fin n → State n → State n
erase zero    (_ ∷ x) = false ∷ x
erase (suc i) (t ∷ x) = t ∷ erase i x

-- Erasing an occupied mode lowers the doubled energy by 2 r + 1.
erase-toggle : ∀ {n} (i : Fin n) (x : State n) → occ i x ≡ true → Toggle false i x (erase i x)
erase-toggle zero    (true ∷ x) _ = delete-here x
erase-toggle (suc i) (t ∷ x)    e = skip t (erase-toggle i x e)

-- Occupied modes in increasing order.
modesFrom : ∀ {n} → ℕ → State n → List ℕ
modesFrom p []           = []
modesFrom p (false ∷ x)  = modesFrom (suc p) x
modesFrom p (true ∷ x)   = p ∷ modesFrom (suc p) x

-- Sign (-1)^(number of occupied modes below r).
wedgeSign : ∀ {n} → Fin n → State n → ℤ
wedgeSign zero    _          = 1ℤ
wedgeSign (suc i) (true ∷ x)  = -1ℤ * wedgeSign i x
wedgeSign (suc i) (false ∷ x) = wedgeSign i x

signLength : ℕ → ℤ
signLength zero    = 1ℤ
signLength (suc k) = -1ℤ * signLength k

ι : ℕ → ℤ
ι = +_

negativeChoose : ℕ → ℕ → ℤ
negativeChoose r j = signLength j * ι (choose (r ℕ.+ j) j)

------------------------------------------------------------------------
-- Finite sums

sumFin : ∀ {n} → (Fin n → ℤ) → ℤ
sumFin {zero}  f = 0ℤ
sumFin {suc n} f = f zero + sumFin (λ i → f (suc i))

add-nonzero : ∀ {x y} → x + y ≢ 0ℤ → x ≢ 0ℤ ⊎ y ≢ 0ℤ
add-nonzero {x} {y} h with x ≟ 0ℤ | y ≟ 0ℤ
... | no a  | _     = inj₁ a
... | yes _ | no b  = inj₂ b
... | yes a | yes b = ⊥-elim (h (trans (cong (λ t → t + y) a) (trans (+-identityˡ y) b)))

-- A nonzero sum has a nonzero term.
sumFin-nonzero : ∀ {n} (f : Fin n → ℤ) → sumFin f ≢ 0ℤ → ∃ λ i → f i ≢ 0ℤ
sumFin-nonzero {zero}  f h = ⊥-elim (h refl)
sumFin-nonzero {suc n} f h with add-nonzero h
... | inj₁ a = zero , a
... | inj₂ b with sumFin-nonzero (λ i → f (suc i)) b
...   | i , c = suc i , c

guard : Bool → ℤ → ℤ
guard b t = if b then t else 0ℤ

guard-nonzero : ∀ {b t} → guard b t ≢ 0ℤ → b ≡ true
guard-nonzero {true}  _ = refl
guard-nonzero {false} h = ⊥-elim (h refl)

guard-term : ∀ {t} b → guard b t ≢ 0ℤ → t ≢ 0ℤ
guard-term true  h = h
guard-term false h = ⊥-elim (h refl)

right-factor : ∀ a {t} → a * t ≢ 0ℤ → t ≢ 0ℤ
right-factor a h e = h (trans (cong (λ u → a * u) e) (*-zeroʳ a))

indicator : ∀ {P : Set} → Dec P → ℤ
indicator (yes _) = 1ℤ
indicator (no _)  = 0ℤ

indicator-nonzero : ∀ {P} (d : Dec P) → indicator d ≢ 0ℤ → P
indicator-nonzero (yes p) _ = p
indicator-nonzero (no _)  h = ⊥-elim (h refl)

------------------------------------------------------------------------
-- Matrix elements

-- Coefficient of z^b of the normal product of the Hasse derivatives l,
-- output state α, input state β.
listMode : ∀ {n} → List ℕ → ℤ → State n → State n → ℤ
listMode []      b α β = indicator ((b ≟ 0ℤ) ×-dec (≡-dec _≟B_ α β))
listMode (j ∷ l) b α β =
  sumFin (λ r → guard (occ r α)
      (ι (choose (toℕ r) j) * wedgeSign r α
         * listMode l (b - ι (toℕ r) + ι j) (erase r α) β))
  + signLength (length l) *
    sumFin (λ r → guard (occ r β)
      (negativeChoose (toℕ r) j * wedgeSign r β
         * listMode l (b + ι (toℕ r) + 1ℤ + ι j) α (erase r β)))

-- The field indexed by the occupied modes of I.
blockMode : ∀ {n} → State n → ℤ → State n → State n → ℤ
blockMode I = listMode (modesFrom 0 I)

------------------------------------------------------------------------
-- Energy shift

private
  E : ∀ {n} → State n → ℤ
  E x = ι (energy x)

  2ℤ : ℤ
  2ℤ = ι 2

  erase-energy : ∀ {n} (r : Fin n) (x : State n) → occ r x ≡ true →
                 E x ≡ E (erase r x) + (2ℤ * ι (toℕ r) + 1ℤ)
  erase-energy r x o = cast {energy x} {energy (erase r x)} {toℕ r} (change-delete r x (erase r x) (erase-toggle r x o))
    where
      cast : ∀ {a a' k} → a ≡ a' ℕ.+ (2 ℕ.* k ℕ.+ 1) → ι a ≡ ι a' + (2ℤ * ι k + 1ℤ)
      cast {a} {a'} {k} e = trans (cong ι e) (trans (ℤP.pos-+-commute a' (2 ℕ.* k ℕ.+ 1))
        (cong (λ t → ι a' + t) (trans (ℤP.pos-+-commute (2 ℕ.* k) 1)
          (cong (λ t → t + 1ℤ) (ℤP.pos-* 2 k)))))

  first-arith : ∀ a a' c r j b lw →
    a ≡ a' + (2ℤ * r + 1ℤ) → a' ≡ c + 2ℤ * (b - r + j) + lw →
    a ≡ c + 2ℤ * b + (2ℤ * j + 1ℤ + lw)
  first-arith a a' c r j b lw e₁ e₂ =
    trans e₁ (trans (cong (λ t → t + (2ℤ * r + 1ℤ)) e₂)
      (solve 6 (λ c r j b lw _ → (c :+ con 2ℤ :* (b :- r :+ j) :+ lw) :+ (con 2ℤ :* r :+ con 1ℤ)
                              := c :+ con 2ℤ :* b :+ (con 2ℤ :* j :+ con 1ℤ :+ lw)) refl c r j b lw 0ℤ))

  second-arith : ∀ a c c' r j b lw →
    c ≡ c' + (2ℤ * r + 1ℤ) → a ≡ c' + 2ℤ * (b + r + 1ℤ + j) + lw →
    a ≡ c + 2ℤ * b + (2ℤ * j + 1ℤ + lw)
  second-arith a c c' r j b lw e₁ e₂ =
    trans e₂ (trans (solve 6 (λ c' r j b lw _ → c' :+ con 2ℤ :* (b :+ r :+ con 1ℤ :+ j) :+ lw
                              := (c' :+ (con 2ℤ :* r :+ con 1ℤ)) :+ con 2ℤ :* b :+ (con 2ℤ :* j :+ con 1ℤ :+ lw))
                      refl c' r j b lw 0ℤ)
              (cong (λ t → t + 2ℤ * b + (2ℤ * j + 1ℤ + lw)) (sym e₁)))

  W-cast : ∀ j w → ι (suc (2 ℕ.* j) ℕ.+ w) ≡ 2ℤ * ι j + 1ℤ + ι w
  W-cast j w = trans (ℤP.pos-+-commute (suc (2 ℕ.* j)) w)
    (cong (λ t → t + ι w) (trans (ℤP.pos-+-commute 1 (2 ℕ.* j))
      (trans (cong (λ t → 1ℤ + t) (ℤP.pos-* 2 j)) (ℤP.+-comm 1ℤ (2ℤ * ι j)))))

  -- The induction hypothesis for the tail l, as used by both branches.
  IH : ∀ {n} → List ℕ → Set
  IH {n} l = ∀ b (α β : State n) → listMode l b α β ≢ 0ℤ → E α ≡ E β + 2ℤ * b + ι (W l)

  create-case : ∀ {n} j l → IH {n} l → ∀ b (α β : State n) →
    sumFin (λ r → guard (occ r α)
      (ι (choose (toℕ r) j) * wedgeSign r α
         * listMode l (b - ι (toℕ r) + ι j) (erase r α) β)) ≢ 0ℤ →
    E α ≡ E β + 2ℤ * b + ι (W (j ∷ l))
  create-case j l ih b α β h with sumFin-nonzero _ h
  ... | r , t =
    let o  = guard-nonzero t
        lm = right-factor (ι (choose (toℕ r) j) * wedgeSign r α) (guard-term (occ r α) t)
    in trans (first-arith (E α) (E (erase r α)) (E β) (ι (toℕ r)) (ι j) b (ι (W l))
                (erase-energy r α o) (ih _ (erase r α) β lm))
             (cong (λ w → E β + 2ℤ * b + w) (sym (W-cast j (W l))))

  delete-case : ∀ {n} j l → IH {n} l → ∀ b (α β : State n) →
    sumFin (λ r → guard (occ r β)
      (negativeChoose (toℕ r) j * wedgeSign r β
         * listMode l (b + ι (toℕ r) + 1ℤ + ι j) α (erase r β))) ≢ 0ℤ →
    E α ≡ E β + 2ℤ * b + ι (W (j ∷ l))
  delete-case j l ih b α β h with sumFin-nonzero _ h
  ... | r , t =
    let o  = guard-nonzero t
        lm = right-factor (negativeChoose (toℕ r) j * wedgeSign r β) (guard-term (occ r β) t)
    in trans (second-arith (E α) (E β) (E (erase r β)) (ι (toℕ r)) (ι j) b (ι (W l))
                (erase-energy r β o) (ih _ α (erase r β) lm))
             (cong (λ w → E β + 2ℤ * b + w) (sym (W-cast j (W l))))

-- Every nonzero coefficient shifts the doubled energy by twice its exponent
-- plus the doubled energy of its derivative list.
listMode-shift : ∀ {n} l b (α β : State n) → listMode l b α β ≢ 0ℤ →
                 ι (energy α) ≡ ι (energy β) + ι 2 * b + ι (W l)
listMode-shift []      b α β h with indicator-nonzero ((b ≟ 0ℤ) ×-dec (≡-dec _≟B_ α β)) h
... | refl , refl = sym (trans (ℤP.+-identityʳ _) (ℤP.+-identityʳ _))
listMode-shift (j ∷ l) b α β h with add-nonzero h
... | inj₁ hc = create-case j l (listMode-shift l) b α β hc
... | inj₂ ha = delete-case j l (listMode-shift l) b α β (right-factor (signLength (length l)) ha)

-- W of the occupied modes is the doubled energy.
W-modes : ∀ {n} p (x : State n) → W (modesFrom p x) ≡ weightFrom p x
W-modes p []          = refl
W-modes p (false ∷ x) = W-modes (suc p) x
W-modes p (true ∷ x)  = trans (cong (λ t → suc (2 ℕ.* p) ℕ.+ t) (W-modes (suc p) x))
                              (cong (λ u → u ℕ.+ weightFrom (suc p) x) (sym (ℕP.+-comm (2 ℕ.* p) 1)))

blockMode-shift : ∀ {n} (I : State n) b (α β : State n) → blockMode I b α β ≢ 0ℤ →
                  ι (energy α) ≡ ι (energy β) + ι 2 * b + ι (energy I)
blockMode-shift I b α β h =
  trans (listMode-shift (modesFrom 0 I) b α β h)
        (cong (λ w → ι (energy β) + ι 2 * b + ι w) (W-modes 0 I))
