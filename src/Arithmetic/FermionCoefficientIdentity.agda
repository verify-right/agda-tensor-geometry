{-# OPTIONS --safe --without-K #-}
-- From the Laurent crossing identity to the weighted coefficient identity.
--
-- Fix n modes. For nonempty states i, j of equal degree, states α, β and an exponent s let
--   L = order (E i) (E j),   ε = (−1)^(|i||j|),   E = doubled energy,
--   S i j α β = (1 − T)^L · ( (A_i B_j)_{αβ} − ε (B_j A_i)_{αβ} )     (a Laurent polynomial),
-- where A_i, B_j are the normal blocks of the two fields (`FermionCoeffSupercomm`).
--
--   `Crossing`            coef (S i j α β) s ≡ pairing i j · δ(α,β) when E α = E β.
--   `truncated-identity`  pairing i j · δ(α,β) ≡ truncatedRhs i j α β ε s L, for all α, β
--                         (`FermionCoeffSupercomm.coeff-supercomm`, and 0 = 0 when E α ≠ E β).
--   `coefficient-identity`  for energy bounds E α, E β ≤ E, E i, E j ≤ H:
--       pairing i j · δ(α,β) ≡ Σ_{a ≤ H} multiplier L a ·
--          ( Σ_{k ∈ enumℤ (E+H+2s)} blockMode i (−s−1−L+a) α k · blockMode j (s−a) k β
--          − ε Σ_{k ∈ enumℤ (E+H−2s)} blockMode j (s−a) α k · blockMode i (−s−1−L+a) k β ).
--   `coefficient-identity-lookup` writes the two k-sums over `Fin (length (enumℤ B))`.
--
-- The k-sums of `truncatedRhs` run over all of `State n`. A term is nonzero only if the energy
-- shift `blockMode-shift` fits, which bounds E k by E+H+2s (resp. E+H−2s); hence the sums
-- restrict to `enumerate`.
--
-- Source: constructive counterpart of `Fermion.truncatedIdentity_of_laurent`
-- (FermionExtract.lean), `Fermion.TruncatedIdentity` and `Fermion.coefficientIdentity_of_truncated`
-- (FermionCutoff.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionCutoff.lean
-- Differences from the Lean: the filter `∀ᶠ N in atTop` is the fixed number n of modes. `Crossing`
-- quantifies over all states of `State n`, the explicit form of "eventually the states fit in
-- State N" (states of fewer modes are padded with unoccupied modes). Lean `Label H` is
-- `0 < degree i`, `energy i ≤ H`. States of energy ≤ B are `enumerate B`; a negative B gives [].
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
module Arithmetic.FermionCoefficientIdentity (n : ℕ) where

import Data.Nat.Properties as ℕP
import Data.Nat.DivMod as ℕD
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Vec.Properties using (≡-dec)
open import Data.Bool.Properties using () renaming (_≟_ to _≟B_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; 0ℤ; 1ℤ; -1ℤ; _+_; _*_; -_; _-_; _≤_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Integer.Base using (_^_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Laurent
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Base
open import Arithmetic.FermionBasis using (State; degree)
open import Algebra.LinearEndomorphism laurentRing (State n)
open import Arithmetic.FermionEnergy using (energy; enumerate; allStates)
open import Arithmetic.FermionModes using (ι; modesFrom; blockMode; blockMode-shift; indicator; signLength; right-factor)
open import Arithmetic.FermionOrder using (order; two-mul-order-add)
open import Arithmetic.FermionClear using (multiplier; multiplier-above)
open import Arithmetic.FermionLaurentActions using (lz)
open import Arithmetic.FermionLaurentFields n using (mat; nrm)
open import Arithmetic.FermionCoeffSupercomm n using (sumS; sumS-cong; sumS-zero; powL; truncatedRhs; coeff-supercomm)
open import Arithmetic.FermionEnergyInverse using (pairing-states)
open import Polynomial.BoundedSum ℤP.+-*-commutativeRing using (sumN; sumN-cong; sumN-zero; sumN-ext)
import Arithmetic.LabelEnumeration as LE
open LE ℤP.+-*-commutativeRing using (sumList; sumList-++; sumList-map; sum-lookup)

------------------------------------------------------------------------
-- The statements

δˢ : State n → State n → ℤ
δˢ α β = indicator (≡-dec _≟B_ α β)

-- The Lean pairing, as the block-diagonal Pascal pairing on states.
pairing : State n → State n → ℤ
pairing = pairing-states {n} 0

ε : State n → State n → ℤ
ε i j = signLength (degree i ℕ.* degree j)

-- The cleared supercommutator entry.
supercomm : (i j α β : State n) → Laurent
supercomm i j α β = powL (order (energy i) (energy j)) ⊛
  (mat (nrm false (modesFrom 0 i) *ᴸ nrm true (modesFrom 0 j)) α β
   ++ negL (lz (ε i j) ⊛ mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β))

-- Lean `LaurentCrossingIdentity`, with n modes.
Crossing : Set
Crossing = ∀ (i j α β : State n) → 0 < degree i → degree i ≡ degree j →
  ι (energy α) ≡ ι (energy β) → ∀ s → coef (supercomm i j α β) s ≡ pairing i j * δˢ α β

-- Lean `TruncatedIdentity`.
Truncated : Set
Truncated = ∀ (i j α β : State n) → 0 < degree i → degree i ≡ degree j → ∀ s →
  pairing i j * δˢ α β ≡ truncatedRhs i j α β (ε i j) s (order (energy i) (energy j))

-- The states of energy ≤ B (none for negative B).
enumℤ : ℤ → List (State n)
enumℤ (+ b)    = enumerate b
enumℤ -[1+ _ ] = []

-- Lean `CoefficientIdentity` for a mode matrix Y and a pairing C.
CoefficientIdentity : (C : State n → State n → ℤ) (Y : State n → ℤ → State n → State n → ℤ) → Set
CoefficientIdentity C Y = ∀ (H E : ℕ) (s : ℤ) (i j α β : State n) →
  0 < degree i → degree i ≡ degree j → energy i ℕ.≤ H → energy j ℕ.≤ H →
  energy α ℕ.≤ E → energy β ℕ.≤ E →
  C i j * δˢ α β ≡
    sumN (suc H) (λ a → multiplier (order (energy i) (energy j)) a *
      (sumList (λ k → Y i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) α k * Y j (s - ι a) k β)
         (enumℤ (ι E + ι H + (ι 2 * s)))
       - ε i j * sumList (λ k → Y j (s - ι a) α k * Y i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) k β)
         (enumℤ (ι E + ι H - (ι 2 * s)))))

------------------------------------------------------------------------
-- (2) Crossing gives the truncated identity

private
  pair-zero : ∀ (x y : ℤ) → (x ≢ 0ℤ → y ≢ 0ℤ → ⊥) → x * y ≡ 0ℤ
  pair-zero x y f with x ℤP.≟ 0ℤ | y ℤP.≟ 0ℤ
  ... | yes e | _     = trans (cong (_* y) e) (ℤP.*-zeroˡ y)
  ... | no nx | yes e = trans (cong (x *_) e) (ℤP.*-zeroʳ x)
  ... | no nx | no ny = ⊥-elim (f nx ny)

  -- Energy bookkeeping for one term, in the abstract.
  arithA : ∀ (Eα Eβ Ek Ei Ej s L a : ℤ) → (+ 2) * L + (+ 2) ≡ Ei + Ej →
    Eα ≡ Ek + (+ 2) * (- s - 1ℤ - L + a) + Ei → Ek ≡ Eβ + (+ 2) * (s - a) + Ej → Eα ≡ Eβ
  arithA Eα Eβ Ek Ei Ej s L a hL e1 e2 =
    trans (trans e1 (cong (λ t → t + (+ 2) * (- s - 1ℤ - L + a) + Ei) e2))
      (trans (solve 6 (λ Eβ Ei Ej s L a → Eβ :+ con (+ 2) :* (s :- a) :+ Ej :+ con (+ 2) :* ((:- s :- con 1ℤ) :- L :+ a) :+ Ei
                      := Eβ :+ (Ei :+ Ej) :- (con (+ 2) :* L :+ con (+ 2))) refl Eβ Ei Ej s L a)
        (trans (cong (λ t → Eβ + t - ((+ 2) * L + (+ 2))) (sym hL))
          (solve 2 (λ b x → b :+ x :- x := b) refl Eβ ((+ 2) * L + (+ 2)))))
    where open +-*-Solver

  arithB : ∀ (Eα Eβ Ek Ei Ej s L a : ℤ) → (+ 2) * L + (+ 2) ≡ Ei + Ej →
    Eα ≡ Ek + (+ 2) * (s - a) + Ej → Ek ≡ Eβ + (+ 2) * (- s - 1ℤ - L + a) + Ei → Eα ≡ Eβ
  arithB Eα Eβ Ek Ei Ej s L a hL e1 e2 =
    trans (trans e1 (cong (λ t → t + (+ 2) * (s - a) + Ej) e2))
      (trans (solve 6 (λ Eβ Ei Ej s L a → Eβ :+ con (+ 2) :* ((:- s :- con 1ℤ) :- L :+ a) :+ Ei :+ con (+ 2) :* (s :- a) :+ Ej
                      := Eβ :+ (Ei :+ Ej) :- (con (+ 2) :* L :+ con (+ 2))) refl Eβ Ei Ej s L a)
        (trans (cong (λ t → Eβ + t - ((+ 2) * L + (+ 2))) (sym hL))
          (solve 2 (λ b x → b :+ x :- x := b) refl Eβ ((+ 2) * L + (+ 2)))))
    where open +-*-Solver

  hL-of : ∀ (i j : State n) → degree i ≡ degree j → 0 < degree i →
    (+ 2) * ι (order (energy i) (energy j)) + (+ 2) ≡ ι (energy i) + ι (energy j)
  hL-of = two-mul-order-add

  termA-zero : ∀ (i j α β k : State n) (s : ℤ) (a : ℕ) → degree i ≡ degree j → 0 < degree i →
    ¬ (ι (energy α) ≡ ι (energy β)) →
    blockMode i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) α k * blockMode j (s - ι a) k β ≡ 0ℤ
  termA-zero i j α β k s a hd pos ne =
    pair-zero (blockMode i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) α k) (blockMode j (s - ι a) k β)
      (λ x y → ne (arithA (ι (energy α)) (ι (energy β)) (ι (energy k)) (ι (energy i)) (ι (energy j)) s
           (ι (order (energy i) (energy j))) (ι a) (hL-of i j hd pos)
           (blockMode-shift i _ α k x) (blockMode-shift j _ k β y)))

  termB-zero : ∀ (i j α β k : State n) (s : ℤ) (a : ℕ) → degree i ≡ degree j → 0 < degree i →
    ¬ (ι (energy α) ≡ ι (energy β)) →
    blockMode j (s - ι a) α k * blockMode i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) k β ≡ 0ℤ
  termB-zero i j α β k s a hd pos ne =
    pair-zero (blockMode j (s - ι a) α k) (blockMode i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) k β)
      (λ x y → ne (arithB (ι (energy α)) (ι (energy β)) (ι (energy k)) (ι (energy i)) (ι (energy j)) s
           (ι (order (energy i) (energy j))) (ι a) (hL-of i j hd pos)
           (blockMode-shift j _ α k x) (blockMode-shift i _ k β y)))

  -- Unequal energies: both products vanish.
  rhs-zero : ∀ (i j α β : State n) (s : ℤ) → degree i ≡ degree j → 0 < degree i →
    ¬ (ι (energy α) ≡ ι (energy β)) →
    truncatedRhs i j α β (ε i j) s (order (energy i) (energy j)) ≡ 0ℤ
  rhs-zero i j α β s hd pos ne = sumN-zero (suc L) _ (λ a _ →
    trans (cong (multiplier L a *_)
        (trans (cong₂ _-_ (sumS-zero (λ k → termA-zero i j α β k s a hd pos ne))
                          (cong (ε i j *_) (sumS-zero (λ k → termB-zero i j α β k s a hd pos ne))))
               (cong (λ x → 0ℤ - x) (ℤP.*-zeroʳ (ε i j)))))
      (ℤP.*-zeroʳ (multiplier L a)))
    where L = order (energy i) (energy j)

  -- Equal energies and unequal states.
  δ-off : ∀ (α β : State n) → ¬ (ι (energy α) ≡ ι (energy β)) → δˢ α β ≡ 0ℤ
  δ-off α β ne = off (≡-dec _≟B_ α β)
    where
      off : (d : Dec (α ≡ β)) → indicator d ≡ 0ℤ
      off (yes refl) = ⊥-elim (ne refl)
      off (no _)     = refl

-- Lean `truncatedIdentity_of_laurent`.
truncated-identity : Crossing → Truncated
truncated-identity cr i j α β pos hd s = go (ι (energy α) ℤP.≟ ι (energy β))
  where
    go : Dec (ι (energy α) ≡ ι (energy β)) → _
    go (yes e) = trans (sym (cr i j α β pos hd e s))
      (coeff-supercomm i j α β (order (energy i) (energy j)) (ε i j) s e (hL-of i j hd pos))
    go (no ne) = trans (trans (cong (λ x → pairing i j * x) (δ-off α β ne)) (ℤP.*-zeroʳ (pairing i j)))
                       (sym (rhs-zero i j α β s hd pos ne))

------------------------------------------------------------------------
-- (3) Restriction of the k-sums to the states of bounded energy

private
  zero-or : ∀ (x : ℤ) → Dec (x ≡ 0ℤ) → (x ≢ 0ℤ → ⊥) → x ≡ 0ℤ
  zero-or x (yes e) _ = e
  zero-or x (no h)  f = ⊥-elim (f h)

  sumList-zero : ∀ {A : Set} (F : A → ℤ) (xs : List A) → (∀ x → F x ≡ 0ℤ) → sumList F xs ≡ 0ℤ
  sumList-zero F []       e = refl
  sumList-zero F (x ∷ xs) e = trans (cong₂ _+_ (e x) (sumList-zero F xs e)) refl

  -- Dropping the points where F vanishes does not change the sum.
  sumList-filter : ∀ {A : Set} {Q : A → Set} (Q? : ∀ x → Dec (Q x)) (F : A → ℤ) (xs : List A) →
    (∀ x → F x ≢ 0ℤ → Q x) → sumList F (filter Q? xs) ≡ sumList F xs
  sumList-filter Q? F []       h = refl
  sumList-filter Q? F (x ∷ xs) h with Q? x
  ... | yes q = cong (λ t → F x + t) (sumList-filter Q? F xs h)
  ... | no ¬q = trans (sumList-filter Q? F xs h)
    (sym (trans (cong (λ t → t + sumList F xs) (zero-or (F x) (F x ℤP.≟ 0ℤ) (λ nz → ¬q (h x nz))))
                (ℤP.+-identityˡ _)))

  sumS-list : ∀ {m} (F : State m → ℤ) → sumS F ≡ sumList F (allStates m)
  sumS-list {zero}  F = sym (ℤP.+-identityʳ (F []))
  sumS-list {suc m} F = trans (cong₂ _+_ (sumS-list (λ x → F (true ∷ x))) (sumS-list (λ x → F (false ∷ x))))
    (trans (ℤP.+-comm (sumList (λ x → F (true ∷ x)) (allStates m)) (sumList (λ x → F (false ∷ x)) (allStates m)))
      (sym (trans (sumList-++ F (map (false ∷_) (allStates m)) (map (true ∷_) (allStates m)))
        (cong₂ _+_ (sumList-map F (false ∷_) (allStates m)) (sumList-map F (true ∷_) (allStates m))))))

  -- A sum over State n whose support has energy ≤ B is the sum over `enumℤ B`.
  restrict : ∀ (F : State n → ℤ) (B : ℤ) → (∀ k → F k ≢ 0ℤ → ι (energy k) ≤ B) →
    sumS F ≡ sumList F (enumℤ B)
  restrict F (+ b) h = trans (sumS-list F)
    (sym (sumList-filter (λ x → energy x ℕP.≤? b) F (allStates n) (λ k nz → ℤP.drop‿+≤+ (h k nz))))
  restrict F -[1+ m ] h = sumS-zero (λ k → zero-or (F k) (F k ℤP.≟ 0ℤ) (λ nz → absurd (h k nz)))
    where absurd : ∀ {e} → + e ≤ -[1+ m ] → ⊥
          absurd ()

  neg-nonpos : ∀ (x : ℤ) (m : ℕ) → x ≡ + m → - x ≤ 0ℤ
  neg-nonpos x m refl = ℤP.neg-≤-pos

  -- Ek = Eβ + c + Ei + t with c ≤ 0 bounds Ek by E + H + t.
  bound : ∀ (Ek Eβ Ei E H t c : ℤ) → c ≤ 0ℤ → Ek ≡ Eβ + c + Ei + t → Eβ ≤ E → Ei ≤ H → Ek ≤ E + H + t
  bound Ek Eβ Ei E H t c cle e hβ hi = begin
    Ek               ≡⟨ e ⟩
    Eβ + c + Ei + t  ≤⟨ ℤP.+-mono-≤ (ℤP.+-mono-≤ (ℤP.+-mono-≤ hβ cle) hi) ℤP.≤-refl ⟩
    E + 0ℤ + H + t   ≡⟨ cong (λ x → x + H + t) (ℤP.+-identityʳ E) ⟩
    E + H + t        ∎
    where open ℤP.≤-Reasoning

  ι≤ : ∀ {a b} → a ℕ.≤ b → ι a ≤ ι b
  ι≤ = ℤ.+≤+

  boundA : ∀ (j β k : State n) (E H : ℕ) (s : ℤ) (a : ℕ) → blockMode j (s - ι a) k β ≢ 0ℤ →
    energy β ℕ.≤ E → energy j ℕ.≤ H → ι (energy k) ≤ ι E + ι H + (ι 2 * s)
  boundA j β k E H s a nz hβ hj = bound (ι (energy k)) (ι (energy β)) (ι (energy j)) (ι E) (ι H) (ι 2 * s)
    (- (ι 2 * ι a)) (neg-nonpos _ (2 ℕ.* a) (sym (ℤP.pos-* 2 a)))
    (trans (blockMode-shift j (s - ι a) k β nz)
      (solve 4 (λ Eβ Ej s a → Eβ :+ con (+ 2) :* (s :- a) :+ Ej := Eβ :+ (:- (con (+ 2) :* a)) :+ Ej :+ con (+ 2) :* s)
         refl (ι (energy β)) (ι (energy j)) s (ι a)))
    (ι≤ hβ) (ι≤ hj)
    where open +-*-Solver

  boundB : ∀ (i β k : State n) (E H L : ℕ) (s : ℤ) (a d : ℕ) → a ℕ.+ d ≡ L →
    blockMode i (- s - 1ℤ - ι L + ι a) k β ≢ 0ℤ →
    energy β ℕ.≤ E → energy i ℕ.≤ H → ι (energy k) ≤ ι E + ι H - (ι 2 * s)
  boundB i β k E H L s a d refl nz hβ hi = bound (ι (energy k)) (ι (energy β)) (ι (energy i)) (ι E) (ι H) (- (ι 2 * s))
    (- (ι (2 ℕ.* d ℕ.+ 2))) (neg-nonpos _ (2 ℕ.* d ℕ.+ 2) refl)
    (trans (blockMode-shift i _ k β nz)
      (trans (solve 5 (λ Eβ Ei s a d → Eβ :+ con (+ 2) :* (:- s :- con 1ℤ :- (a :+ d) :+ a) :+ Ei
                         := Eβ :+ (:- (con (+ 2) :* d :+ con (+ 2))) :+ Ei :+ (:- (con (+ 2) :* s)))
               refl (ι (energy β)) (ι (energy i)) s (ι a) (ι d))
        (cong (λ c → ι (energy β) + (- c) + ι (energy i) + (- (ι 2 * s))) (sym (nat2 d)))))
    (ι≤ hβ) (ι≤ hi)
    where open +-*-Solver
          nat2 : ∀ d → ι (2 ℕ.* d ℕ.+ 2) ≡ ι 2 * ι d + ι 2
          nat2 d = trans (ℤP.pos-+ (2 ℕ.* d) 2) (cong (λ x → x + ι 2) (ℤP.pos-* 2 d))

  order-≤ : ∀ x y H → x ℕ.≤ H → y ℕ.≤ H → order x y ℕ.≤ H
  order-≤ x y H hx hy = ℕP.≤-trans (ℕP.m∸n≤m ((x ℕ.+ y) ℕ./ 2) 1)
    (ℕP.≤-trans (ℕD./-monoˡ-≤ 2 (ℕP.+-mono-≤ hx (ℕP.≤-trans hy (ℕP.≤-reflexive (sym (ℕP.+-identityʳ H))))))
      (ℕP.≤-reflexive (trans (cong (λ z → z ℕ./ 2) (ℕP.*-comm 2 H)) (ℕD.m*n/n≡m H 2))))

------------------------------------------------------------------------
-- The weighted coefficient identity

-- Lean `coefficientIdentity_of_truncated`, composed with `truncatedIdentity_of_laurent`.
coefficient-identity : Crossing → CoefficientIdentity pairing blockMode
coefficient-identity cr H E s i j α β pos hd hi hj hα hβ =
  trans (truncated-identity cr i j α β pos hd s) (trans step1 (sym step2))
  where
    L = order (energy i) (energy j)
    FA FB : ℕ → State n → ℤ
    FA a k = blockMode i (- s - 1ℤ - ι L + ι a) α k * blockMode j (s - ι a) k β
    FB a k = blockMode j (s - ι a) α k * blockMode i (- s - 1ℤ - ι L + ι a) k β
    X : ℕ → ℤ
    X a = sumList (FA a) (enumℤ (ι E + ι H + (ι 2 * s))) - ε i j * sumList (FB a) (enumℤ (ι E + ι H - (ι 2 * s)))
    fS fL : ℕ → ℤ
    fS a = multiplier L a * (sumS (FA a) - ε i j * sumS (FB a))
    fL a = multiplier L a * X a
    term : ∀ a → a ℕ.≤ L → fS a ≡ fL a
    term a a≤L with ℕP.m≤n⇒∃[o]m+o≡n a≤L
    ... | d , ad = cong (multiplier L a *_) (cong₂ _-_
      (restrict (FA a) (ι E + ι H + (ι 2 * s)) (λ k nz → boundA j β k E H s a (right-factor (blockMode i (- s - 1ℤ - ι L + ι a) α k) nz) hβ hj))
      (cong (ε i j *_) (restrict (FB a) (ι E + ι H - (ι 2 * s))
        (λ k nz → boundB i β k E H L s a d ad (right-factor (blockMode j (s - ι a) α k) nz) hβ hi))))
    step1 : sumN (suc L) fS ≡ sumN (suc L) fL
    step1 = sumN-cong (suc L) {fS} {fL} (λ a a< → term a (ℕP.≤-pred a<))
    step2 : sumN (suc H) fL ≡ sumN (suc L) fL
    step2 = sumN-ext (suc L) (suc H) fL (ℕ.s≤s (order-≤ _ _ H hi hj))
      (λ a le _ → trans (cong (λ x → x * X a) (multiplier-above L a le)) (ℤP.*-zeroˡ (X a)))

------------------------------------------------------------------------
-- The k-sums over `Fin (length (enumℤ B))`

private module ZM = Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing)

-- `CoefficientIdentity` with the states of `enumℤ B` indexed by Fin.
CoefficientIdentityLookup : (C : State n → State n → ℤ) (Y : State n → ℤ → State n → State n → ℤ) → Set
CoefficientIdentityLookup C Y = ∀ (H E : ℕ) (s : ℤ) (i j α β : State n) →
  0 < degree i → degree i ≡ degree j → energy i ℕ.≤ H → energy j ℕ.≤ H →
  energy α ℕ.≤ E → energy β ℕ.≤ E →
  C i j * δˢ α β ≡
    sumN (suc H) (λ a → multiplier (order (energy i) (energy j)) a *
      (ZM.sum {length (enumℤ (ι E + ι H + (ι 2 * s)))}
         (λ k → Y i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) α (lookup (enumℤ (ι E + ι H + (ι 2 * s))) k)
              * Y j (s - ι a) (lookup (enumℤ (ι E + ι H + (ι 2 * s))) k) β)
       - ε i j * ZM.sum {length (enumℤ (ι E + ι H - (ι 2 * s)))}
         (λ k → Y j (s - ι a) α (lookup (enumℤ (ι E + ι H - (ι 2 * s))) k)
              * Y i (- s - 1ℤ - ι (order (energy i) (energy j)) + ι a) (lookup (enumℤ (ι E + ι H - (ι 2 * s))) k) β)))

coefficient-identity-lookup : ∀ {C Y} → CoefficientIdentity C Y → CoefficientIdentityLookup C Y
coefficient-identity-lookup {C} {Y} ci H E s i j α β pos hd hi hj hα hβ =
  trans (ci H E s i j α β pos hd hi hj hα hβ)
    (sumN-cong (suc H) {f} {g} (λ a _ → cong (multiplier L a *_) (cong₂ _-_ (sym (sum-lookup _ xs)) (cong (ε i j *_) (sym (sum-lookup _ ys))))))
  where
    L = order (energy i) (energy j)
    xs = enumℤ (ι E + ι H + (ι 2 * s))
    ys = enumℤ (ι E + ι H - (ι 2 * s))
    f g : ℕ → ℤ
    f a = multiplier L a *
      (sumList (λ k → Y i (- s - 1ℤ - ι L + ι a) α k * Y j (s - ι a) k β) xs
       - ε i j * sumList (λ k → Y j (s - ι a) α k * Y i (- s - 1ℤ - ι L + ι a) k β) ys)
    g a = multiplier L a *
      (ZM.sum {length xs} (λ k → Y i (- s - 1ℤ - ι L + ι a) α (lookup xs k) * Y j (s - ι a) (lookup xs k) β)
       - ε i j * ZM.sum {length ys} (λ k → Y j (s - ι a) α (lookup ys k) * Y i (- s - 1ℤ - ι L + ι a) (lookup ys k) β))
