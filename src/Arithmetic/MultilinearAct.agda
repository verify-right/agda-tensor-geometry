{-# OPTIONS --safe --without-K #-}
-- The coefficient/evaluation transforms of `Polynomial.MultilinearTransform` as local tensor actions.
-- On n legs of dimension 2, the family (Z, …, Z) with Z = [[1,0],[1,1]] acts on a table c : Vec Bool n → R (read as a
-- tensor via bit ↔ Fin 2) by the zeta transform, and (M, …, M) with M = [[1,0],[−1,1]] by the Möbius transform:
--     zeta c b ≈ act (Z,…,Z) c b,      mobius c b ≈ act (M,…,M) c b.
-- Here Z, M are the one-variable maps (a,b) ↦ (a,a+b) and (u,v) ↦ (u,v−u).  Consequences from `Tensor.Finite`:
-- the transforms compose by `act-comp`, and M·Z = I gives the round trip `mobius∘zeta` again from `act-id`.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultilinearAct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base using (+_)
open import Tensor.Finite commutativeSemiring
open import Arithmetic.TensorInterpolation commutativeSemiring using (uniform; act-iso; act-iso′)
import Relation.Binary.PropositionalEquality as ≡
open import Polynomial.MultilinearTransform R using (zeta; mobius; lo; hi)
open import Polynomial.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Relation.Binary.Reasoning.Setoid setoid

-- The one-variable maps as 2×2 matrices.
Z M : Matrix 2 2
Z fz fz = 1#
Z fz (fs fz) = 0#
Z (fs fz) _ = 1#
M fz fz = 1#
M fz (fs fz) = 0#
M (fs fz) fz = - 1#
M (fs fz) (fs fz) = 1#

bitFin : Bool → Fin 2
bitFin false = fz
bitFin true = fs fz

index : ∀ {n} → Vec Bool n → Index (replicate n 2)
index [] = tt
index (b ∷ bs) = bitFin b , index bs

unindex : ∀ n → Index (replicate n 2) → Vec Bool n
unindex zero tt = []
unindex (suc n) (fz , js) = false ∷ unindex n js
unindex (suc n) (fs fz , js) = true ∷ unindex n js

repMaps : Matrix 2 2 → ∀ n → Maps (replicate n 2) (replicate n 2)
repMaps = uniform

table : ∀ {n} → (Vec Bool n → Carrier) → Tensor (replicate n 2)
table {n} c i = c (unindex n i)

-- One leg of dimension 2 unfolds to a two-term sum.
act-step : ∀ {es ds} (A : Matrix 2 2) (As : Maps es ds) (T : Tensor (2 ∷ ds)) j js →
  act (A ∷ As) T (j , js) ≈ A j fz * act As (tail-at T fz) js + A j (fs fz) * act As (tail-at T (fs fz)) js
act-step A As T j js = +-cong refl (+-identityʳ _)

zeta-act : ∀ n (c : Vec Bool n → Carrier) b → zeta c b ≈ act (repMaps Z n) (table c) (index b)
zeta-act zero c [] = refl
zeta-act (suc n) c (false ∷ b) = begin
  zeta (lo c) b
    ≈⟨ zeta-act n (lo c) b ⟩
  act (repMaps Z n) (table (lo c)) (index b)
    ≈⟨ sym (trans (act-step Z (repMaps Z n) (table c) fz (index b))
         (trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _))) ⟩
  act (repMaps Z (suc n)) (table c) (index (false ∷ b)) ∎
zeta-act (suc n) c (true ∷ b) = begin
  zeta (lo c) b + zeta (hi c) b
    ≈⟨ +-cong (zeta-act n (lo c) b) (zeta-act n (hi c) b) ⟩
  act (repMaps Z n) (table (lo c)) (index b) + act (repMaps Z n) (table (hi c)) (index b)
    ≈⟨ sym (trans (act-step Z (repMaps Z n) (table c) (fs fz) (index b))
         (+-cong (*-identityˡ _) (*-identityˡ _))) ⟩
  act (repMaps Z (suc n)) (table c) (index (true ∷ b)) ∎

mobius-act : ∀ n (c : Vec Bool n → Carrier) b → mobius c b ≈ act (repMaps M n) (table c) (index b)
mobius-act zero c [] = refl
mobius-act (suc n) c (false ∷ b) = begin
  mobius (lo c) b
    ≈⟨ mobius-act n (lo c) b ⟩
  act (repMaps M n) (table (lo c)) (index b)
    ≈⟨ sym (trans (act-step M (repMaps M n) (table c) fz (index b))
         (trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _))) ⟩
  act (repMaps M (suc n)) (table c) (index (false ∷ b)) ∎
mobius-act (suc n) c (true ∷ b) = begin
  mobius (hi c) b - mobius (lo c) b
    ≈⟨ +-cong (mobius-act n (hi c) b) (-‿cong (mobius-act n (lo c) b)) ⟩
  X₁ - X₀
    ≈⟨ solve 2 (λ x₀ x₁ → x₁ :+ :- x₀ := (:- con (+ 1)) :* x₀ :+ con (+ 1) :* x₁) refl X₀ X₁ ⟩
  (- 1#) * X₀ + 1# * X₁
    ≈⟨ sym (act-step M (repMaps M n) (table c) (fs fz) (index b)) ⟩
  act (repMaps M (suc n)) (table c) (index (true ∷ b)) ∎
  where X₀ = act (repMaps M n) (table (lo c)) (index b)
        X₁ = act (repMaps M n) (table (hi c)) (index b)

------------------------------------------------------------------------
-- Round trips from the general statement `Arithmetic.TensorInterpolation.act-iso`.

ZM : Z · M ≋ I {2}
ZM fz fz = trans (+-cong (*-identityˡ _) (trans (+-identityʳ _) (zeroˡ _))) (+-identityʳ _)
ZM fz (fs fz) = trans (+-cong (zeroʳ _) (trans (+-identityʳ _) (zeroˡ _))) (+-identityʳ _)
ZM (fs fz) fz = trans (+-cong (*-identityˡ _) (trans (+-identityʳ _) (*-identityˡ _))) (-‿inverseʳ 1#)
ZM (fs fz) (fs fz) = trans (+-cong (*-identityˡ _) (trans (+-identityʳ _) (*-identityˡ _))) (+-identityˡ _)

MZ : M · Z ≋ I {2}
MZ fz fz = trans (+-cong (*-identityˡ _) (trans (+-identityʳ _) (zeroˡ _))) (+-identityʳ _)
MZ fz (fs fz) = trans (+-cong (zeroʳ _) (trans (+-identityʳ _) (zeroˡ _))) (+-identityʳ _)
MZ (fs fz) fz = trans (+-cong (*-identityʳ _) (trans (+-identityʳ _) (*-identityˡ _))) (-‿inverseˡ 1#)
MZ (fs fz) (fs fz) = trans (+-cong (zeroʳ _) (trans (+-identityʳ _) (*-identityˡ _))) (+-identityˡ _)

index-unindex : ∀ n (i : Index (replicate n 2)) → index (unindex n i) ≡.≡ i
index-unindex zero tt = ≡.refl
index-unindex (suc n) (fz , js) = ≡.cong (fz ,_) (index-unindex n js)
index-unindex (suc n) (fs fz , js) = ≡.cong (fs fz ,_) (index-unindex n js)

unindex-index : ∀ {n} (b : Vec Bool n) → unindex n (index b) ≡.≡ b
unindex-index [] = ≡.refl
unindex-index (false ∷ b) = ≡.cong (false ∷_) (unindex-index b)
unindex-index (true ∷ b) = ≡.cong (true ∷_) (unindex-index b)

-- Round trip zeta∘mobius, from `act-iso` with L = Z, N = M (compare the direct recursion `Polynomial.MultilinearTransform.zeta∘mobius`).
zeta∘mobius-act : ∀ n (w : Vec Bool n → Carrier) b → zeta (mobius w) b ≈ w b
zeta∘mobius-act n w b = begin
  zeta (mobius w) b
    ≈⟨ zeta-act n (mobius w) b ⟩
  act (repMaps Z n) (table (mobius w)) (index b)
    ≈⟨ act-cong (≋ᵐ-refl {As = repMaps Z n}) (λ i → trans (mobius-act n w (unindex n i)) (≡.subst (λ j → act (repMaps M n) (table w) j ≈ act (repMaps M n) (table w) i) (≡.sym (index-unindex n i)) refl)) (index b) ⟩
  act (repMaps Z n) (act (repMaps M n) (table w)) (index b)
    ≈⟨ act-iso Z M ZM MZ n (table w) (index b) ⟩
  table w (index b)
    ≈⟨ reflexive (≡.cong w (unindex-index b)) ⟩
  w b ∎
