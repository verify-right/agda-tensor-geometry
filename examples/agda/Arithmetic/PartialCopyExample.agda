{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.PartialCopy` over ℕ, checked by `refl`.
--
-- One site leg (alphabet 2) and two spectator legs (alphabet 2), m = 2:
-- U x (y₁,y₂) = 4x + 2y₁ + y₂ + 1. Spectator letters of ⟨2⟩ ⊗ U x are
-- 2ℓ + y with copy label ℓ. The witness maps of `partial-copy-restricts`
-- send ⟨2⟩ ⊗ slices U (labels on all three legs) to slices (⟨2⟩ ⊗ U x)
-- (labels on the spectators only).
--   `agree`      labels (1,1) on the spectators: the entry is U 1 (1,0) = 7;
--   `disagree`   labels (0,1): the entry is 0;
--   `witness-agree`, `witness-disagree`
--                the witness maps applied to the source give the same entries.
module Arithmetic.PartialCopyExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin using (#_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring
open import Tensor.Restriction +-*-commutativeSemiring using (maps)
open import Arithmetic.CopyRestriction +-*-commutativeSemiring using (⟨_⟩⊗_)
open import Arithmetic.CrossingRoute +-*-commutativeSemiring using (slices)
open import Arithmetic.PartialCopy +-*-commutativeSemiring

U : Index (2 ∷ []) → Tensor (2 ∷ 2 ∷ [])
U (x , tt) (a , b , tt) = 4 * toℕ x + 2 * toℕ a + toℕ b + 1

target : Tensor (2 ∷ 4 ∷ 4 ∷ [])
target = slices (2 ∷ []) (λ x → ⟨ 2 ⟩⊗ U x)

agree : target (# 1 , # 3 , # 2 , tt) ≡ 7
agree = refl

disagree : target (# 1 , # 3 , # 0 , tt) ≡ 0
disagree = refl

source : Tensor (4 ∷ 4 ∷ 4 ∷ [])
source = ⟨ 2 ⟩⊗ slices (2 ∷ []) U

restr = partial-copy-restricts {2} (2 ∷ []) U

witness-agree : act (maps restr) source (# 1 , # 3 , # 2 , tt) ≡ 7
witness-agree = refl

witness-disagree : act (maps restr) source (# 1 , # 3 , # 0 , tt) ≡ 0
witness-disagree = refl
