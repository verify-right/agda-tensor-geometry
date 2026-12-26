{-# OPTIONS --safe --without-K #-}
-- Two standard tableaux of the 2 × 2 square that differ by exchanging the entries 1 and 2.
--
--   A = 0 1      B = 0 2
--       2 3          1 3
--
-- (rows as written).  The words 0110 and 1001 lie in the support of both polytabloids, with equal coefficients ±1, so the products v_B·v_A are +1;
-- `witness` returns 0110 for the exchange A → B.  Checked by `refl`; the general statements are
-- `Arithmetic.StandardTableauCommon.common`, `Arithmetic.StandardTableauWitness.witness` and
-- `Arithmetic.StandardTableauPositive.positive`.
module Arithmetic.StandardTableauExchangeExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.Fin.Properties using (all?; _<?_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_,_; proj₁; _×_)
open import Data.Integer.Base as ZB using (+_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (toWitness; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Word; Perm; act; inner)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (rect; box; v; ColumnIncreasing)
open import Arithmetic.SpechtStandard using (StdTab; tab; RowIncreasing)
open import Arithmetic.StandardTableauPaths using (Exchange)
open import Arithmetic.StandardTableauWitness using (witness)

private
  D : ℕ
  D = size (rect 2 2)

-- The entry of each box (c, r) is read off box index 2c + r.
permA : Perm D
permA = record
  { π = λ i → lookup (zero ∷ suc (suc zero) ∷ suc zero ∷ suc (suc (suc zero)) ∷ []) i
  ; π⁻¹ = λ i → lookup (zero ∷ suc (suc zero) ∷ suc zero ∷ suc (suc (suc zero)) ∷ []) i
  ; π⁻¹π = λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl }
  ; ππ⁻¹ = λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl }
  }

permB : Perm D
permB = record { π = λ i → i ; π⁻¹ = λ i → i ; π⁻¹π = λ _ → refl ; ππ⁻¹ = λ _ → refl }

private
  col-dec : ∀ p → Dec (ColumnIncreasing 2 2 p)
  col-dec p = all? (λ c → all? (λ r → all? (λ r′ → (r <? r′) →? (Perm.π p (box c r) <? Perm.π p (box c r′)))))
  row-dec : ∀ p → Dec (RowIncreasing 2 2 p)
  row-dec p = all? (λ r → all? (λ c → all? (λ c′ → (c <? c′) →? (Perm.π p (box c r) <? Perm.π p (box c′ r)))))

A B : StdTab 2 2
A = record { tab = permA ; col-inc = toWitness {a? = col-dec permA} _ ; row-inc = toWitness {a? = row-dec permA} _ }
B = record { tab = permB ; col-inc = toWitness {a? = col-dec permB} _ ; row-inc = toWitness {a? = row-dec permB} _ }

-- The exchange of the entries 1 (box (0,1) of B, box (1,0) of A) and 2.
exchange : Exchange 2 2 A B
exchange = zero , suc zero , suc zero , zero , (λ ()) , refl , refl , rest
  where
  rest : ∀ b → ¬ b ≡ box {2} {2} zero (suc zero) → ¬ b ≡ box {2} {2} (suc zero) zero → Perm.π permB b ≡ Perm.π permA b
  rest zero _ _ = refl
  rest (suc zero) n _ = ⊥-elim (n refl)
  rest (suc (suc zero)) _ n = ⊥-elim (n refl)
  rest (suc (suc (suc zero))) _ _ = refl

w0110 w1001 : Word 2 D
w0110 = zero ∷ suc zero ∷ suc zero ∷ zero ∷ []
w1001 = suc zero ∷ zero ∷ zero ∷ suc zero ∷ []

witness-0110 : proj₁ (witness 2 2 A B exchange) ≡ w0110
witness-0110 = refl

-- Common words: the acted words agree, and the product of the two coefficients is +1.
common-0110 : act permA w0110 ≡ act permB w0110
common-0110 = refl
common-1001 : act permA w1001 ≡ act permB w1001
common-1001 = refl

product-0110 : v 2 2 permB w0110 ZB.* v 2 2 permA w0110 ≡ + 1
product-0110 = refl
product-1001 : v 2 2 permB w1001 ZB.* v 2 2 permA w1001 ≡ + 1
product-1001 = refl

-- The Gram entry is the sum over the two common words.
gram-AB : inner (v 2 2 permB) (v 2 2 permA) ≡ + 2
gram-AB = refl
