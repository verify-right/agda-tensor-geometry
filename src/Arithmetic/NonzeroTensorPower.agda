{-# OPTIONS --safe --without-K #-}
-- Nonzero entries of positive legwise powers.
--
-- An entry that is not zero remains not zero after multiplication by 1.
-- With no zero divisors, a product of two such entries is again not zero.
-- The index of the kth power that repeats one source index therefore
-- carries the product of that entry with itself, k times, for every
-- positive k. The zeroth power is the constant tensor 1 and is not claimed
-- to be nonzero.
--
-- The absence of zero divisors is the disjunction
-- x · y ≈ 0 ⇒ x ≈ 0 or y ≈ 0. Its constructive use here is that a product
-- of two nonzeros is nonzero.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.NonzeroTensorPower {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (zero; combine)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using ([] ; _∷_ ; map)
open import Data.Nat.Base using (zero; suc; _^_) renaming (_*_ to _×ₙ_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; [_,_]′)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Tensor; Index)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair; module Ops)
open Ops R using (power)

-- The legwise pairing of two indices.
pack : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
pack end tt tt = tt
pack (leg {d = d} {e = e} z) (i , is) (j , js) = combine {d} {e} i j , pack z is js

pack-unpair : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (i : Index ds) (j : Index es) →
  unpair z (pack z i j) ≡ (i , j)
pack-unpair end tt tt = PE.refl
pack-unpair (leg {e = e} z) (i , is) (j , js) =
  PE.cong₂ (λ p q → (proj₁ p , proj₁ q) , (proj₂ p , proj₂ q))
    (remQuot-combine {k = e} i j) (pack-unpair z is js)

-- Repeat one index on every leg of the kth power.
repeat : ∀ {ds} k → Index ds → Index (map (_^ k) ds)
repeat {ds} zero i = ones ds
  where
  ones : ∀ ds → Index (map (_^ zero) ds)
  ones [] = tt
  ones (_ ∷ ds) = zero , ones ds
repeat {ds} (suc k) i = pack (power-step ds k) i (repeat k i)

-- The repeated index reads the source entry times the preceding power.
at : ∀ {ds} (T : Tensor ds) k i →
  power T (suc k) (repeat (suc k) i) ≈ T i * power T k (repeat k i)
at {ds} T k i rewrite pack-unpair (power-step ds k) i (repeat k i) = refl

module Powers (split : ∀ x y → x * y ≈ 0# → (x ≈ 0#) ⊎ (y ≈ 0#)) where

  private
    keep : ∀ x y → ¬ (x ≈ 0#) → ¬ (y ≈ 0#) → ¬ (x * y ≈ 0#)
    keep x y nx ny eq = [ nx , ny ]′ (split x y eq)

  -- Positive powers retain the chosen nonzero entry.
  powered : ∀ {ds} (T : Tensor ds) i → ¬ (T i ≈ 0#) →
    ∀ k → Σ (Index (map (_^ suc k) ds)) (λ j → ¬ (power T (suc k) j ≈ 0#))
  powered T i nz k = repeat (suc k) i , value k
    where
    value : ∀ k → ¬ (power T (suc k) (repeat (suc k) i) ≈ 0#)
    value zero eq = nz (trans (sym (*-identityʳ (T i))) (trans (sym (at T zero i)) eq))
    value (suc k) eq = keep (T i) (power T (suc k) (repeat (suc k) i)) nz (value k)
      (trans (sym (at T (suc k) i)) eq)

  -- One explicit nonzero entry shows that the tensor is not zero.
  present : ∀ {ds} {T : Tensor ds} →
    Σ (Index ds) (λ i → ¬ (T i ≈ 0#)) → ¬ IsZero T
  present (i , nz) z = nz (z i)
