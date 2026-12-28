{-# OPTIONS --safe --without-K #-}
-- Padding across different local dimensions, with the original copy
-- count, height ceiling and error exponent at each level.
module Arithmetic.DyadicPadding where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Arithmetic.HeightBoundedRestrictionEntry using (CS)
open import Arithmetic.HeightBoundedRestriction using (HtRestricts)
open import Arithmetic.DyadicRestriction using (copies; Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps; copies-act; copies-cong)
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (Sel-pres)
open import Arithmetic.DyadicRestrictionTrans using (act-split)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts)
open import Arithmetic.RestrictionPower CS using (power-maps; power-cong; act-power)
open import Arithmetic.DyadicSelectorHeight
open import Arithmetic.DyadicComparison
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; restricts-trans)
open import Tensor.Legwise using (module Ops)
open Ops CS using (power)

private variable
  ds es fs gs : Shape
  h p q e : ℕ

transport-level : {X : Tensor ds} {X′ : Tensor es} {Y : Tensor fs} {Y′ : Tensor gs} →
  SelRestricts X X′ → ColRestricts Y′ Y → Level h p q e X Y → Level h p q e X′ Y′
transport-level {e = e} {X} {Y = Y} {Y′} (restricts A a , rows) (restricts B b , cols)
  (level m cap P G L (r , ht) g l split) =
  level m cap (act A P) (act A G) (act A L)
    (restricts-trans (restricts-trans
      (restricts (copiesMaps m B) (λ i → trans (copies-act m B Y′ i) (copies-cong m b i))) r)
      (restricts A (λ _ → refl)) , select-rows rows (select-columns ht (columns-copies m cols)))
    (Sel-pres (Div2 e) (Div2-zero e) rows g)
    (Sel-pres (Small e) (Small-zero e) rows l)
    (λ i → trans (sym (a i)) (act-split A {X} {P} {G} {L} split i))

transport-tests : {X : Tensor ds} {X′ : Tensor es} {Y : Tensor fs} {Y′ : Tensor gs} →
  SelRestricts X X′ → ColRestricts Y′ Y → Tests X Y → Tests X′ Y′
transport-tests {X = X} {Y′ = Y′} (restricts A a , rows) (restricts B b , cols) t p q c
  with t p q c
... | K , N , f = K , N , λ n le → transport-level
  (restricts (power-maps A n) (λ i → trans (act-power A X n i) (power-cong a n i)) , rows-power n rows)
  (restricts (power-maps B n) (λ i → trans (act-power B Y′ n i) (power-cong b n i)) , columns-power n cols)
  (f n le)

-- The common space is the direct sum of the two local spaces.
-- X occupies the first coordinates and Y the last.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base using (Fin; _↑ʳ_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ)
open import Data.Rational.Base as Q using (0ℚ)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)
open import Matrix.Identity (CommutativeSemiring.semiring CS) using (I-sym)
open import Arithmetic.DyadicRestrictionCoc using (rowOf; I-↑ʳ-↑ˡ; I-↑ʳ-↑ʳ)
open import Arithmetic.DyadicRestrictionCopies using (rightMat; rightMat-↑ˡ; rightMat-↑ʳ)
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (SelMaps-left)
open import Arithmetic.DyadicDirectProjection using (SelRestricts-projL)
open import Arithmetic.DirectEntry CS using (inrLegs; direct-inr)
open import Tensor.Reindex CS using (graph; restricts-along)
open import Tensor.Legwise using (Zip; end; leg)
open Ops CS using (direct; left; right)
open import Tensor.Zero CS using (Z; act-zero)
open import Arithmetic.DyadicRestriction using (_⪯M_; TwoPoints)
open import Arithmetic.DyadicEntryHeight using (EntryDyadic)

private
  project : (z : Zip _+_ ds es fs) → Columns (graph (inrLegs z))
  project end = []
  project (leg {d} {e} z) = col ∷ project z
    where
    col : Col (λ (i : Fin e) j → I (d ↑ʳ i) j)
    col = fin-cases d e (λ j → Σ _ λ o → ∀ i → I (d ↑ʳ i) j ≡ rowOf o i)
      (λ a → nothing , λ i → I-↑ʳ-↑ˡ d a i)
      (λ b → just b , λ i → trans (I-↑ʳ-↑ʳ d i b) (I-sym i b))

  include-right : (z : Zip _+_ ds es fs) → Columns (right z)
  include-right end = []
  include-right (leg {d} {e} z) = col ∷ include-right z
    where
    col : Col (rightMat d e)
    col j = just (d ↑ʳ j) , fin-cases d e (λ i → rightMat d e i j ≡ I (d ↑ʳ j) i)
      (λ a → trans (rightMat-↑ˡ d e a j) (sym (I-↑ʳ-↑ˡ d a j)))
      (λ b → trans (rightMat-↑ʳ d e b j) (trans (I-sym b j) (sym (I-↑ʳ-↑ʳ d j b))))

module Padding {d e ds es fs} (z : Zip _+_ ds es fs)
  (X : Tensor (d ∷ ds)) (Y : Tensor (e ∷ es)) where

  private
    w : Zip _+_ (d ∷ ds) (e ∷ es) ((d + e) ∷ fs)
    w = leg z

  padX padY : Tensor ((d + e) ∷ fs)
  padX = direct w X (Z _)
  padY = direct w (Z _) Y

  pad : Tests X Y → Tests padX padY
  pad = transport-tests
    (restricts (left w) (λ i → sym (trans (cong (act (left w) X i Q.+_) (act-zero (right w) i))
      (R.+-identityʳ _))) , SelMaps-left w)
    (restricts-along (inrLegs w) (direct-inr z (Z (d ∷ ds)) Y) , project w)

  embed-supply : ColRestricts Y padY
  embed-supply = (restricts (right w) (λ i → sym (trans (cong (Q._+ act (right w) Y i) (act-zero (left w) i))
      (R.+-identityˡ _))) , include-right w)

  unpad : Tests padX padY → Tests X Y
  unpad = transport-tests (SelRestricts-projL z X (Z _)) embed-supply

  paper→padded : Definition51 X Y → padX ⪯M padY
  paper→padded (_ , _ , _ , _ , t) = tests→comparison (pad t)

  open import Arithmetic.RankPricePlacement using (lenZ₂)

  padded→paper : TwoPoints (d ∷ ds) → EntryDyadic X → EntryDyadic Y →
    padX ⪯M padY → Definition51 X Y
  padded→paper pts dx dy r = pts , sym (lenZ₂ w) , dx , dy , unpad (comparison→tests r)
