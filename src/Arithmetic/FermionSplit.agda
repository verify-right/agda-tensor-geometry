{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.14(i).
-- https://hexagonmath.org/pdf/2612.04265v1#page=46
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionSplit {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#)
open import Arithmetic.Crossing commutativeSemiring using (eval)
open import Arithmetic.CrossingSlice commutativeSemiring
open import Arithmetic.FermionBasis
open import Arithmetic.FermionOperators R using (act)
open import Arithmetic.FermionResolution R using (probe)
import Arithmetic.FermionCrossing R as F
open import Matrix.Base semiring using (I; sum-zero; sum-cong-≋)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; lookup)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; pred; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as E

private
  occupied : ∀ {n} (i : Fin n) f x → lookup x i E.≡ true → act true i f x ≈ 0#
  occupied zero f (true ∷ x) e = refl
  occupied (suc i) f (false ∷ x) e = occupied i (λ y → f (false ∷ y)) x e
  occupied (suc i) f (true ∷ x) e =
    trans (-‿cong (occupied i (λ y → f (true ∷ y)) x e)) -0#≈0#

  -- Creation only reaches states containing i.
  misses : ∀ {n} (i : Fin n) f x →
    (∀ y → lookup y i E.≡ true → f y ≈ 0#) → act true i f x ≈ 0#
  misses zero f (false ∷ x) h = h (true ∷ x) E.refl
  misses zero f (true ∷ x) h = refl
  misses (suc i) f (false ∷ x) h =
    misses i (λ y → f (false ∷ y)) x (λ y → h (false ∷ y))
  misses (suc i) f (true ∷ x) h = trans
    (-‿cong (misses i (λ y → f (true ∷ y)) x (λ y → h (true ∷ y)))) -0#≈0#

module Grade (n k : ℕ) where
  open F n k
  private
    state : Basis n k → State n
    state = decode {n} {k}

    absent : ∀ i y → lookup (state y) i E.≡ false →
      ∀ x → lookup x i E.≡ true → probe k y x ≈ 0#
    absent i y e x h with degree x ≟ k
    ... | no _ = refl
    ... | yes p with complete x p
    ...   | t , eq = I-off λ same → clash (E.trans (E.sym e)
      (E.trans (E.cong (λ b → lookup (state b) i) (E.sym same))
        (E.trans (E.cong (λ v → lookup v i) eq) h)))
      where
      clash : false E.≢ true
      clash ()

  A B : (Fin n → Carrier) → Fin n → Basis n k → Basis n k → Carrier
  A u i y z = contract (eval upper) u i y z
  B u i y z = contract (eval lower) u i z y

  split : ∀ u i y z → A u i y z + B u i y z ≈ u i * I y z
  split = split-slice upper lower crossing

  read-A : ∀ u i y → lookup (state y) i E.≡ false → A u i y y ≈ u i
  read-A u i y e = read-back (eval upper) u i y λ j →
    let vanish = trans (sum-cong-≋ {choose n (pred k)} (λ t →
          trans (*-cong (misses i (probe k y) (decode {n} {pred k} t) (absent i y e)) refl)
            (zeroˡ _))) (sum-zero (choose n (pred k)))
    in trans (sym (+-identityʳ _)) (trans (+-cong refl (sym vanish))
      (trans (sym (crossing ((i , j) , y , y))) (trans (*-cong refl (I-diag y)) (*-identityʳ _))))

  read-B : ∀ u i y → lookup (state y) i E.≡ true → B u i y y ≈ u i
  read-B u i y e = read-back (eval lower) u i y λ j →
    let vanish = trans (sum-cong-≋ {choose n (suc k)} (λ t →
          trans (*-cong (occupied i (probe (suc k) t) (state y) e) refl)
            (zeroˡ _))) (sum-zero (choose n (suc k)))
    in trans (sym (+-identityˡ _)) (trans (+-cong (sym vanish) refl)
      (trans (sym (crossing ((i , j) , y , y))) (trans (*-cong refl (I-diag y)) (*-identityʳ _))))
