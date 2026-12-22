{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem 7.8, pp. 33–34. The action has no coefficients below
-- 6n² and its coefficient at 6n² is the product of the two identities.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareActionLead {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Nat.Base using (ℕ; suc; _*_; _<_)
open import Data.List.Base using (List; length; [])
open import Data.Fin.Base using (Fin; combine; toℕ)
open import Data.Fin.Properties using (_≟_; combine-remQuot; remQuot-combine)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst; sym; trans)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Polynomial.ListRing R using (polyRing)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquarePairedTarget K.semiring using (output; U; primary; secondary; off)
open import Arithmetic.SquareOffDiagonal K.semiring using (centre-off-left; centre-off-right)
open import Arithmetic.SquareStar K.semiring using (centre)
open import Arithmetic.ListMapDegeneration R using (laws)
open import Arithmetic.SquarePowerRestriction R using (cutoff; module Five)
open import Tensor.Finite K.commutativeSemiring using (Index)
import Tensor.Coefficients as Coefficients
open Coefficients.Leading K.commutativeSemiring
  (CommutativeRing.commutativeSemiring polyRing) laws using (Lead; change)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareActionMatched R as Match
import Arithmetic.SquareTargetLead R as Target

module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
          (enough : 4 * n < length as) (w : Weight (ℕ × ℕ)) where
  private module X = Collapse.At as sep n r er enough w
  open X using (q; C; action; S; maps)

  Entry : Index (output q) → Set ℓ
  Entry ix = Lead (cutoff n) (action ix) (U {q} ix)

  private
    different : ∀ {h h′ : Fin q} v v′ → h ≢ h′ →
      primary {q} (combine h v) ≢ primary {q} (combine h′ v′)
    different {h} {h′} v v′ ne e = ne
      (trans (sym (cong proj₁ (remQuot-combine {q} {q} h v)))
        (trans e (cong proj₁ (remQuot-combine {q} {q} h′ v′))))

    mismatch : ∀ h v h′ v′ k u k′ u′ o → h ≢ h′ ⊎ k ≢ k′ →
      Entry (X.Output.ix h v h′ v′ k u k′ u′ o)
    mismatch h v h′ v′ k u k′ u′ o ne =
      change {q = []} {a = K.0#} (Y.off source) (K.sym target) ((λ _ _ → K.refl) , K.refl)
      where
      module Y = X.Output h v h′ v′ k u k′ u′ o
      source : centre C h h′ k k′ K.≈ K.0#
      source = case ne
        where
        case : h ≢ h′ ⊎ k ≢ k′ → centre C h h′ k k′ K.≈ K.0#
        case (inj₁ p) = centre-off-left C p k k′
        case (inj₂ p) = centre-off-right C h h′ p
      target : U {q} Y.ix K.≈ K.0#
      target = off {q} {combine h v} {combine h′ v′} {combine k u} {combine k′ u′} o
        (Data.Sum.Base.map (different v v′) (different u u′) ne)

    packed : ∀ h v h′ v′ k u k′ u′ o → Entry (X.Output.ix h v h′ v′ k u k′ u′ o)
    packed h v h′ v′ k u k′ u′ o with h ≟ h′ | k ≟ k′
    ... | no p | _ = mismatch h v h′ v′ k u k′ u′ o (inj₁ p)
    ... | yes _ | no p = mismatch h v h′ v′ k u k′ u′ o (inj₂ p)
    ... | yes refl | yes refl = change
      (Match.At.matched as sep n r er enough w h v v′ k u u′ o) K.refl
      (Target.At.lead as sep n r er enough w h v v′ k u u′ o)

    pack : Fin (q * q) → Fin (q * q)
    pack x = combine (primary {q} x) (secondary {q} x)

    unpack : ∀ a b d e (o : Fin 1) → (pack a , pack b , pack d , pack e , o , tt)
      ≡ (a , b , d , e , o , tt)
    unpack a b d e o = pair (combine-remQuot {q} q a)
      (pair (combine-remQuot {q} q b) (pair (combine-remQuot {q} q d)
        (pair (combine-remQuot {q} q e) refl)))
      where
      pair : ∀ {A B : Set} {x y : A} {u v : B} → x ≡ y → u ≡ v → (x , u) ≡ (y , v)
      pair = Relation.Binary.PropositionalEquality.cong₂ _,_

  leading : ∀ ix → Entry ix
  leading (a , b , d , e , o , tt) = subst Entry (unpack a b d e o)
    (packed (primary {q} a) (secondary {q} a) (primary {q} b) (secondary {q} b)
            (primary {q} d) (secondary {q} d) (primary {q} e) (secondary {q} e) o)

  open Five n maps (S C) (U {q}) leading public using (restricted)
