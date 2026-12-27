{-# OPTIONS --safe --without-K #-}
-- Restriction witnesses of the induction step of the cut extraction: from witnesses for S₂ (cut Nk) and S₁ (cut Kp) and the
-- restrictions of T to S₂ and S₁, T restricts to the EPR pairs of `Qfam` for every crossing pair of the cut pm ds (ls ++ [b]).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutStepWitness {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.MaskShape
open import Tensor.PartitionMask using (Mask)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts; restricts-trans)
open import Tensor.EPRMask S using (EprM; embed-restricts)
open import Tensor.EPRPairF S using (pairF; liftMask-pairF)
open import Arithmetic.PositionProducts
open import Arithmetic.PositionSplit
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm; K; Uk; Nk; maskAt-pm)
open import Arithmetic.SliceBridge isField inverse nontrivial using (lsMask; Kp)
open import Arithmetic.CutStepMasks isField inverse nontrivial
open import Arithmetic.CutStepProducts isField inverse nontrivial

private
  t≢f : true ≡ false → ⊥
  t≢f ()

module _ (ds ls : List ℕ) (b : ℕ) where
  private
    F = ds ++ (ls ++ (b ∷ []))
    N = pm ds (ls ++ (b ∷ []))
    U = Uk ds ls b
    L = lsMask ds ls b

  module _ (Q₂ : Fin (length (Unsel F U)) → Fin (length (Unsel F U)) → ℕ)
           (Q₁ : Fin (length (Unsel F L)) → Fin (length (Unsel F L)) → ℕ)
           (T : Tensor F) (S₂′ : Tensor (Unsel F U)) (S₁ : Tensor (Unsel F L))
           (rest : Restricts T (λ x → S₂′ (dropIx U x)))
           (sl : Restricts T (λ x → S₁ (dropIx L x)))
           (wit₂ : ∀ i′ j′ → maskAt (Unsel F U) (Nk ds ls b) i′ ≡ true → maskAt (Unsel F U) (Nk ds ls b) j′ ≡ false →
                   Restricts S₂′ (EprM (pairF (Unsel F U) i′ j′) (Q₂ i′ j′)))
           (wit₁ : ∀ i′ j′ → maskAt (Unsel F L) (Kp ds ls b) i′ ≡ true → maskAt (Unsel F L) (Kp ds ls b) j′ ≡ false →
                   Restricts S₁ (EprM (pairF (Unsel F L) i′ j′) (Q₁ i′ j′))) where

    no-K : ∀ i → maskAt F U i ≡ true → maskAt F N i ≡ true → ⊥
    no-K i mk mi = t≢f (trans (sym mi) (trans (cong (maskAt F N) (unit-marked F (K ds ls b) i mk)) (maskAt-pm ds ls b)))

    witK-lift : ∀ i′ → maskAt F N (liftPos L i′) ≡ true →
      Restricts T (EprM (pairF F (liftPos L i′) (K ds ls b)) (Qfam ds ls b Q₂ Q₁ (liftPos L i′) (K ds ls b)))
    witK-lift i′ mi =
      subst (λ m → Restricts T (EprM (pairF F (liftPos L i′) (K ds ls b)) m))
        (sym (trans (Qfam-K ds ls b Q₂ Q₁ (liftPos L i′)) (A-lift ds ls b Q₂ Q₁ i′)))
        (subst (λ P → Restricts T (EprM P (Q₁ i′ (Bp ds ls b))))
          (trans (liftMask-pairF L i′ (Bp ds ls b)) (cong (pairF F (liftPos L i′)) (lift-Bp ds ls b)))
          (restricts-trans sl (embed-restricts L (pairF (Unsel F L) i′ (Bp ds ls b))
            (wit₁ i′ (Bp ds ls b) (trans (maskAt-kept N L i′) mi) (maskAt-Bp ds ls b)))))

    witK : ∀ i → maskAt F N i ≡ true →
      Restricts T (EprM (pairF F i (K ds ls b)) (Qfam ds ls b Q₂ Q₁ i (K ds ls b)))
    witK i mi = go i mi (split L i)
      where
      go : ∀ i → maskAt F N i ≡ true → (maskAt F L i ≡ true ⊎ Σ (Fin (length (Unsel F L))) λ i′ → liftPos L i′ ≡ i) →
        Restricts T (EprM (pairF F i (K ds ls b)) (Qfam ds ls b Q₂ Q₁ i (K ds ls b)))
      go i mi (inj₁ ml) = ⊥-elim (t≢f (trans (sym ml) (N-Ls ds ls b i mi)))
      go i mi (inj₂ (i′ , e)) = subst (λ x → maskAt F N x ≡ true → Restricts T (EprM (pairF F x (K ds ls b)) (Qfam ds ls b Q₂ Q₁ x (K ds ls b))))
        e witK-lift′ mi
        where
        witK-lift′ = witK-lift i′

    witU : ∀ i′ j′ → maskAt F N (liftPos U i′) ≡ true → maskAt F N (liftPos U j′) ≡ false →
      Restricts T (EprM (pairF F (liftPos U i′) (liftPos U j′)) (Qfam ds ls b Q₂ Q₁ (liftPos U i′) (liftPos U j′)))
    witU i′ j′ mi mj =
      subst (λ m → Restricts T (EprM (pairF F (liftPos U i′) (liftPos U j′)) m)) (sym (Qfam-lift ds ls b Q₂ Q₁ i′ j′))
        (subst (λ P → Restricts T (EprM P (Q₂ i′ j′))) (liftMask-pairF U i′ j′)
          (restricts-trans rest (embed-restricts U (pairF (Unsel F U) i′ j′)
            (wit₂ i′ j′ (trans (maskAt-kept N U i′) mi) (trans (maskAt-kept N U j′) mj)))))

    witJ : ∀ i j → maskAt F N i ≡ true → maskAt F N j ≡ false →
      (maskAt F U j ≡ true ⊎ Σ (Fin (length (Unsel F U))) λ j′ → liftPos U j′ ≡ j) →
      Restricts T (EprM (pairF F i j) (Qfam ds ls b Q₂ Q₁ i j))
    witJ i j mi mj (inj₁ mk) = subst (λ x → Restricts T (EprM (pairF F i x) (Qfam ds ls b Q₂ Q₁ i x))) (sym (unit-marked F (K ds ls b) j mk)) (witK i mi)
    witJ i j mi mj (inj₂ (j′ , ej)) = goI i mi (split U i)
      where
      goI : ∀ i → maskAt F N i ≡ true → (maskAt F U i ≡ true ⊎ Σ (Fin (length (Unsel F U))) λ i′ → liftPos U i′ ≡ i) →
        Restricts T (EprM (pairF F i j) (Qfam ds ls b Q₂ Q₁ i j))
      goI i mi (inj₁ mk) = ⊥-elim (no-K i mk mi)
      goI i mi (inj₂ (i′ , ei)) =
        subst (λ x → maskAt F N x ≡ true → Restricts T (EprM (pairF F x j) (Qfam ds ls b Q₂ Q₁ x j))) ei
          (λ mi′ → subst (λ y → maskAt F N y ≡ false → Restricts T (EprM (pairF F (liftPos U i′) y) (Qfam ds ls b Q₂ Q₁ (liftPos U i′) y))) ej
                     (witU i′ j′ mi′) mj) mi

    wit : ∀ i j → maskAt F N i ≡ true → maskAt F N j ≡ false →
      Restricts T (EprM (pairF F i j) (Qfam ds ls b Q₂ Q₁ i j))
    wit i j mi mj = witJ i j mi mj (split U j)
