{-# OPTIONS --safe --without-K #-}
-- Two variables, each cut once.
--
-- The outer cut is `dim1-b2` on xᵢ at nat a.  Each child is `dim1-b2` on xⱼ
-- at nat b, at the row set extended by that side of the outer cut.  The four
-- leaves are the cells Γ ∪ {±(xᵢ − nat a)} ∪ {±(xⱼ − nat b)}.  Four refuting
-- leaves reduce by the nested `one-elim`.  The cones xₖ − 1 move into the
-- extended row set by `Cone-mono`.  The cut is not re-proved.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (grid; eliminate one cut).
module Algebra.PolyCertGrid2 where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolyCertCone using (Cone; Ref; _+row_; old)
open import Algebra.PolyCertGrid using (dim1-b2; one-elim)
open import Algebra.PolyCertTree using (Tree; leaf; leaves; run; Cone-mono)
open import Algebra.StrassenPreorder using (natCast)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Sum.Base using (_⊎_; inj₂)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_)

module _ {c ℓ p} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) (Pt : Set p) where
  open CommutativeRing K
  private
    nat = natCast commutativeSemiring

  -- Nested cut.  Each inner grid is `dim1-b2` on the extended row set.
  dim2-b2 : ∀ {Γ} i a j b →
            Tree K xv Pt (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (xv j - nat b)) →
            Tree K xv Pt (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (- (xv j - nat b))) →
            Tree K xv Pt (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (xv j - nat b)) →
            Tree K xv Pt (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (- (xv j - nat b))) →
            Tree K xv Pt Γ
  dim2-b2 {Γ} i a j b t11 t12 t21 t22 =
    dim1-b2 K xv Pt i a
      (dim1-b2 K xv Pt {Γ = _+row_ K xv Γ (xv i - nat a)} j b t11 t12)
      (dim1-b2 K xv Pt {Γ = _+row_ K xv Γ (- (xv i - nat a))} j b t21 t22)

  -- Four leaves.  (1 + 1) + (1 + 1) is 4.
  dim2-b2-leaves : ∀ {Γ} i a j b
                     (s11 : Pt ⊎ Ref K xv (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (xv j - nat b)))
                     (s12 : Pt ⊎ Ref K xv (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (- (xv j - nat b))))
                     (s21 : Pt ⊎ Ref K xv (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (xv j - nat b)))
                     (s22 : Pt ⊎ Ref K xv (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (- (xv j - nat b)))) →
                   leaves K xv Pt (dim2-b2 i a j b (leaf s11) (leaf s12) (leaf s21) (leaf s22)) ≡ 4
  dim2-b2-leaves i a j b s11 s12 s21 s22 = P.refl

  -- Running four refuting leaves is the nested one-step elimination.
  dim2-b2-elim : ∀ {Γ} (low : ∀ k → Cone K xv Γ (xv k - 1#)) i a j b
                   (r11 : Ref K xv (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (xv j - nat b)))
                   (r12 : Ref K xv (_+row_ K xv (_+row_ K xv Γ (xv i - nat a)) (- (xv j - nat b))))
                   (r21 : Ref K xv (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (xv j - nat b)))
                   (r22 : Ref K xv (_+row_ K xv (_+row_ K xv Γ (- (xv i - nat a))) (- (xv j - nat b)))) →
                 run K xv Pt low
                   (dim2-b2 i a j b (leaf (inj₂ r11)) (leaf (inj₂ r12)) (leaf (inj₂ r21)) (leaf (inj₂ r22)))
                   ≡ inj₂ (one-elim K xv Pt low
                        (one-elim K xv Pt (λ k → Cone-mono K xv Pt old (low k)) r11 r12)
                        (one-elim K xv Pt (λ k → Cone-mono K xv Pt old (low k)) r21 r22))
  dim2-b2-elim low i a j b r11 r12 r21 r22 = P.refl
