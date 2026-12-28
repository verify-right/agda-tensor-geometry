{-# OPTIONS --safe --without-K #-}
-- The Kronecker product of two triangle tensors restricts to a smaller triangle tensor.
--
-- `triangle n` is the matrix-multiplication tensor ⟨n,n,n⟩ (Eto, Lemma A.5). If n ≤ a·b then
--   `kron zip3 (triangle a) (triangle b)  ≥  triangle n`
-- by coordinate selections: an injection ι : Fin n → Fin (a·b), split by `remQuot`, reads each index of
-- triangle n as a pair of indices of triangle a and triangle b. This is the tensor-level
-- inequality behind `LinearOverhead.Grouping` for L w = F (triangle (w+1)):
-- a price F with (restriction) and (mul) gives F (triangle n) ≤ F (triangle a) ∙ F (triangle b).
-- Not yet a proof of Grouping: that also needs a bridge between `kron` and the abstract `_⊗_` and nonzero guards.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TriangleKronecker {c e} (R : CommutativeSemiring c e) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; _≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Tensor.Finite R using (Tensor; I)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair)
open import Matrix.Kronecker R using (I-combine)
open import Arithmetic.GroupedWordProjection R using (I-diag; I-off)
open import Tensor.Reindex R using ([]; _∷_; restricts-along)
open import Arithmetic.TriangleSelection R using (triangle; three)

open import Tensor.Legwise using (module Ops)
open Ops R using (kron)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)

zip3 : ∀ a b → Zip _·_ (three a) (three b) (three (a · b))
zip3 a b = leg (leg (leg end))

module _ {a b n} (ι : Fin n → Fin (a · b)) (inj : ∀ {x y} → ι x ≡ ι y → x ≡ y) where
  private
    I-ι : ∀ x y → I (ι x) (ι y) ≈ I x y
    I-ι x y with x ≟ y
    ... | yes E.refl = trans (I-diag (ι x)) (sym (I-diag x))
    ... | no f = trans (I-off (λ p → f (inj p))) (sym (I-off f))

    pa : Fin n → Fin a × Fin b
    pa x = remQuot {a} b (ι x)

    cr : ∀ x → combine (proj₁ (pa x)) (proj₂ (pa x)) ≡ ι x
    cr x = combine-remQuot {a} b (ι x)

    -- I x y splits over the two factors.
    I-split : ∀ x y → I x y ≈ I (proj₁ (pa x)) (proj₁ (pa y)) * I (proj₂ (pa x)) (proj₂ (pa y))
    I-split x y = trans (sym (I-ι x y))
      (trans (reflexive (E.cong₂ I (E.sym (cr x)) (E.sym (cr y))))
        (I-combine (proj₁ (pa x)) (proj₁ (pa y)) (proj₂ (pa x)) (proj₂ (pa y))))

    σp : Fin n × Fin n → Fin ((a · a) · (b · b))
    σp (i , j) = combine {a · a} {b · b} (combine (proj₁ (pa i)) (proj₁ (pa j)))
                                          (combine (proj₂ (pa i)) (proj₂ (pa j)))

    σ : Fin (n · n) → Fin ((a · a) · (b · b))
    σ x = σp (remQuot {n} n x)

    wires : ∀ {m} → Fin m × Fin m → Fin m × Fin m → Fin m × Fin m → Carrier
    wires x y z = I (proj₁ x) (proj₁ z) * (I (proj₂ x) (proj₁ y) * I (proj₂ y) (proj₂ z))

    regroup : ∀ A1 B1 C1 A2 B2 C2 →
      ((A1 * (B1 * C1)) * (A2 * (B2 * C2))) ≈ ((A1 * A2) * ((B1 * B2) * (C1 * C2)))
    regroup A1 B1 C1 A2 B2 C2 = trans (medial A1 (B1 * C1) A2 (B2 * C2))
      (*-cong refl (medial B1 C1 B2 C2))

    kron-pair : ∀ (U V W : Fin (a · a) × Fin (b · b)) →
      kron (zip3 (a · a) (b · b)) (triangle a) (triangle b)
        (combine (proj₁ U) (proj₂ U) , combine (proj₁ V) (proj₂ V) , combine (proj₁ W) (proj₂ W) , tt)
        ≈ (triangle a (proj₁ U , proj₁ V , proj₁ W , tt) * triangle b (proj₂ U , proj₂ V , proj₂ W , tt))
    kron-pair U V W = reflexive (E.cong₂ (λ u vw → triangle a (proj₁ u , proj₁ (proj₁ vw) , proj₁ (proj₂ vw) , tt)
                                            * triangle b (proj₂ u , proj₂ (proj₁ vw) , proj₂ (proj₂ vw) , tt))
      (remQuot-combine {a · a} {b · b} (proj₁ U) (proj₂ U))
      (E.cong₂ _,_ (remQuot-combine {a · a} {b · b} (proj₁ V) (proj₂ V))
                   (remQuot-combine {a · a} {b · b} (proj₁ W) (proj₂ W))))

    tri-pair : ∀ {m} (x y z : Fin m × Fin m) →
      triangle m (combine (proj₁ x) (proj₂ x) , combine (proj₁ y) (proj₂ y) , combine (proj₁ z) (proj₂ z) , tt)
        ≈ wires x y z
    tri-pair x y z = reflexive (E.cong₂ (λ x′ yz → wires x′ (proj₁ yz) (proj₂ yz))
      (remQuot-combine (proj₁ x) (proj₂ x))
      (E.cong₂ _,_ (remQuot-combine (proj₁ y) (proj₂ y)) (remQuot-combine (proj₁ z) (proj₂ z))))

    entryP : ∀ x y z →
      kron (zip3 (a · a) (b · b)) (triangle a) (triangle b) (σp x , σp y , σp z , tt)
        ≈ wires x y z
    entryP (i , j) (j′ , k) (i′ , k′) =
      trans (kron-pair _ _ _)
        (trans (*-cong (tri-pair (proj₁ (pa i) , proj₁ (pa j)) (proj₁ (pa j′) , proj₁ (pa k)) (proj₁ (pa i′) , proj₁ (pa k′)))
                       (tri-pair (proj₂ (pa i) , proj₂ (pa j)) (proj₂ (pa j′) , proj₂ (pa k)) (proj₂ (pa i′) , proj₂ (pa k′))))
          (trans (regroup _ _ _ _ _ _)
            (sym (*-cong (I-split i i′) (*-cong (I-split j j′) (I-split k k′))))))

  kron-triangle : Restricts (kron (zip3 (a · a) (b · b)) (triangle a) (triangle b)) (triangle n)
  kron-triangle = restricts-along (σ ∷ σ ∷ σ ∷ []) (λ { (x , y , z , tt) → entryP′ x y z })
    where
    entryP′ : ∀ x y z → kron (zip3 (a · a) (b · b)) (triangle a) (triangle b) (σ x , σ y , σ z , tt)
                ≈ triangle n (x , y , z , tt)
    entryP′ x y z = entryP (remQuot {n} n x) (remQuot {n} n y) (remQuot {n} n z)
