{-# OPTIONS --safe --without-K #-}

-- The coordinate form ⟨x,y⟩ = Σ_w x(w)·y(w) on functions Word a d → R.
--
-- Over a commutative ring R the pointwise module of `Algebra.PointwiseModule`
-- on the words Vec (Fin a) d of length d has this symmetric bilinear form.
-- The sum over words is `Matrix.Determinant.box`.  The form is the
-- `Algebra.RankOneProjector.SymmetricForm` that `Algebra.RankOneIrreducible`
-- takes as input.  For R = ℤ it is `Tensor.WordBasis.inner`.

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)

module Algebra.WordForm {r ℓr} (R : CommutativeRing r ℓr) (a d : ℕ) where

open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _∷_)
import Algebra.PointwiseModule R (Vec (Fin a) d) as P
open import Algebra.RankOneProjector P.pointwise using (SymmetricForm)
open import Matrix.Determinant R using (box; box-cong; box-scale)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open CommutativeRing R renaming (Carrier to S)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)

private module Eq = SetoidReasoning setoid

-- box is additive.
box-add : ∀ {n} (F G : Vec (Fin a) n → S) → box {m = a} (λ v → F v + G v) ≈ box {m = a} F + box {m = a} G
box-add {ℕ.zero} F G = refl
box-add {ℕ.suc n} F G = Eq.begin
  box {m = a} (λ v → F v + G v)
    Eq.≈⟨ sum-cong-≋ {a} (λ i → box-add {n} (λ v → F (i ∷ v)) (λ v → G (i ∷ v))) ⟩
  sum {a} (λ i → box {m = a} (λ v → F (i ∷ v)) + box {m = a} (λ v → G (i ∷ v)))
    Eq.≈⟨ ∑-distrib-+ {a} (λ i → box {m = a} (λ v → F (i ∷ v))) (λ i → box {m = a} (λ v → G (i ∷ v))) ⟩
  box {m = a} F + box {m = a} G
    Eq.∎

-- ⟨x,y⟩ = Σ_w x(w) y(w).
wordPair : P.Fn → P.Fn → S
wordPair x y = box {m = a} (λ w → x w * y w)

wordForm : SymmetricForm
wordForm = record
  { ⟨_,_⟩ = wordPair
  ; cong₂ = λ {x} e → box-cong (λ w → *-congˡ (e w))
  ; symmetric = λ x y → box-cong (λ w → *-comm (x w) (y w))
  ; add₂ = λ x y z → Eq.begin
      box {m = a} (λ w → x w * (y w + z w))        Eq.≈⟨ box-cong (λ w → distribˡ (x w) (y w) (z w)) ⟩
      box {m = a} (λ w → x w * y w + x w * z w)    Eq.≈⟨ box-add {d} (λ w → x w * y w) (λ w → x w * z w) ⟩
      wordPair x y + wordPair x z          Eq.∎
  ; scale₂ = λ x s y → Eq.begin
      box {m = a} (λ w → x w * (s * y w))          Eq.≈⟨ box-cong (λ w → trans (sym (*-assoc (x w) s (y w))) (trans (*-congʳ (*-comm (x w) s)) (*-assoc s (x w) (y w)))) ⟩
      box {m = a} (λ w → s * (x w * y w))          Eq.≈⟨ box-scale {m = a} {d = d} s (λ w → x w * y w) ⟩
      s * wordPair x y                     Eq.∎
  }
