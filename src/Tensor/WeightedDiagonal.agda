{-# OPTIONS --safe --without-K #-}
-- Common independent set ⇒ weighted diagonal, over any commutative ring.
--
-- For A : r × k, B : s × k and weights w : Fin k → R put
--     T_w(i, e, j) = A(i,e) · w(e) · B(j,e)        (T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e).
-- If A and B have left inverses (L_A A = I, L_B B = I: the columns form a common independent
-- set, e.g. via `Algebra.ForestIncidence`) and c_e · w_e = q for elements c_e of R, then T_w
-- restricts to q · Δ_k, Δ_k(a,b,c) = [a = b = c], by the maps (L_A, diag c, L_B)
-- (`weighted-restricts-diagonal`).  The middle map is diag c, not the identity: with the
-- identity one gets diag w, and c_e w_e = q is what reaches q·Δ_k from it.
-- This is the statement of `Tensor.WeightedIncidence` (there over ℤ with c_e ∈ ℤ),
-- stated over an arbitrary commutative ring so that c_e may lie in ℤ_(p)
-- (`Tensor.LocalSubrank`).  Source: restriction `Tensor.Restriction.Restricts`; direct computation.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.WeightedDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (_∷_; [])
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

module _ {r s k : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier) where

  Tw : Tensor (r ∷ k ∷ s ∷ [])
  Tw (i , e , j , tt) = A i e * w e * B j e

-- The unit diagonal tensor on k × k × k and its multiples.
Δ₃ : ∀ {k} → Carrier → Tensor (k ∷ k ∷ k ∷ [])
Δ₃ q (a , b , c , tt) = I a b * (I c b * q)

module _ {r s k : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier)
  (LA : Matrix k r) (LB : Matrix k s)
  (LA·A : ∀ a e → sum (λ i → LA a i * A i e) ≈ I a e)
  (LB·B : ∀ c e → sum (λ j → LB c j * B j e) ≈ I c e)
  (q : Carrier) (cm : Fin k → Carrier) (cw : ∀ e → cm e * w e ≈ q) where

  middle : Matrix k k
  middle b e = I b e * cm b

  private
    r1 : ∀ l x y z → l * (x * y * z) ≈ (x * y) * (l * z)
    r1 = solve 4 (λ l x y z → l :* (x :* y :* z) := (x :* y) :* (l :* z)) refl
    r2 : ∀ x m v → (x * m) * v ≈ x * (m * v)
    r2 = solve 3 (λ x m v → (x :* m) :* v := x :* (m :* v)) refl
    r3 : ∀ l m x y z → l * (m * (x * y * z)) ≈ (m * y * z) * (l * x)
    r3 = solve 5 (λ l m x y z → l :* (m :* (x :* y :* z)) := (m :* y :* z) :* (l :* x)) refl
    r4 : ∀ m y z t → m * y * z * t ≈ t * (z * (m * y))
    r4 = solve 4 (λ m y z t → m :* y :* z :* t := t :* (z :* (m :* y))) refl

    leg3 : ∀ c i e → sum (λ j → LB c j * (A i e * w e * B j e)) ≈ A i e * w e * I c e
    leg3 c i e = trans (sum-cong-≋ (λ j → r1 (LB c j) (A i e) (w e) (B j e)))
      (trans (sym (*-distribˡ-sum (A i e * w e) (λ j → LB c j * B j e)))
             (*-cong refl (LB·B c e)))

    leg2 : ∀ b c i → sum (λ e → middle b e * sum (λ j → LB c j * (A i e * w e * B j e)))
                    ≈ cm b * (A i b * w b * I c b)
    leg2 b c i = trans (sum-cong-≋ (λ e → trans (*-cong refl (leg3 c i e)) (r2 (I b e) (cm b) _)))
      (delta-left b (λ e → cm b * (A i e * w e * I c e)))

    leg1 : ∀ a b c → sum (λ i → LA a i * (cm b * (A i b * w b * I c b)))
                    ≈ (cm b * w b * I c b) * I a b
    leg1 a b c = trans (sum-cong-≋ (λ i → r3 (LA a i) (cm b) (A i b) (w b) (I c b)))
      (trans (sym (*-distribˡ-sum (cm b * w b * I c b) (λ i → LA a i * A i b)))
             (*-cong refl (LA·A a b)))

  weighted-restricts-diagonal : Restricts (Tw A B w) (Δ₃ q)
  weighted-restricts-diagonal = restricts (LA ∷ middle ∷ LB ∷ []) wit
    where
    wit : act (LA ∷ middle ∷ LB ∷ []) (Tw A B w) ≈ᵗ Δ₃ q
    wit (a , b , c , tt) =
      trans (sum-cong-≋ (λ i → *-cong refl (leg2 b c i)))
        (trans (leg1 a b c)
          (trans (r4 (cm b) (w b) (I c b) (I a b))
            (*-cong refl (*-cong refl (cw b)))))
