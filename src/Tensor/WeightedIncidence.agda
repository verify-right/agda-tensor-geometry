{-# OPTIONS --safe --without-K #-}
-- Common independent set ⇒ weighted diagonal.
--
-- For A : r × k, B : s × k over ℤ and weights w : Fin k → ℤ put
--     T_w(i, e, j) = A(i,e) · w(e) · B(j,e)         (T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e).
-- Suppose A and B have left inverses L_A A = I, L_B B = I (the columns indexed by k
-- form a common independent set, e.g. L_A from `Algebra.ForestIncidence`) and
-- c_e · w_e = q for integers c_e (the weights divide q = p^b). Then
--     T_w  ⟶  q · Δ_k,    Δ_k(a,b,c) = [a = b = c],
-- by the restriction (L_A, diag c, L_B) (`weighted-restricts-diagonal`).
-- The middle map is diag c, not the identity: with the identity one gets diag w,
-- and w_e ∣ q is what makes q·Δ_k reachable from it.
-- Source: restriction `Tensor.Restriction.Restricts`; the statement is the easy direction
-- of the independent-set criterion for weighted tensors; here a direct computation.
module Tensor.WeightedIncidence where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (_∷_; [])
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)

module _ {r s k : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → ℤ) where

  Tw : Tensor (r ∷ k ∷ s ∷ [])
  Tw (i , e , j , tt) = A i e ℤ.* w e ℤ.* B j e

-- The unit diagonal tensor on k × k × k and its scalar multiples.
Δ₃ : ∀ {k} → ℤ → Tensor (k ∷ k ∷ k ∷ [])
Δ₃ q (a , b , c , tt) = I a b ℤ.* (I c b ℤ.* q)

module _ {r s k : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → ℤ)
  (LA : Matrix k r) (LB : Matrix k s)
  (LA·A : ∀ a e → sum (λ i → LA a i ℤ.* A i e) ≡ I a e)
  (LB·B : ∀ c e → sum (λ j → LB c j ℤ.* B j e) ≡ I c e)
  (q : ℤ) (cm : Fin k → ℤ) (cw : ∀ e → cm e ℤ.* w e ≡ q) where

  middle : Matrix k k
  middle b e = I b e ℤ.* cm b

  private
    r1 : ∀ l x y z → l ℤ.* (x ℤ.* y ℤ.* z) ≡ (x ℤ.* y) ℤ.* (l ℤ.* z)
    r1 = solve-∀
    r2 : ∀ x m v → (x ℤ.* m) ℤ.* v ≡ x ℤ.* (m ℤ.* v)
    r2 = solve-∀
    r3 : ∀ l m x y z → l ℤ.* (m ℤ.* (x ℤ.* y ℤ.* z)) ≡ (m ℤ.* y ℤ.* z) ℤ.* (l ℤ.* x)
    r3 = solve-∀
    r4 : ∀ m y z t → m ℤ.* y ℤ.* z ℤ.* t ≡ t ℤ.* (z ℤ.* (m ℤ.* y))
    r4 = solve-∀

    leg3 : ∀ c i e → sum (λ j → LB c j ℤ.* (A i e ℤ.* w e ℤ.* B j e)) ≡ A i e ℤ.* w e ℤ.* I c e
    leg3 c i e = trans (sum-cong-≋ (λ j → r1 (LB c j) (A i e) (w e) (B j e)))
      (trans (sym (*-distribˡ-sum (A i e ℤ.* w e) (λ j → LB c j ℤ.* B j e)))
             (cong (A i e ℤ.* w e ℤ.*_) (LB·B c e)))

    leg2 : ∀ b c i → sum (λ e → middle b e ℤ.* sum (λ j → LB c j ℤ.* (A i e ℤ.* w e ℤ.* B j e)))
                    ≡ cm b ℤ.* (A i b ℤ.* w b ℤ.* I c b)
    leg2 b c i = trans (sum-cong-≋ (λ e → trans (cong (middle b e ℤ.*_) (leg3 c i e)) (r2 (I b e) (cm b) _)))
      (delta-left b (λ e → cm b ℤ.* (A i e ℤ.* w e ℤ.* I c e)))

    leg1 : ∀ a b c → sum (λ i → LA a i ℤ.* (cm b ℤ.* (A i b ℤ.* w b ℤ.* I c b)))
                    ≡ (cm b ℤ.* w b ℤ.* I c b) ℤ.* I a b
    leg1 a b c = trans (sum-cong-≋ (λ i → r3 (LA a i) (cm b) (A i b) (w b) (I c b)))
      (trans (sym (*-distribˡ-sum (cm b ℤ.* w b ℤ.* I c b) (λ i → LA a i ℤ.* A i b)))
             (cong (cm b ℤ.* w b ℤ.* I c b ℤ.*_) (LA·A a b)))

  weighted-restricts-diagonal : Restricts (Tw A B w) (Δ₃ q)
  weighted-restricts-diagonal = restricts (LA ∷ middle ∷ LB ∷ []) wit
    where
    wit : act (LA ∷ middle ∷ LB ∷ []) (Tw A B w) ≈ᵗ Δ₃ q
    wit (a , b , c , tt) =
      trans (sum-cong-≋ (λ i → cong (LA a i ℤ.*_) (leg2 b c i)))
        (trans (leg1 a b c)
          (trans (r4 (cm b) (w b) (I c b) (I a b))
            (cong (λ x → I a b ℤ.* (I c b ℤ.* x)) (cw b))))
