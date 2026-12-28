{-# OPTIONS --safe --without-K #-}
-- Contracting the output middle leg of a restriction to a scaled diagonal.
--
-- Let A : r × k, B : s × k, w : Fin k → R over a commutative ring R, T_w(i,e,j) = A(i,e) w(e) B(j,e)
-- (`Tensor.WeightedDiagonal.Tw`), and let (L_A, M, L_B) be maps with L_A : d × r, M : d × k, L_B : d × s
-- restricting T_w to q·Δ_d.  Contract the middle output index against the all-ones functional:
-- with m(e) = Σ_b M(b,e), A' = L_A·A and B' = L_B·B,
--     Σ_e (m(e) w(e)) A'(a,e) B'(c,e)  =  q · [a = c]      (`contraction`),
-- that is A' diag(m·w) B'ᵗ = q·I_d.  Slice b of the restriction is A' diag(M_b·w) B'ᵗ = q·E_bb, and the
-- E_bb sum to I_d.  This is the first step of the converse of the local subrank criterion
-- (Tomov, Arithmetic tensor geometry and algebraic topology, Thm 6.2 and its proof, "N.2").
open import Algebra.Bundles using (CommutativeRing)
module Tensor.DiagonalContraction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using ()
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)
open import Arithmetic.PairedContent R using (weighted)
import Tensor.WeightedDiagonal R as WD

module _ {r s k d : ℕ} (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier)
  (LA : Matrix d r) (M : Matrix d k) (LB : Matrix d s) where

  private
    A′ = LA · A
    B′ = LB · B
    m : Fin k → Carrier
    m e = sum (λ b → M b e)

    r1 : ∀ l x y z → l * (x * y * z) ≈ (x * y) * (l * z)
    r1 = solve 4 (λ l x y z → l :* (x :* y :* z) := (x :* y) :* (l :* z)) refl

    leg3 : ∀ c i e → sum (λ j → LB c j * (A i e * w e * B j e)) ≈ (A i e * w e) * B′ c e
    leg3 c i e = trans (sum-cong-≋ (λ j → r1 (LB c j) (A i e) (w e) (B j e)))
      (sym (*-distribˡ-sum (A i e * w e) (λ j → LB c j * B j e)))

    r2 : ∀ l mm x y z → l * (mm * (x * y * z)) ≈ (mm * y * z) * (l * x)
    r2 = solve 5 (λ l mm x y z → l :* (mm :* (x :* y :* z)) := (mm :* y :* z) :* (l :* x)) refl

  -- The (a,b,c) entry of the restricted tensor, with A′ = L_A·A and B′ = L_B·B.
  slice : ∀ a b c → act (LA ∷ M ∷ LB ∷ []) (WD.Tw A B w) (a , b , c , tt)
                  ≈ sum (λ e → (M b e * w e) * (A′ a e * B′ c e))
  slice a b c = begin
    sum (λ i → LA a i * sum (λ e → M b e * sum (λ j → LB c j * (A i e * w e * B j e))))
      ≈⟨ sum-cong-≋ {r} (λ i → *-cong refl (sum-cong-≋ {k} (λ e → *-cong refl (leg3 c i e)))) ⟩
    sum (λ i → LA a i * sum (λ e → M b e * ((A i e * w e) * B′ c e)))
      ≈⟨ sum-cong-≋ {r} (λ i → *-distribˡ-sum {k} (LA a i) _) ⟩
    sum (λ i → sum (λ e → LA a i * (M b e * ((A i e * w e) * B′ c e))))
      ≈⟨ ∑-comm {r} {k} _ ⟩
    sum (λ e → sum (λ i → LA a i * (M b e * ((A i e * w e) * B′ c e))))
      ≈⟨ sum-cong-≋ {k} (λ e → trans (sum-cong-≋ {r} (λ i → r2 (LA a i) (M b e) (A i e) (w e) (B′ c e)))
                                 (sym (*-distribˡ-sum {r} (M b e * w e * B′ c e) (λ i → LA a i * A i e)))) ⟩
    sum (λ e → (M b e * w e * B′ c e) * A′ a e)
      ≈⟨ sum-cong-≋ {k} (λ e → solve 4 (λ x y z t → (x :* y :* z) :* t := (x :* y) :* (t :* z)) refl (M b e) (w e) (B′ c e) (A′ a e)) ⟩
    sum (λ e → (M b e * w e) * (A′ a e * B′ c e)) ∎

  private
    sum-b : ∀ a c → sum (λ b → sum (λ e → (M b e * w e) * (A′ a e * B′ c e)))
                  ≈ sum (λ e → (m e * w e) * (A′ a e * B′ c e))
    sum-b a c = trans (∑-comm {d} {k} _) (sum-cong-≋ {k} (λ e → trans
      (sum-cong-≋ {d} (λ b → solve 4 (λ x y z t → (x :* y) :* (z :* t) := x :* (y :* (z :* t))) refl (M b e) (w e) (A′ a e) (B′ c e)))
      (trans (sym (*-distribʳ-sum {d} (w e * (A′ a e * B′ c e)) (λ b → M b e)))
             (solve 4 (λ x y z t → x :* (y :* (z :* t)) := (x :* y) :* (z :* t)) refl (m e) (w e) (A′ a e) (B′ c e)))))

  -- A′ diag(m w) B′ᵗ = q I.
  contraction : ∀ {q} → act (LA ∷ M ∷ LB ∷ []) (WD.Tw A B w) ≈ᵗ WD.Δ₃ {d} q → ∀ a c
    → weighted A′ B′ (λ e → m e * w e) a c ≈ I a c * q
  contraction {q} wit a c = trans
    (sum-cong-≋ {k} (λ e → solve 3 (λ x y z → (x :* y) :* z := y :* (x :* z)) refl (A′ a e) (m e * w e) (B′ c e)))
    (trans (sym (sum-b a c)) (trans
      (sum-cong-≋ {d} (λ b → trans (sym (slice a b c)) (wit (a , b , c , tt))))
      (trans (sum-cong-≋ {d} (λ b → solve 3 (λ x y z → x :* (y :* z) := y :* (x :* z)) refl (I a b) (I c b) q))
        (delta-left c (λ b → I a b * q)))))
