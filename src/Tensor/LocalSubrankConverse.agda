{-# OPTIONS --safe --without-K #-}
-- Converse of the local subrank bound, from Cauchy–Binet minors to the per-element bound.
--
-- Let R be a commutative ring without zero divisors, π ≠ 0 a non-unit, and `pow k = πᵏ`.
-- Suppose weights v : Fin k → R and d × k matrices A′, B′ satisfy A′ diag(v) B′ᵗ = πᵇ·I_d, and every
-- v e is either in a set P e or divisible by πᵇ⁺¹.  Then there is a d-word K with
--   minor A′ K ≠ 0,  minor B′ K ≠ 0,  P (K_i) for all i                     (`core`).
-- Proof.  Delete the terms outside P.  The remaining product is πᵇ(I − πC) with C integral, and
-- det(I − πC) ≡ 1 mod π (`Arithmetic.IdealQuotient.det-≡π-identity`), so it is 1 + πx, nonzero since π is
-- not a unit.  Weighted Cauchy–Binet (`Arithmetic.PairedContent`) writes the determinant as a sum over
-- words K of (∏ v_K)·minor A′ K·minor B′ K, so some summand is nonzero.  Choosing a nonzero summand
-- needs a decision procedure for x ≈ 0.
-- This replaces the matroid-intersection step of Tomov, Arithmetic tensor geometry and algebraic
-- topology, Thm 6.2 ("N.2"), for the converse direction.  It gives linear independence of the columns of A′
-- and B′ over the fraction field; left inverses over R follow when the minors are units
-- (the paper's incidence matrices are totally unimodular), but not in general:
-- A = [2], B = [1], w = [1], p = 2, b = 0 satisfies the conclusion while T_w ≱ Δ₁ over ℤ₍₂₎.
-- `converse` applies `core` to the output of `Tensor.DiagonalContraction.contraction`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Nullary using (Dec; yes; no; ¬_)
module Tensor.LocalSubrankConverse {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
          → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  (zero? : ∀ x → Dec (CommutativeRing._≈_ R x (CommutativeRing.0# R))) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Relation.Binary using (Setoid)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (all?; ¬∀⇒∃¬)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; allFin)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Matrix.Base semiring using (Matrix; _·_; sum; sum-cong-≋; I)
open import Matrix.Determinant R using (det; det-cong; det-column-scale; ∏; box-vanishes)
open import Matrix.Compound R using (Word; minor; Σinc)
open import Arithmetic.PairedContent R using (weighted; weighted-cauchy-binet)
open import Tensor.PowerWeightedDiagonal R π using (pow; OrderLe)
import Arithmetic.IdealQuotient R π as IQ
open import Matrix.Base (CommutativeRing.semiring IQ.quotient) using () renaming (I to Iq)
open import Arithmetic.UniformizerOrder R π π≉0 nonunit domain using (pow≉0)
open import Algebra.Properties.Ring ring using (-0#≈0#)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_)

------------------------------------------------------------------------
-- Products and searches over words

∏-nonzero : ∀ {n} (x : Fin n → Carrier) → (∀ i → ¬ x i ≈ 0#) → ¬ ∏ x ≈ 0#
∏-nonzero {zero} x nz e = π≉0 (trans (sym (*-identityʳ π)) (trans (*-congˡ e) (zeroʳ π)))
∏-nonzero {suc n} x nz e with domain _ _ e
... | inj₁ h = nz Fin.zero h
... | inj₂ h = ∏-nonzero (λ i → x (Fin.suc i)) (λ i → nz (Fin.suc i)) h

∏-hit : ∀ {n} (x : Fin n → Carrier) i → x i ≈ 0# → ∏ x ≈ 0#
∏-hit x Fin.zero h = trans (*-congʳ h) (zeroˡ _)
∏-hit x (Fin.suc i) h = trans (*-congˡ (∏-hit (λ j → x (Fin.suc j)) i h)) (zeroʳ _)

-- Either F vanishes on all words, or F has a nonzero value.
search : ∀ {k} d (F : Vec (Fin k) d → Carrier) → (∀ v → F v ≈ 0#) ⊎ Σ[ v ∈ Vec (Fin k) d ] ¬ F v ≈ 0#
search zero F with zero? (F [])
... | yes h = inj₁ (λ { [] → h })
... | no n = inj₂ ([] , n)
search {k} (suc d) F = step (all? decQ)
  where
  Q : Fin k → Set _
  Q a = ∀ v → F (a ∷ v) ≈ 0#
  decQ : ∀ a → Dec (Q a)
  decQ a with search d (λ v → F (a ∷ v))
  ... | inj₁ h = yes h
  ... | inj₂ (v , nz) = no (λ h → nz (h v))
  step : Dec (∀ a → Q a) → (∀ v → F v ≈ 0#) ⊎ Σ[ v ∈ Vec (Fin k) (suc d) ] ¬ F v ≈ 0#
  step (yes h) = inj₁ (λ { (a ∷ v) → h a v })
  step (no ¬h) with ¬∀⇒∃¬ k Q decQ ¬h
  ... | a , ¬Qa with search d (λ v → F (a ∷ v))
  ...   | inj₁ h = ⊥-elim (¬Qa h)
  ...   | inj₂ (v , nz) = inj₂ (a ∷ v , nz)

-- The identity matrices of R and of R/(π) agree.
I≈ : ∀ {n} (i j : Fin n) → I i j ≈ Iq i j
I≈ Fin.zero Fin.zero = refl
I≈ Fin.zero (Fin.suc j) = refl
I≈ (Fin.suc i) Fin.zero = refl
I≈ (Fin.suc i) (Fin.suc j) = I≈ i j

-- A matrix congruent to the identity mod π has nonzero determinant, since π is not a unit.
det-≡π-nonzero : ∀ {n} (M : Matrix n n) → (∀ i j → M i j IQ.≡π Iq i j) → ¬ det M ≈ 0#
det-≡π-nonzero M e d0 = unit-contradiction (IQ.det-≡π-identity M e) d0
  where
  unit-contradiction : ∀ {x} → x IQ.≡π 1# → ¬ x ≈ 0#
  unit-contradiction (y , e) d0 = nonunit (- y) (begin
    π * - y                    ≈⟨ solve 3 (λ p y o → p :* :- y := o :+ :- (o :+ p :* y)) refl π y 1# ⟩
    1# + - (1# + π * y)        ≈⟨ +-congˡ (-‿cong (trans (sym e) d0)) ⟩
    1# + - 0#                  ≈⟨ trans (+-congˡ -0#≈0#) (+-identityʳ 1#) ⟩
    1#                         ∎)

------------------------------------------------------------------------
-- The core argument

module _ {d k : ℕ} (A′ B′ : Matrix d k) (v : Fin k → Carrier) (b : ℕ) (P : Fin k → Set (c ⊔ ℓ))
  (cls : ∀ e → P e ⊎ Σ[ z ∈ Carrier ] v e ≈ pow (suc b) * z)
  (eq : ∀ a c → weighted A′ B′ v a c ≈ I a c * pow b) where

  private
    -- Terms in P, and the multiple z of πᵇ⁺¹ removed from the others.
    vS zR : Fin k → Carrier
    vS e = [ (λ _ → v e) , (λ _ → 0#) ]′ (cls e)
    zR e = [ (λ _ → 0#) , proj₁ ]′ (cls e)

    split′ : ∀ e (x : P e ⊎ Σ[ z ∈ Carrier ] v e ≈ pow (suc b) * z)
      → v e ≈ [ (λ _ → v e) , (λ _ → 0#) ]′ x + pow (suc b) * [ (λ _ → 0#) , proj₁ ]′ x
    split′ e (inj₁ _) = trans (sym (+-identityʳ _)) (+-congˡ (sym (zeroʳ _)))
    split′ e (inj₂ (z , h)) = trans h (sym (+-identityˡ _))

    split : ∀ e → v e ≈ vS e + pow (suc b) * zR e
    split e = split′ e (cls e)

    C N : Matrix d d
    C a c = sum (λ e → (A′ a e * zR e) * B′ c e)
    N a c = I a c + π * (- C a c)

    decomp : ∀ a c → weighted A′ B′ vS a c + pow (suc b) * C a c ≈ weighted A′ B′ v a c
    decomp a c = begin
      sum (λ e → (A′ a e * vS e) * B′ c e) + pow (suc b) * C a c
        ≈⟨ +-congˡ (*-distribˡ-sum (pow (suc b)) (λ e → (A′ a e * zR e) * B′ c e)) ⟩
      sum (λ e → (A′ a e * vS e) * B′ c e) + sum (λ e → pow (suc b) * ((A′ a e * zR e) * B′ c e))
        ≈⟨ sym (∑-distrib-+ (λ e → (A′ a e * vS e) * B′ c e) (λ e → pow (suc b) * ((A′ a e * zR e) * B′ c e))) ⟩
      sum (λ e → (A′ a e * vS e) * B′ c e + pow (suc b) * ((A′ a e * zR e) * B′ c e))
        ≈⟨ sum-cong-≋ (λ e → trans (solve 5 (λ x y z p u → x :* y :* z :+ p :* (x :* u :* z) := x :* (y :+ p :* u) :* z) refl (A′ a e) (vS e) (B′ c e) (pow (suc b)) (zR e))
                                 (*-congʳ (*-congˡ (sym (split e))))) ⟩
      sum (λ e → (A′ a e * v e) * B′ c e) ∎

    entry : ∀ a c → weighted A′ B′ vS a c ≈ N a c * pow b
    entry a c = begin
      weighted A′ B′ vS a c
        ≈⟨ solve 2 (λ x y → x := (x :+ y) :+ :- y) refl (weighted A′ B′ vS a c) (pow (suc b) * C a c) ⟩
      (weighted A′ B′ vS a c + pow (suc b) * C a c) + - (pow (suc b) * C a c)
        ≈⟨ +-cong (trans (decomp a c) (eq a c)) refl ⟩
      I a c * pow b + - (pow (suc b) * C a c)
        ≈⟨ solve 4 (λ i q p x → i :* q :+ :- (p :* q :* x) := (i :+ p :* (:- x)) :* q) refl (I a c) (pow b) π (C a c) ⟩
      N a c * pow b ∎

    N≡I : ∀ i j → N i j IQ.≡π Iq i j
    N≡I i j = - C i j , +-congʳ (I≈ i j)

    detN≢0 : ¬ det {d} N ≈ 0#
    detN≢0 = det-≡π-nonzero {d} N N≡I

    detW : det {d} (weighted A′ B′ vS) ≈ det {d} N * ∏ {d} (λ _ → pow b)
    detW = trans (det-cong {M = weighted A′ B′ vS} {N = λ i j → N i j * pow b} entry)
                 (det-column-scale {d} (λ _ → pow b) N)

    detW≢0 : ¬ det {d} (weighted A′ B′ vS) ≈ 0#
    detW≢0 h with domain _ _ (trans (sym detW) h)
    ... | inj₁ h′ = detN≢0 h′
    ... | inj₂ h′ = ∏-nonzero {d} (λ _ → pow b) (λ _ → pow≉0 b) h′

    F : Word k d → Carrier
    F K = (minor A′ (allFin d) K * ∏ (λ i → vS (lookup K i))) * minor B′ (allFin d) K

    vS-P : ∀ e (x : P e ⊎ Σ[ z ∈ Carrier ] v e ≈ pow (suc b) * z)
      → ¬ [ (λ _ → v e) , (λ _ → 0#) ]′ x ≈ 0# → P e
    vS-P e (inj₁ p) _ = p
    vS-P e (inj₂ _) nz = ⊥-elim (nz refl)

    pick : Σ[ K ∈ Word k d ] ¬ F K ≈ 0#
    pick with search d F
    ... | inj₁ h = ⊥-elim (detW≢0 (trans (weighted-cauchy-binet A′ B′ vS)
                     (box-vanishes {m = k} {d = d} _ (λ S → trans (*-congˡ (h S)) (zeroʳ _)))))
    ... | inj₂ r = r

  core : Σ[ K ∈ Word k d ] (¬ minor A′ (allFin d) K ≈ 0#) × (¬ minor B′ (allFin d) K ≈ 0#)
       × (∀ i → P (lookup K i))
  core with pick
  ... | K , nz = K
    , (λ h → nz (trans (*-congʳ (trans (*-congʳ h) (zeroˡ _))) (zeroˡ _)))
    , (λ h → nz (trans (*-congˡ h) (zeroʳ _)))
    , (λ i → vS-P (lookup K i) (cls (lookup K i))
        (λ h → nz (trans (*-congʳ (trans (*-congˡ (∏-hit _ i h)) (zeroʳ _))) (zeroˡ _))))
