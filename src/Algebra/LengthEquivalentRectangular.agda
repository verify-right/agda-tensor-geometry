{-# OPTIONS --safe --without-K #-}
-- Equivalent tall matrices have equal total pivot exponents.
-- For A, B : (n+r) × n with B = U′·A·V′ (U′, V′ invertible) and Smith forms of A and B, the sums of the
-- first n local exponents agree:
--     v_π(d₀(A)) + ⋯ + v_π(d_{n−1}(A)) = v_π(d₀(B)) + ⋯ + v_π(d_{n−1}(B)).
-- The pivots of A are those of the square matrix A′ formed by the first n rows of U·A
-- (`Algebra.SmithTopRows`), because det A′ is associate to the product of the pivots. A′·V′ and the
-- corresponding B′ factor through each other, so `local-length-presentation` applies;
-- `Algebra.DeterminantEquivalent` relates A′ and A′·V′.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthEquivalentRectangular {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; _↑ˡ_; toℕ)
open import Data.Fin.Properties using (toℕ-↑ˡ)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; I)
open import Matrix.Equivalence R using (Equivalent; Invertible; invertible-I; left-factor; right-factor; left-invertible; right-invertible; certificate)
open Invertible
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Triangular R using (prod-cong; upper)
open import Freyd.RelativeImage R using (Through)
import Algebra.EuclideanSmith R E M as S
import Algebra.SmithShape R as SS
open import Algebra.SmithDivisors R using (factor; product)
open import Algebra.SmithEntries R using (δ; smith-entry)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation)
open import Algebra.SmithLocalExponents R using (vsum; product-nz; valuation-product; exponent-assoc)
open import Algebra.SmithDeterminantLength R E M using (prod-product; det-valuation; det-nz; det-pivots-nz)
open import Algebra.SmithLocalLength R E M using (local-length-presentation)
open import Algebra.DeterminantEquivalent R using (det-equivalent-assoc; valuation-equivalent)
open import Algebra.SmithTopRows R using (top-rows; through-top; top-through; smith-zero-rows)

private
  δ-diag′ : ∀ {m n} (i : Fin m) (j : Fin n) → toℕ i P.≡ toℕ j → δ i j ≈ 1#
  δ-diag′ i j eq = P.subst (λ b → (if b then 1# else 0#) ≈ 1#) (P.sym (dec-true (toℕ i NP.≟ toℕ j) eq)) refl

  δ-off : ∀ {m n} (i : Fin m) (j : Fin n) → toℕ j < toℕ i → δ i j ≈ 0#
  δ-off i j lt = P.subst (λ b → (if b then 1# else 0#) ≈ 0#)
    (P.sym (dec-false (toℕ i NP.≟ toℕ j) (λ p → NP.<⇒≢ lt (P.sym p)))) refl

  ≡⇒≈ : ∀ {x y} → x P.≡ y → x ≈ y
  ≡⇒≈ P.refl = refl

  -- Through is transitive and stable under right multiplication.
  thr-trans : ∀ {a b p n} {A : Matrix a n} {B : Matrix b n} {C : Matrix p n} →
    Through A B → Through B C → Through A C
  thr-trans {A = A} (V , p) (W , q) =
    W · V , ≋-trans (·-assoc W V A) (≋-trans (·-cong {A = W} ≋-refl p) q)

  thr-right : ∀ {a p n} {A : Matrix a n} {Y : Matrix p n} → Through A Y → (V : Matrix n n) →
    Through (A · V) (Y · V)
  thr-right {A = A} (X , eq) V = X , ≋-trans (≋-sym (·-assoc X A V)) (·-cong {B = V} eq ≋-refl)

  nz-equiv : ∀ {n} {X Y : Matrix n n} → Equivalent X Y → ¬ (det X ≈ 0#) → ¬ (det Y ≈ 0#)
  nz-equiv e dx z = dx (trans (proj₂ (proj₂ (det-equivalent-assoc e)))
    (trans (*-congʳ z) (zeroˡ _)))

  val-irrel : (U : Uniformizer) {x : Carrier} (p q : ¬ (x ≈ 0#)) → valuation U x p P.≡ valuation U x q
  val-irrel U {x} p q = exponent-assoc U p q (1# , sym (*-identityʳ x)) (1# , sym (*-identityʳ x))

-- The determinant of the top n rows of a Smith form is the product of its pivots.
module _ {n r : ℕ} {D : Matrix (n ℕ.+ r) n} (s : SS.Smith D) where
  top-det : det (λ (i j : Fin n) → D (i ↑ˡ r) j) ≈ product (factor s) n
  top-det = trans
    (upper (λ (i j : Fin n) → D (i ↑ˡ r) j) (λ i j lt → trans (smith-entry s (i ↑ˡ r) j)
      (trans (*-congˡ (δ-off (i ↑ˡ r) j (P.subst (toℕ j <_) (P.sym (toℕ-↑ˡ i r)) lt))) (zeroʳ _))))
    (trans (prod-cong (λ i → trans (smith-entry s (i ↑ˡ r) i)
      (trans (*-cong (≡⇒≈ (P.cong (factor s) (toℕ-↑ˡ i r))) (δ-diag′ (i ↑ˡ r) i (toℕ-↑ˡ i r)))
        (*-identityʳ _))))
      (prod-product n (factor s)))

-- The first n rows A′ of U·A have det A′ associate to the product of the pivots, so
-- v_π(det A′) is the sum of the first n pivot exponents.
module Top (U : Uniformizer) {n r : ℕ} {A : Matrix (n ℕ.+ r) n} (ra : S.Result A) where
  s = S.Result.normal ra
  e = S.Result.equivalent ra

  Asq : Matrix n n
  Asq = top-rows e (smith-zero-rows s)

  private
    Dtop : Matrix n n
    Dtop i j = S.Result.D ra (i ↑ˡ r) j

    eqTop : Equivalent Asq Dtop
    eqTop = record
      { left-factor = I ; right-factor = right-factor e
      ; left-invertible = invertible-I ; right-invertible = right-invertible e
      ; certificate = ≋-trans (·-cong {B = right-factor e} (·-identityˡ Asq) ≋-refl)
          (λ i j → certificate e (i ↑ˡ r) j) }

  vsum-det : (nz : ∀ i → i < n → ¬ (factor s i ≈ 0#)) →
    ∃ λ (d≢0 : ¬ (det Asq ≈ 0#)) → valuation U (det Asq) d≢0 P.≡ vsum U (factor s) n nz
  vsum-det nz = dA≢0 , P.trans (valuation-equivalent eqTop U dA≢0 dD≢0)
    (P.trans (exponent-assoc U dD≢0 (product-nz U _ _ nz)
        (1# , trans (sym pe) (sym (*-identityʳ _))) (1# , trans pe (sym (*-identityʳ _))))
      (valuation-product U _ _ nz))
    where
    pe = top-det s
    dD≢0 : ¬ (det Dtop ≈ 0#)
    dD≢0 z = product-nz U _ _ nz (trans (sym pe) z)
    dA≢0 : ¬ (det Asq ≈ 0#)
    dA≢0 z = dD≢0 (trans (proj₂ (proj₁ (det-equivalent-assoc eqTop))) (trans (*-congʳ z) (zeroˡ _)))

module _ (U : Uniformizer) {n r : ℕ} {A B : Matrix (n ℕ.+ r) n} (e : Equivalent A B)
  (ra : S.Result A) (rb : S.Result B)
  (nzA : ∀ i → i < n → ¬ (factor (S.Result.normal ra) i ≈ 0#))
  (nzB : ∀ i → i < n → ¬ (factor (S.Result.normal rb) i ≈ 0#)) where

  private
    module TA = Top U ra
    module TB = Top U rb
    V′ = right-factor e
    U′ = left-factor e

    -- A·V′ and B factor through each other.
    thr-AB : Through (A · V′) B
    thr-AB = U′ , ≋-trans (≋-sym (·-assoc U′ A V′)) (certificate e)

    thr-BA : Through B (A · V′)
    thr-BA = inverse (left-invertible e) ,
      ≋-trans (·-cong {B = B} ≋-refl (≋-sym thr-eq)) (≋-trans (≋-sym (·-assoc _ U′ (A · V′))) (≋-trans (·-cong {B = A · V′} (left (left-invertible e)) ≋-refl) (·-identityˡ _)))
      where thr-eq = proj₂ thr-AB

    eqV : Equivalent TA.Asq (TA.Asq · V′)
    eqV = record
      { left-factor = I ; right-factor = V′
      ; left-invertible = invertible-I ; right-invertible = right-invertible e
      ; certificate = ·-cong {B = V′} (·-identityˡ TA.Asq) ≋-refl }

    thr1 : Through (TA.Asq · V′) (TB.Asq)
    thr1 = thr-trans (thr-right (top-through (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra))) V′)
             (thr-trans thr-AB (through-top (S.Result.equivalent rb) (smith-zero-rows (S.Result.normal rb))))

    thr2 : Through TB.Asq (TA.Asq · V′)
    thr2 = thr-trans (top-through (S.Result.equivalent rb) (smith-zero-rows (S.Result.normal rb)))
             (thr-trans thr-BA (thr-right (through-top (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra))) V′))

  -- Generic in the Smith results rM, rN so that nothing is normalised.
  private
    chain : (rM : S.Result (TA.Asq · V′)) (rN : S.Result TB.Asq)
      (dA≢0 : ¬ (det TA.Asq ≈ 0#)) (dB≢0 : ¬ (det TB.Asq ≈ 0#))
      (dAV : ¬ (det (TA.Asq · V′) ≈ 0#)) →
      valuation U (det TA.Asq) dA≢0 P.≡ valuation U (det TB.Asq) dB≢0
    chain rM rN dA≢0 dB≢0 dAV =
      P.trans (valuation-equivalent eqV U dA≢0 dAV)
      (P.trans (P.trans (val-irrel U dAV (det-nz U rM nzM)) (det-valuation U rM nzM))
        (P.trans (local-length-presentation U rM rN thr1 thr2 n nzM nzN)
          (P.trans (P.sym (det-valuation U rN nzN)) (val-irrel U (det-nz U rN nzN) dB≢0))))
      where
      nzM = det-pivots-nz rM dAV
      nzN = det-pivots-nz rN dB≢0

  -- The sum of the first n pivot exponents is invariant under equivalence of tall matrices.
  length-equivalent-rectangular :
    vsum U (factor (S.Result.normal ra)) n nzA P.≡ vsum U (factor (S.Result.normal rb)) n nzB
  length-equivalent-rectangular = go (TA.vsum-det nzA) (TB.vsum-det nzB)
    where
    go : (∃ λ (d : ¬ (det TA.Asq ≈ 0#)) → valuation U (det TA.Asq) d P.≡ vsum U (factor (S.Result.normal ra)) n nzA) →
         (∃ λ (d : ¬ (det TB.Asq ≈ 0#)) → valuation U (det TB.Asq) d P.≡ vsum U (factor (S.Result.normal rb)) n nzB) →
         vsum U (factor (S.Result.normal ra)) n nzA P.≡ vsum U (factor (S.Result.normal rb)) n nzB
    go (dA≢0 , pa) (dB≢0 , pb) =
      P.trans (P.sym pa) (P.trans (chain (S.smith (TA.Asq · V′)) (S.smith TB.Asq) dA≢0 dB≢0 (nz-equiv eqV dA≢0)) pb)
