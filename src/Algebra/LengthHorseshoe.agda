{-# OPTIONS --safe --without-K #-}
-- Additivity of length for a submodule N of a cokernel M.
-- Let M = coker A with A : n × n, det A ≠ 0, and let N be the image of the relations B′ : b × n,
-- so that M/N = coker [A; B′].  The pullback of A and B′ (`Freyd.RowIntersection.Pullback`) gives a
-- relation matrix Pm : g × b for N, which `Algebra.LengthSquareFactors` replaces by a square P′ : b × b.
-- With Sm : n × n the top rows of the Smith form of [A; B′], the matrices
--     H1 = [A 0; B′ I]   and   T = [Sm UB; 0 P′]
-- have the same row space.  Then `length-additive-through` and `vsum-generators-last` give
--     vsum (smith A) ≡ vsum (smith Sm) + vsum (smith P′).
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthHorseshoe {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; -_; semiring; refl; sym; trans; +-cong; +-assoc; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; zeroʳ; zeroˡ; *-identityʳ; *-congˡ; *-congʳ)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing R (λ _ → nothing)) using (solve; _⊕_; _⊜_)
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-assoc; ·-identityˡ; ·-identityʳ; ·-cong; I)
open import Matrix.BlockCat semiring
open import Matrix.BlockTriangularDeterminant R using (ut)
open import Matrix.Determinant R using (det; det-identity)
open import Matrix.Equivalence R using (Equivalent)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ⊞-comm; ·-distribʳ-⊞; ·-distribˡ-⊞)
open import Freyd.RingBridge R using (zero-·; negM)
open import Freyd.Kernel R using (WeakKernel; neg-cancelˡ)
import Freyd.RowIntersection R as RI
open import Freyd.RelativeImage R using (Through)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer)
open import Algebra.SmithLocalExponents R using (vsum)
open import Algebra.SmithDeterminantLength R E M using (det-nz; det-pivots-nz)
open import Algebra.LengthAdditive R using (det-ut-nz)
open import Algebra.DeterminantEquivalent R using (det-equivalent-assoc)
open import Algebra.SmithTopRows R using (through-top; top-through; smith-zero-rows)
open import Algebra.LengthEquivalentRectangular R E M using (module Top)
open import Algebra.LengthSquareFactors R E M using (pad; square; square-from; square-to)
open import Algebra.LengthGeneratorsLast R E M using (h1; h1-equivalent; vsum-generators-last)
open import Algebra.LengthAdditiveThrough R E M using (length-additive-through)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-Zl : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-Zl X i j = +-identityˡ _

  ⊞-Zr : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-Zr X i j = +-identityʳ _

  from-zero : ∀ {m n} (D1 D2 : Matrix m n) → (D1 ⊞ D2) ≋ Zm → D2 ≋ negM D1
  from-zero D1 D2 e i j = trans (sym (+-identityˡ _))
    (trans (+-cong (sym (-‿inverseˡ (D1 i j))) refl)
    (trans (+-assoc _ _ _) (trans (+-cong refl (e i j)) (+-identityʳ _))))

  neg-·ˡ : ∀ {k p n} (D : Matrix k p) (X : Matrix p n) → (negM D · X) ≋ negM (D · X)
  neg-·ˡ D X = from-zero (D · X) (negM D · X) (neg-cancelˡ D X)

  gl : ∀ {a y z q : Carrier} → a + z ≈ y + q → a + - y ≈ q + - z
  gl {a} {y} {z} {q} h = trans (sym (trans (trans i1a (+-cong refl (-‿inverseʳ z))) (+-identityʳ _)))
      (trans i1b (trans (+-cong h refl) (trans i2a (trans (+-cong refl (-‿inverseʳ y)) (+-identityʳ _)))))
    where
    i1a : (a + z) + (- y + - z) ≈ (a + - y) + (z + - z)
    i1a = solve 4 (λ a z ny nz → ((a ⊕ z) ⊕ (ny ⊕ nz)) ⊜ ((a ⊕ ny) ⊕ (z ⊕ nz))) refl a z (- y) (- z)
    i1b : (a + z) + (- y + - z) ≈ (a + z) + (- y + - z)
    i1b = refl
    i2a : (y + q) + (- y + - z) ≈ (q + - z) + (y + - y)
    i2a = solve 4 (λ y q ny nz → ((y ⊕ q) ⊕ (ny ⊕ nz)) ⊜ ((q ⊕ nz) ⊕ (y ⊕ ny))) refl y q (- y) (- z)

  -- X·A + Z·B′ = Y·A + Q·B′  gives  (X − Y)·A = (Q − Z)·B′.
  cancel-diff : ∀ {r n b} {A : Matrix n n} {B′ : Matrix b n} (X Y : Matrix r n) (Z Q : Matrix r b) →
    ((X · A) ⊞ (Z · B′)) ≋ ((Y · A) ⊞ (Q · B′)) → ((X ⊞ negM Y) · A) ≋ ((Q ⊞ negM Z) · B′)
  cancel-diff {A = A} {B′} X Y Z Q h i j =
    trans (·-distribʳ-⊞ X (negM Y) A i j)
      (trans (+-cong refl (neg-·ˡ Y A i j))
        (trans (gl (h i j))
          (sym (trans (·-distribʳ-⊞ Q (negM Z) B′ i j) (+-cong refl (neg-·ˡ Z B′ i j))))))

  absorb : ∀ {m n} (Zq Qr : Matrix m n) → (Zq ⊞ (Qr ⊞ negM Zq)) ≋ Qr
  absorb Zq Qr i j = trans (solve 3 (λ z q nz → (z ⊕ (q ⊕ nz)) ⊜ (q ⊕ (z ⊕ nz))) refl (Zq i j) (Qr i j) (- Zq i j))
    (trans (+-cong refl (-‿inverseʳ (Zq i j))) (+-identityʳ _))

  nz-rev : ∀ {n} {X Y : Matrix n n} → Equivalent X Y → ¬ (det Y ≈ 0#) → ¬ (det X ≈ 0#)
  nz-rev e dy z = dy (trans (proj₂ (proj₁ (det-equivalent-assoc e))) (trans (*-congʳ z) (zeroˡ _)))

module Horseshoe (WK : WeakKernel) (U : Uniformizer) {n b : ℕ} (A : Matrix n n) (B′ : Matrix b n) where
  private
    module PB = RI.Pullback WK A B′
    module _ where
      open PB public using (generators; preimage; rightCoefficients; agrees)

  g : ℕ
  g = PB.generators

  V : Matrix g n
  V = PB.preimage

  Pm : Matrix g b
  Pm = PB.rightCoefficients

  rp : S.Result (pad Pm)
  rp = S.smith (pad Pm)

  -- The square presentation of N.
  P′ : Matrix b b
  P′ = square Pm rp

  -- The presentation of M/N = coker [A; B′], reduced to its top n rows.
  S0 : Matrix (n ℕ.+ b) n
  S0 = vcat A B′

  ra : S.Result S0
  ra = S.smith S0

  Sm : Matrix n n
  Sm = Top.Asq U ra

  private
    Uu : Matrix n (n ℕ.+ b)
    Uu = proj₁ (through-top (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra)))

    hU : (Uu · S0) ≋ Sm
    hU = proj₂ (through-top (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra)))

    Wm : Matrix (n ℕ.+ b) n
    Wm = proj₁ (top-through (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra)))

    hW : (Wm · Sm) ≋ S0
    hW = proj₂ (top-through (S.Result.equivalent ra) (smith-zero-rows (S.Result.normal ra)))

    UA : Matrix n n
    UA i k = Uu i (k ↑ˡ b)

  UB : Matrix n b
  UB i k = Uu i (n ↑ʳ k)

  private
    WA : Matrix n n
    WA i k = Wm (i ↑ˡ b) k

    WB : Matrix b n
    WB i k = Wm (n ↑ʳ i) k

    sumSm : Sm ≋ ((UA · A) ⊞ (UB · B′))
    sumSm = ≋-trans (≋-sym hU) (≋-trans (·-cong (hcat-eta n b Uu) ≋-refl) (hcat-vcat UA UB A B′))

    WA-Sm : (WA · Sm) ≋ A
    WA-Sm i j = trans (hW (i ↑ˡ b) j) (≡⇒≈ (vcat-↑ˡ A B′ i j))
      where ≡⇒≈ : ∀ {x y : Carrier} → x P.≡ y → x ≈ y
            ≡⇒≈ P.refl = refl

    WB-Sm : (WB · Sm) ≋ B′
    WB-Sm i j = trans (hW (n ↑ʳ i) j) (≡⇒≈ (vcat-↑ʳ A B′ i j))
      where ≡⇒≈ : ∀ {x y : Carrier} → x P.≡ y → x ≈ y
            ≡⇒≈ P.refl = refl

    Q : Matrix b g
    Q = proj₁ (square-from Pm rp)

    qf : (Q · Pm) ≋ P′
    qf = proj₂ (square-from Pm rp)

    Wp : Matrix g b
    Wp = proj₁ (square-to Pm rp)

    wp : (Wp · P′) ≋ Pm
    wp = proj₂ (square-to Pm rp)

    -- Row blocks of the second inclusion.
    row-block : ∀ {r} (X Yt : Matrix r n) (Qr : Matrix r b) →
      (X · Sm) ≋ ((Yt · A) ⊞ (Qr · B′)) →
      ∃ λ (Y : Matrix r b) → ((X · UB) ⊞ (Y · P′)) ≋ Qr
    row-block X Yt Qr h = (L · Wp) , ≋-trans (⊞-cong ≋-refl yp) (absorb (X · UB) Qr)
      where
      Xq = X · UA
      Zq = X · UB
      split : (X · Sm) ≋ ((Xq · A) ⊞ (Zq · B′))
      split = ≋-trans (·-cong ≋-refl sumSm)
        (≋-trans (·-distribˡ-⊞ X (UA · A) (UB · B′))
          (⊞-cong (≋-sym (·-assoc X UA A)) (≋-sym (·-assoc X UB B′))))
      eq : ((Xq ⊞ negM Yt) · A) ≋ ((Qr ⊞ negM Zq) · B′)
      eq = cancel-diff {A = A} {B′ = B′} Xq Yt Zq Qr (≋-trans (≋-sym split) h)
      fac = PB.factor (Xq ⊞ negM Yt) (Qr ⊞ negM Zq) eq
      L = proj₁ fac
      yp : ((L · Wp) · P′) ≋ (Qr ⊞ negM Zq)
      yp = ≋-trans (·-assoc L Wp P′) (≋-trans (·-cong ≋-refl wp) (proj₂ (proj₂ fac)))

    rowH1 : ∀ {r} (a : Matrix r n) (d : Matrix r b) →
      (hcat a d · h1 A B′) ≋ hcat ((a · A) ⊞ (d · B′)) ((a · Zm {n} {b}) ⊞ (d · I))
    rowH1 a d = ≋-trans (hcat-vcat a d (hcat A Zm) (hcat B′ I))
      (≋-trans (⊞-cong (·-hcat a A Zm) (·-hcat d B′ I))
        (hcat-⊞ (a · A) (d · B′) (a · Zm) (d · I)))

    rowT : ∀ {r} (a : Matrix r n) (d : Matrix r b) →
      (hcat a d · ut Sm UB P′) ≋ hcat ((a · Sm) ⊞ (d · Zm {b} {n})) ((a · UB) ⊞ (d · P′))
    rowT a d = ≋-trans (hcat-vcat a d (hcat Sm UB) (hcat Zm P′))
      (≋-trans (⊞-cong (·-hcat a Sm UB) (·-hcat d Zm P′))
        (hcat-⊞ (a · Sm) (d · Zm) (a · UB) (d · P′)))

    X1 : Matrix (n ℕ.+ b) (n ℕ.+ b)
    X1 = vcat (hcat UA UB) (hcat (negM (Q · V)) (Q · Pm))

    EQ : ((Q · Pm) · B′) ≋ ((Q · V) · A)
    EQ = ≋-trans (·-assoc Q Pm B′) (≋-trans (·-cong ≋-refl (≋-sym PB.agrees)) (≋-sym (·-assoc Q V A)))

  -- [A 0; B′ I] and [Sm UB; 0 P′] have the same row space.
  through-h1 : Through (h1 A B′) (ut Sm UB P′)
  through-h1 = X1 , ≋-trans (vcat-· (hcat UA UB) (hcat (negM (Q · V)) (Q · Pm)) (h1 A B′))
    (vcat-cong
      (≋-trans (rowH1 UA UB) (hcat-cong (≋-sym sumSm) (≋-trans (⊞-cong (zr UA) (·-identityʳ UB)) (⊞-Zl UB))))
      (≋-trans (rowH1 (negM (Q · V)) (Q · Pm))
        (hcat-cong
          (≋-trans (⊞-cong ≋-refl EQ) (≋-trans (⊞-comm _ _) (neg-cancelˡ (Q · V) A)))
          (≋-trans (⊞-cong (zr (negM (Q · V))) (·-identityʳ (Q · Pm))) (≋-trans (⊞-Zl (Q · Pm)) qf)))))

  through-t : Through (ut Sm UB P′) (h1 A B′)
  through-t = X2 , ≋-trans (vcat-· (hcat WA Y1) (hcat WB Y2) (ut Sm UB P′))
    (vcat-cong
      (≋-trans (rowT WA Y1)
        (hcat-cong (≋-trans (⊞-cong WA-Sm (zr Y1)) (⊞-Zr A)) y1p))
      (≋-trans (rowT WB Y2)
        (hcat-cong (≋-trans (⊞-cong WB-Sm (zr Y2)) (⊞-Zr B′)) y2p)))
    where
    r1 = row-block WA I Zm (≋-trans WA-Sm (≋-trans (≋-sym (·-identityˡ A))
           (≋-trans (≋-sym (⊞-Zr (I · A))) (⊞-cong ≋-refl (≋-sym (zero-· B′))))))
    r2 = row-block WB Zm I (≋-trans WB-Sm (≋-trans (≋-sym (·-identityˡ B′))
           (≋-trans (≋-sym (⊞-Zl (I · B′))) (⊞-cong (≋-sym (zero-· A)) ≋-refl))))
    Y1 = proj₁ r1
    y1p = proj₂ r1
    Y2 = proj₁ r2
    y2p = proj₂ r2
    X2 : Matrix (n ℕ.+ b) (n ℕ.+ b)
    X2 = vcat (hcat WA Y1) (hcat WB Y2)

  -- Additivity of length: len (coker A) = len (coker Sm) + len (coker P′), where coker Sm = M/N and
  -- coker P′ ≅ N.
  length-additive-horseshoe :
    (nzA : ∀ i → i < n → ¬ (factor (S.Result.normal (S.smith A)) i ≈ 0#))
    (nzB : ∀ i → i < n → ¬ (factor (S.Result.normal (S.smith Sm)) i ≈ 0#))
    (nzS : ∀ i → i < b → ¬ (factor (S.Result.normal (S.smith P′)) i ≈ 0#)) →
    vsum U (factor (S.Result.normal (S.smith A))) n nzA P.≡
      vsum U (factor (S.Result.normal (S.smith Sm))) n nzB ℕ.+ vsum U (factor (S.Result.normal (S.smith P′))) b nzS
  length-additive-horseshoe nzA nzB nzS = P.trans (P.sym (vsum-generators-last U (S.smith A) nzA rH nzH))
      (length-additive-through U UB rH (S.smith Sm) (S.smith P′) nzH nzB nzS through-h1 through-t)
    where
    rH = S.smith (h1 A B′)
    a≢0 = det-nz U (S.smith A) nzA
    1≢0 : ¬ (1# ≈ 0#)
    1≢0 e = a≢0 (trans (sym (*-identityʳ _)) (trans (*-congˡ e) (zeroʳ _)))
    i≢0 : ¬ (det (I {b}) ≈ 0#)
    i≢0 z = 1≢0 (trans (sym (det-identity b)) z)
    nzH = det-pivots-nz rH (nz-rev (h1-equivalent A B′) (det-ut-nz U A Zm I a≢0 i≢0))
