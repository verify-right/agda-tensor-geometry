{-# OPTIONS --safe --without-K #-}
-- A basis of the intersection of two saturated integer lattices, and supermodularity of the covolume.
--
-- Let BU : ℤ^n × a and BV : ℤ^n × b have integral left inverses PU and PV. Their columns are then bases of
-- saturated lattices L₁, L₂ ⊂ ℤⁿ, and every saturated lattice has such a basis.
--
-- Results.
--   * `intersection-basis`: L₁ ∩ L₂ has a basis W with an integral left inverse M, and coordinate matrices
--     CU, CV with BU·CU = W = BV·CV.
--   * `supermodular-saturated`: covol² J · covol² W ≤ covol² BU · covol² BV, where J is a basis of the
--     saturation of L₁ + L₂. The only hypotheses are the two left inverses.
--
-- Proof of the first result. A vector y lies in L₁ iff BU·(PU·y) = y, that is, (I − BU·PU)·y = 0. Hence
-- L₁ ∩ L₂ is the kernel of the stacked matrix [I − BU·PU ; I − BV·PV], and `Arithmetic.KernelBasis` gives
-- W and M. Take CU = PU·W and CV = PV·W.
-- The second result is `Stuhler.IntegerCovolume.supermodular-bases`; the ranks satisfy rank W ≤ a, b because
-- CU and CV have left inverses. The saturation of [W | u | v] is that of [BU | BV], since the spans agree.
-- Source: U. Stuhler, Arch. Math. 27 (1976), 604–610; lattice form as used by Chen–Yuan, arXiv:2611.28474v2.
module Arithmetic.IntersectionBasis where

open import Data.Nat.Base as ℕ using (ℕ; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Integer.Base as ℤ using ()
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (hcat; vcat; vcat-·; vcat-↑ˡ; vcat-↑ʳ; fin-cases)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (InSpan; MeetsIn; left-inverse-independent)
open import Matrix.SpanSum ZP.+-*-commutativeRing using (span-product; span-basis; span-join; span-join⁻¹)
open import Freyd.Presentation (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_⊞_; ·-distribʳ-⊞)
open import Freyd.RingBridge ZP.+-*-commutativeRing using (negM)
open import Freyd.SplitExact ZP.+-*-commutativeRing using (negM-·ˡ)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.SumIndependence using (SaturationBasis)
open import Arithmetic.KernelBasis using (KernelBasis; kernel-basis)
open import Arithmetic.KernelDimension using (independent-≤)
open import Arithmetic.SpanSplit using (split-span)
open import Stuhler.IntegerCovolume using (covol²; supermodular-bases)

------------------------------------------------------------------------
-- The equations of a saturated lattice

-- The matrix I − B·P, whose kernel is span B when P·B = I.
equations : ∀ {n a} → Matrix n a → Matrix a n → Matrix n n
equations B P = I ⊞ negM (B · P)

equations-· : ∀ {n a k} (B : Matrix n a) (P : Matrix a n) (Y : Matrix n k) i j →
  (equations B P · Y) i j ≡ Y i j ℤ.- (B · (P · Y)) i j
equations-· B P Y i j = trans (·-distribʳ-⊞ I (negM (B · P)) Y i j)
  (cong₂ ℤ._+_ (·-identityˡ Y i j) (trans (negM-·ˡ (B · P) Y i j) (cong ℤ.-_ (·-assoc B P Y i j))))

solves⇒fixed : ∀ {n a k} (B : Matrix n a) (P : Matrix a n) (Y : Matrix n k) →
  equations B P · Y ≋ O → B · (P · Y) ≋ Y
solves⇒fixed B P Y z i j = sym (ZP.i-j≡0⇒i≡j (Y i j) _ (trans (sym (equations-· B P Y i j)) (z i j)))

fixed⇒solves : ∀ {n a k} (B : Matrix n a) (P : Matrix a n) (Y : Matrix n k) →
  B · (P · Y) ≋ Y → equations B P · Y ≋ O
fixed⇒solves B P Y e i j = trans (equations-· B P Y i j) (ZP.i≡j⇒i-j≡0 (sym (e i j)))

-- The projection B·P fixes span B.
span-fixed : ∀ {n a} (B : Matrix n a) (P : Matrix a n) → P · B ≋ I → ∀ y → InSpan B y → B · (P · y) ≋ y
span-fixed B P e y (X , h) = ≋-trans (·-cong {A = B} ≋-refl coordinates) h
  where
  coordinates : P · y ≋ X
  coordinates = ≋-trans (·-cong {A = P} ≋-refl (≋-sym h))
    (≋-trans (≋-sym (·-assoc P B X)) (≋-trans (·-cong {B = X} e ≋-refl) (·-identityˡ X)))

------------------------------------------------------------------------
-- The intersection

record IntersectionBasis {n a b} (BU : Matrix n a) (BV : Matrix n b) : Set where
  field
    rank : ℕ
    W : Matrix n rank
    M : Matrix rank n
    CU : Matrix a rank
    CV : Matrix b rank
    retract : M · W ≋ I
    factor-U : BU · CU ≋ W
    factor-V : BV · CV ≋ W
    meets : MeetsIn BU BV W

intersection-basis : ∀ {n a b} (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) →
  PU · BU ≋ I → PV · BV ≋ I → IntersectionBasis BU BV
intersection-basis {n} BU BV PU PV eU eV = record
  { rank = rank ; W = W ; M = M ; CU = PU · W ; CV = PV · W
  ; retract = retract
  ; factor-U = solves⇒fixed BU PU W λ i j →
      trans (sym (vcat-↑ˡ (EU · W) (EV · W) i j)) (blocks (i ↑ˡ n) j)
  ; factor-V = solves⇒fixed BV PV W λ i j →
      trans (sym (vcat-↑ʳ (EU · W) (EV · W) i j)) (blocks (n ↑ʳ i) j)
  ; meets = λ y inU inV → M · y , spans y (stacked y
      (fixed⇒solves BU PU y (span-fixed BU PU eU y inU))
      (fixed⇒solves BV PV y (span-fixed BV PV eV y inV)))
  }
  where
  EU = equations BU PU
  EV = equations BV PV
  open KernelBasis (kernel-basis (vcat EU EV))
  blocks : vcat (EU · W) (EV · W) ≋ O
  blocks = ≋-trans (≋-sym (vcat-· EU EV W)) kills
  stacked : ∀ (y : Matrix n 1) → EU · y ≋ O → EV · y ≋ O → vcat EU EV · y ≋ O
  stacked y zU zV = ≋-trans (vcat-· EU EV y) (fin-cases n n (λ i → ∀ j → vcat (EU · y) (EV · y) i j ≡ O i j)
    (λ i j → trans (vcat-↑ˡ (EU · y) (EV · y) i j) (zU i j))
    (λ i j → trans (vcat-↑ʳ (EU · y) (EV · y) i j) (zV i j)))

-- The intersection has rank at most the rank of either lattice.
rank-≤ : ∀ {n a p} (B : Matrix n a) (C : Matrix a p) (W : Matrix n p) (M : Matrix p n) →
  M · W ≋ I → B · C ≋ W → p ℕ.≤ a
rank-≤ B C W M MW BC = independent-≤ C (left-inverse-independent {A = C} (M · B)
  (≋-trans (·-assoc M B C) (≋-trans (·-cong {A = M} ≋-refl BC) MW)))

------------------------------------------------------------------------
-- Supermodularity

-- A basis J = Split.J of the saturation of span [BU | BV] with covol² J · covol² W ≤ covol² BU · covol² BV.
Supermodular : ∀ {n a b p} → Matrix n a → Matrix n b → Matrix n p → Set
Supermodular BU BV W = ∃ λ r → ∃ λ (S : Split (hcat BU BV) r) →
  covol² (Split.J S) ℕ.* covol² W ℕ.≤ covol² BU ℕ.* covol² BV

private
  -- The case a = p + q, b = p + m required by `supermodular-bases`.
  with-ranks : ∀ {n a b p} q m → a ≡ p ℕ.+ q → b ≡ p ℕ.+ m →
    (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) → PU · BU ≋ I → PV · BV ≋ I →
    (CU : Matrix a p) (CV : Matrix b p) (W : Matrix n p) (M : Matrix p n) →
    M · W ≋ I → BU · CU ≋ W → BV · CV ≋ W → MeetsIn BU BV W → Supermodular BU BV W
  with-ranks {n} {p = p} q m refl refl BU BV PU PV eU eV CU CV W M MW bu bv meet =
    finish (supermodular-bases BU BV CU CV W M MW bu bv
      (left-inverse-independent {A = BU} PU eU) (left-inverse-independent {A = BV} PV eV) meet)
    where
    finish : (∃ λ (u : Matrix n q) → ∃ λ (v : Matrix n m) →
        (∃ λ T → Invertible T × hcat W u ≋ BU · T) × (∃ λ T → Invertible T × hcat W v ≋ BV · T) ×
        ∃ λ (S : SaturationBasis (hcat (hcat W u) v)) →
          covol² (SaturationBasis.J S) ℕ.* covol² W ℕ.≤ covol² BU ℕ.* covol² BV) →
      Supermodular BU BV W
    finish (u , v , (T , t , eT) , (T′ , t′ , eT′) , S , h) = _ , split-span
        {A = hcat (hcat W u) v} {B = hcat BU BV}
        (span-join W u v BU BV (span-product {A = hcat W u} BU T eT) (span-product {A = hcat W v} BV T′ eT′))
        (span-join⁻¹ W u v BU BV (span-basis (hcat W u) BU t eT) (span-basis (hcat W v) BV t′ eT′))
        (SaturationBasis.splitting S) , h

-- For any basis of the intersection with an integral left inverse.
supermodular-intersection : ∀ {n a b} (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) →
  PU · BU ≋ I → PV · BV ≋ I → (K : IntersectionBasis BU BV) → Supermodular BU BV (IntersectionBasis.W K)
supermodular-intersection {a = a} {b} BU BV PU PV eU eV K = with-ranks (a ∸ rank) (b ∸ rank)
  (sym (NP.m+[n∸m]≡n (rank-≤ BU CU W M retract factor-U)))
  (sym (NP.m+[n∸m]≡n (rank-≤ BV CV W M retract factor-V)))
  BU BV PU PV eU eV CU CV W M retract factor-U factor-V meets
  where open IntersectionBasis K

-- covol²(sat(L₁ + L₂)) · covol²(L₁ ∩ L₂) ≤ covol² L₁ · covol² L₂.
supermodular-saturated : ∀ {n a b} (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) →
  PU · BU ≋ I → PV · BV ≋ I →
  ∃ λ (K : IntersectionBasis BU BV) → Supermodular BU BV (IntersectionBasis.W K)
supermodular-saturated BU BV PU PV eU eV = K , supermodular-intersection BU BV PU PV eU eV K
  where K = intersection-basis BU BV PU PV eU eV
