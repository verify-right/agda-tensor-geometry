{-# OPTIONS --safe --without-K #-}
-- Covolumes² of integer lattices, and supermodularity for saturated sums.
--
-- For an integer matrix A with columns a₁,…,a_k put covol² A = |det(AᵀA)| ∈ ℕ. The Gram determinant is
-- nonnegative, so covol² A is the Gram determinant itself; for independent columns it is the squared
-- covolume of the lattice they generate.
--
-- Results.
--   * `G-columns`: the rational Gram determinant of `Stuhler.Inequality` equals covol² A when the family
--     consists of the columns of A.
--   * `supermodular-split`: if [W | U | V] = J·F with F square and |det F| ≥ 1, then
--         covol² J · covol² W ≤ covol² [W | U] · covol² [W | V].
--     All hypotheses of `Stuhler.CovolumeTransfer.supermodular-ℕ` are derived: the change of basis is Fᵀ,
--     and (det Fᵀ)² = |det F|².
--   * `supermodular`: the same inequality when [W | U] and [W | V] have independent columns and
--     span [W | U] ∩ span [W | V] ⊆ span W; J is then a basis of the saturation of the sum.
--   * `covol²-basis`: covol² does not change under a unimodular change of basis.
--   * `supermodular-bases`: the inequality for arbitrary bases BU, BV of two lattices whose intersection
--     has a basis W with an integral left inverse.
-- Function extensionality is not used.
-- Source: U. Stuhler, Arch. Math. 27 (1976), 604–610; lattice form as used by Chen–Yuan, arXiv:2611.28474v2.
-- Not proved here: existence of the basis W of the intersection.
module Stuhler.IntegerCovolume where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; cast; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong; det-mul)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Matrix.DeterminantReindex ZP.+-*-commutativeRing using (det-cast)
open import Matrix.GramProjector ZP.+-*-commutativeRing using (gram)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse; right)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (Independent; MeetsIn; InSpan)
import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) as Q
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo; reflect-≤; isRingHomomorphism)
open import Matrix.Determinant.Hom ZP.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism
  using (det-hom; sum-hom)
open import Arithmetic.SmithDeterminant using (det-unit)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.SumIndependence using (SaturationBasis; sum-saturation)
open import Arithmetic.IntersectionBasisExtension using (extend-both)
open import Arithmetic.UnimodularCompletion using (cancel-left)
open import Stuhler.Rational using (division; dot)
open import Lattice.GramSchmidt QP.+-*-commutativeRing using (module Form)
open import Lattice.GramTransform QP.+-*-commutativeRing division using (comb)
open import Stuhler.Shrink using (V)
open import Stuhler.Inequality using (G; G-nonneg; ext)
open import Stuhler.CovolumeTransfer using (supermodular-ℕ) renaming (ι to ιℕ)
open import Stuhler.ExtIndex using (L; R; toℕ-L; toℕ-R; ext-elim)

covol² : ∀ {n k} → Matrix n k → ℕ
covol² A = ∣ det (gram A) ∣

------------------------------------------------------------------------
-- The two embeddings ℕ → ℚ and ℤ → ℚ agree.

ιℕ≡ι : ∀ {n} k → ιℕ {n} k ≡ ι (+ k)
ιℕ≡ι zero = refl
ιℕ≡ι {n} (suc k) = trans (cong (ℚ.1ℚ ℚ.+_) (ιℕ≡ι {n} k)) (sym (+-homo (+ 1) (+ k)))

square-abs : ∀ i → i ℤ.* i ≡ + (∣ i ∣ ℕ.* ∣ i ∣)
square-abs (+ k) = sym (ZP.pos-* k k)
square-abs -[1+ k ] = refl

------------------------------------------------------------------------
-- Rational Gram determinants of integer columns

-- f lists the columns of A, in the order given by a size equality.
Columns : ∀ {n k k′} → k′ ≡ k → Matrix n k → (Fin k′ → V {n}) → Set
Columns eq A f = ∀ i l → f i l ≡ ι (A l (cast eq i))

G-columns : ∀ {n k k′} (eq : k′ ≡ k) (A : Matrix n k) (f : Fin k′ → V {n}) → Columns eq A f →
  G f ≡ ιℕ {n} (covol² A)
G-columns {n} {k} {k′} eq A f col = trans value (trans (cong ι nonneg) (sym (ιℕ≡ι {n} (covol² A))))
  where
  entry : ∀ i j → Q.sum (λ l → f i l ℚ.* f j l) ≡ ι (gram A (cast eq i) (cast eq j))
  entry i j = trans (Q.sum-cong-≋ {n} (λ l → trans (cong₂ ℚ._*_ (col i l) (col j l)) (sym (*-homo (A l (cast eq i)) (A l (cast eq j))))))
    (sym (sum-hom {n} (λ l → A l (cast eq i) ℤ.* A l (cast eq j))))
  value : G f ≡ ι (det (gram A))
  value = trans (DQ.det-cong {n = k′} entry)
    (trans (sym (det-hom (λ i j → gram A (cast eq i) (cast eq j)))) (cong ι (det-cast eq (gram A))))
  nonneg : det (gram A) ≡ + covol² A
  nonneg = sym (ZP.0≤i⇒+∣i∣≡i (reflect-≤ (subst (0ℚ ℚ.≤_) value (G-nonneg f))))

-- Columns of [A | C] are the columns of A followed by those of C.
ext-columns : ∀ {n p m} (A : Matrix n p) (C : Matrix n m) (a : Fin p → V {n}) (c : Fin m → V {n}) →
  (∀ i l → a i l ≡ ι (A l i)) → (∀ j l → c j l ≡ ι (C l j)) →
  Columns (NP.+-comm m p) (hcat A C) (ext a c)
ext-columns {n} {p} {m} A C a c ea ec = ext-elim m (λ i x → ∀ l → x l ≡ ι (hcat A C l (cast (NP.+-comm m p) i)))
  (λ i l → trans (ea i l) (cong ι (sym (trans (cong (hcat A C l) (back-L i)) (hcat-↑ˡ A C l i)))))
  (λ j l → trans (ec j l) (cong ι (sym (trans (cong (hcat A C l) (back-R j)) (hcat-↑ʳ A C l j)))))
  where
  back-L : ∀ i → cast (NP.+-comm m p) (L {n} m i) ≡ i ↑ˡ m
  back-L i = FP.toℕ-injective (trans (FP.toℕ-cast _ (L {n} m i)) (trans (toℕ-L {n} m i) (sym (FP.toℕ-↑ˡ i m))))
  back-R : ∀ j → cast (NP.+-comm m p) (R {n} {p} m j) ≡ p ↑ʳ j
  back-R j = FP.toℕ-injective (trans (FP.toℕ-cast _ (R {n} {p} m j)) (trans (toℕ-R {n} {p} m j) (sym (FP.toℕ-↑ʳ p j))))

------------------------------------------------------------------------
-- A factorization over ℤ as a linear combination over ℚ

private
  vsum-entry : ∀ {n k} (f : Fin k → V {n}) l → Form.vsum (dot n) f l ≡ Q.sum (λ i → f i l)
  vsum-entry {k = zero} f l = refl
  vsum-entry {k = suc k} f l = cong (f zero l ℚ.+_) (vsum-entry (λ i → f (suc i)) l)

  sum-cast : ∀ {k k′} (eq : k′ ≡ k) (f : Fin k → ℤ) → sum (λ i → f (cast eq i)) ≡ sum f
  sum-cast {k} refl f = sum-cong-≋ {k} (λ i → cong f (FP.cast-is-id refl i))

module Transfer {n k k′} (eq : k′ ≡ k) (J : Matrix n k) (F : Matrix k k) where

  basis : Fin k′ → V {n}
  basis j l = ι (J l (cast eq j))

  change : Q.Matrix k′ k′
  change i j = ι (F (cast eq j) (cast eq i))

  -- The rows of Fᵀ combine the columns of J to the columns of J·F.
  combined : ∀ {A : Matrix n k} → J · F ≋ A → Columns eq A (comb (dot n) change basis)
  combined {A} factor i l = trans (vsum-entry (λ j r → change i j ℚ.* basis j r) l)
    (trans (Q.sum-cong-≋ {k′} (λ j → trans (sym (*-homo (F (cast eq j) (cast eq i)) (J l (cast eq j))))
      (cong ι (ZP.*-comm (F (cast eq j) (cast eq i)) (J l (cast eq j))))))
      (trans (sym (sum-hom {k′} (λ j → J l (cast eq j) ℤ.* F (cast eq j) (cast eq i))))
        (cong ι (trans (sum-cast eq (λ t → J l t ℤ.* F t (cast eq i))) (factor l (cast eq i))))))

  det-change : DQ.det change ≡ ι (det F)
  det-change = trans (sym (det-hom (λ i j → F (cast eq j) (cast eq i))))
    (cong ι (trans (det-cast eq (F ᵀ)) (det-transpose F)))

  det-change² : ∀ {idx} → ∣ det F ∣ ≡ suc idx → DQ.det change ℚ.* DQ.det change ≡ ιℕ {n} (suc (idx ℕ.+ idx ℕ.* suc idx))
  det-change² {idx} e = trans (cong₂ ℚ._*_ det-change det-change)
    (trans (sym (*-homo (det F) (det F)))
      (trans (cong ι (trans (square-abs (det F)) (cong (λ t → + (t ℕ.* t)) e)))
        (sym (ιℕ≡ι {n} (suc idx ℕ.* suc idx)))))

------------------------------------------------------------------------
-- Supermodularity

supermodular-split : ∀ {n p q m} (W : Matrix n p) (U : Matrix n q) (V′ : Matrix n m)
  (J : Matrix n ((p ℕ.+ q) ℕ.+ m)) (F : Matrix ((p ℕ.+ q) ℕ.+ m) ((p ℕ.+ q) ℕ.+ m)) {idx : ℕ} →
  J · F ≋ hcat (hcat W U) V′ → ∣ det F ∣ ≡ suc idx →
  covol² J ℕ.* covol² W ℕ.≤ covol² (hcat W U) ℕ.* covol² (hcat W V′)
supermodular-split {n} {p} {q} {m} W U V′ J F {idx} factor detF =
  supermodular-ℕ w u v basis change (idx ℕ.+ idx ℕ.* suc idx) family (det-change² detF)
    (covol² W) (covol² (hcat W U)) (covol² (hcat W V′)) (covol² J)
    (G-columns refl W w (λ i l → trans (w-col i l) (cong (λ t → ι (W l t)) (sym (FP.cast-is-id refl i)))))
    (G-columns (NP.+-comm q p) (hcat W U) (ext w u) (ext-columns W U w u w-col u-col))
    (G-columns (NP.+-comm m p) (hcat W V′) (ext w v) (ext-columns W V′ w v w-col v-col))
    (G-columns eq J basis (λ i l → refl))
  where
  eq : m ℕ.+ (q ℕ.+ p) ≡ (p ℕ.+ q) ℕ.+ m
  eq = trans (NP.+-comm m (q ℕ.+ p)) (cong (ℕ._+ m) (NP.+-comm q p))
  open Transfer eq J F
  A : Matrix n ((p ℕ.+ q) ℕ.+ m)
  A = hcat (hcat W U) V′
  all : Fin (m ℕ.+ (q ℕ.+ p)) → V {n}
  all = comb (dot n) change basis
  -- The three parts of the combined family.
  w : Fin p → V {n}
  w i = all (L {n} m (L {n} q i))
  u : Fin q → V {n}
  u j = all (L {n} m (R {n} {p} q j))
  v : Fin m → V {n}
  v j = all (R {n} {q ℕ.+ p} m j)

  family : ∀ i → ext (ext w u) v i ≡ all i
  family = ext-elim m (λ i x → x ≡ all i)
    (ext-elim q (λ i x → x ≡ all (L {n} m i)) (λ i → refl) (λ j → refl)) (λ j → refl)

  at : ∀ {i t} → toℕ i ≡ toℕ t → ∀ l → all i l ≡ ι (A l t)
  at {i} {t} e l = trans (combined factor i l)
    (cong (λ s → ι (A l s)) (FP.toℕ-injective (trans (FP.toℕ-cast eq i) e)))

  w-col : ∀ i l → w i l ≡ ι (W l i)
  w-col i l = trans (at {t = (i ↑ˡ q) ↑ˡ m} index l)
    (cong ι (trans (hcat-↑ˡ (hcat W U) V′ l (i ↑ˡ q)) (hcat-↑ˡ W U l i)))
    where
    index : toℕ (L {n} m (L {n} q i)) ≡ toℕ ((i ↑ˡ q) ↑ˡ m)
    index = trans (toℕ-L {n} m (L {n} q i)) (trans (toℕ-L {n} q i)
      (sym (trans (FP.toℕ-↑ˡ (i ↑ˡ q) m) (FP.toℕ-↑ˡ i q))))
  u-col : ∀ j l → u j l ≡ ι (U l j)
  u-col j l = trans (at {t = (p ↑ʳ j) ↑ˡ m} index l)
    (cong ι (trans (hcat-↑ˡ (hcat W U) V′ l (p ↑ʳ j)) (hcat-↑ʳ W U l j)))
    where
    index : toℕ (L {n} m (R {n} {p} q j)) ≡ toℕ ((p ↑ʳ j) ↑ˡ m)
    index = trans (toℕ-L {n} m (R {n} {p} q j)) (trans (toℕ-R {n} {p} q j)
      (sym (trans (FP.toℕ-↑ˡ (p ↑ʳ j) m) (FP.toℕ-↑ʳ p j))))
  v-col : ∀ j l → v j l ≡ ι (V′ l j)
  v-col j l = trans (at {t = (p ℕ.+ q) ↑ʳ j} index l) (cong ι (hcat-↑ʳ (hcat W U) V′ l j))
    where
    index : toℕ (R {n} {q ℕ.+ p} m j) ≡ toℕ ((p ℕ.+ q) ↑ʳ j)
    index = trans (toℕ-R {n} {q ℕ.+ p} m j)
      (trans (cong (ℕ._+ toℕ j) (NP.+-comm q p)) (sym (FP.toℕ-↑ʳ (p ℕ.+ q) j)))

-- For any saturation basis of the lattice generated by [W | U | V].
supermodular-basis : ∀ {n p q m} (W : Matrix n p) (U : Matrix n q) (V′ : Matrix n m)
  (S : SaturationBasis (hcat (hcat W U) V′)) →
  covol² (SaturationBasis.J S) ℕ.* covol² W ℕ.≤ covol² (hcat W U) ℕ.* covol² (hcat W V′)
supermodular-basis W U V′ S = supermodular-split W U V′ J F factor det-F
  where open SaturationBasis S

-- The saturation basis exists when W spans the intersection.
supermodular : ∀ {n p q m} (W : Matrix n p) (U : Matrix n q) (V′ : Matrix n m) →
  Independent (hcat W U) → Independent (hcat W V′) → MeetsIn (hcat W U) (hcat W V′) W →
  ∃ λ (S : SaturationBasis (hcat (hcat W U) V′)) →
    covol² (SaturationBasis.J S) ℕ.* covol² W ℕ.≤ covol² (hcat W U) ℕ.* covol² (hcat W V′)
supermodular W U V′ indU indV meet = S , supermodular-basis W U V′ S
  where S = sum-saturation W U V′ indU indV meet

------------------------------------------------------------------------
-- Independence of the basis

covol²-basis : ∀ {n k} {A B : Matrix n k} {T : Matrix k k} → Invertible T → A ≋ B · T → covol² A ≡ covol² B
covol²-basis {n} {k} {A} {B} {T} inv e = trans (cong ∣_∣ product)
  (trans (ZP.abs-* (det T) (det (gram B) ℤ.* det T))
    (trans (cong (ℕ._* ∣ det (gram B) ℤ.* det T ∣) unit)
      (trans (NP.*-identityˡ _) (trans (ZP.abs-* (det (gram B)) (det T))
        (trans (cong (covol² B ℕ.*_) unit) (NP.*-identityʳ _))))))
  where
  abs-one : det T ≡ + 1 ⊎ det T ≡ ℤ.- (+ 1) → ∣ det T ∣ ≡ 1
  abs-one (inj₁ h) = cong ∣_∣ h
  abs-one (inj₂ h) = cong ∣_∣ h
  unit : ∣ det T ∣ ≡ 1
  unit = abs-one (det-unit inv)
  transpose-product : A ᵀ ≋ T ᵀ · B ᵀ
  transpose-product i j = trans (e j i) (sum-cong-≋ {k} (λ l → ZP.*-comm (B j l) (T l i)))
  gram-product : gram A ≋ T ᵀ · (gram B · T)
  gram-product = ≋-trans (·-cong transpose-product e)
    (≋-trans (·-assoc (T ᵀ) (B ᵀ) (B · T)) (·-cong {A = T ᵀ} ≋-refl (≋-sym (·-assoc (B ᵀ) B T))))
  product : det (gram A) ≡ det T ℤ.* (det (gram B) ℤ.* det T)
  product = trans (det-cong {n = k} gram-product) (trans (det-mul (T ᵀ) (gram B · T))
    (cong₂ ℤ._*_ (det-transpose T) (det-mul (gram B) T)))

private
  -- A change of basis keeps independence and does not enlarge the span.
  independent-basis : ∀ {n k} {A B : Matrix n k} {T : Matrix k k} → Invertible T → A ≋ B · T →
    Independent B → Independent A
  independent-basis {A = A} {B} {T} inv e ind X z = ≋-trans (≋-sym (cancel-left inv X))
    (≋-trans (·-cong {A = inverse inv} ≋-refl
      (ind (T · X) (≋-trans (≋-sym (·-assoc B T X)) (≋-trans (·-cong {B = X} (≋-sym e) ≋-refl) z))))
      (·-zeroʳ (inverse inv)))

  span-basis : ∀ {n k} {A B : Matrix n k} {T : Matrix k k} → A ≋ B · T → ∀ y → InSpan A y → InSpan B y
  span-basis {B = B} {T} e y (X , h) = T · X ,
    ≋-trans (≋-sym (·-assoc B T X)) (≋-trans (·-cong {B = X} (≋-sym e) ≋-refl) h)

-- BU and BV are bases of two lattices in ℤⁿ, and W is a basis of their intersection with M·W = I.
-- (W, u) and (W, v) are bases of the same lattices, and S is a basis of the saturation of the sum.
supermodular-bases : ∀ {n p q m} (BU : Matrix n (p ℕ.+ q)) (BV : Matrix n (p ℕ.+ m))
  (CU : Matrix (p ℕ.+ q) p) (CV : Matrix (p ℕ.+ m) p) (W : Matrix n p) (M : Matrix p n) →
  M · W ≋ I → BU · CU ≋ W → BV · CV ≋ W →
  Independent BU → Independent BV → MeetsIn BU BV W →
  ∃ λ (u : Matrix n q) → ∃ λ (v : Matrix n m) →
    (∃ λ T → Invertible T × hcat W u ≋ BU · T) × (∃ λ T → Invertible T × hcat W v ≋ BV · T) ×
    ∃ λ (S : SaturationBasis (hcat (hcat W u) v)) →
      covol² (SaturationBasis.J S) ℕ.* covol² W ℕ.≤ covol² BU ℕ.* covol² BV
supermodular-bases {n} {p} {q} {m} BU BV CU CV W M MW bu bv indU indV meet =
  build (extend-both BU BV CU CV W M MW bu bv)
  where
  Saturated-sum : Matrix n q → Matrix n m → ℕ → Set
  Saturated-sum u v bound = ∃ λ (S : SaturationBasis (hcat (hcat W u) v)) →
    covol² (SaturationBasis.J S) ℕ.* covol² W ℕ.≤ bound

  finish : ∀ u v {T T′} → Invertible T → hcat W u ≋ BU · T → Invertible T′ → hcat W v ≋ BV · T′ →
    Saturated-sum u v (covol² BU ℕ.* covol² BV)
  finish u v {T} {T′} invT eT invT′ eT′ = subst (Saturated-sum u v)
    (cong₂ ℕ._*_ (covol²-basis {A = hcat W u} {BU} invT eT) (covol²-basis {A = hcat W v} {BV} invT′ eT′))
    (supermodular W u v
      (independent-basis {A = hcat W u} {BU} invT eT indU)
      (independent-basis {A = hcat W v} {BV} invT′ eT′ indV)
      (λ y a b → meet y (span-basis {A = hcat W u} {BU} {T} eT y a) (span-basis {A = hcat W v} {BV} {T′} eT′ y b)))

  build : (∃ λ (u : Matrix n q) → ∃ λ T → Invertible T × (hcat W u ≋ BU · T)) ×
    (∃ λ (v : Matrix n m) → ∃ λ T → Invertible T × (hcat W v ≋ BV · T)) →
    ∃ λ (u : Matrix n q) → ∃ λ (v : Matrix n m) →
      (∃ λ T → Invertible T × hcat W u ≋ BU · T) × (∃ λ T → Invertible T × hcat W v ≋ BV · T) ×
      Saturated-sum u v (covol² BU ℕ.* covol² BV)
  build ((u , T , invT , eT) , (v , T′ , invT′ , eT′)) =
    u , v , (T , invT , eT) , (T′ , invT′ , eT′) , finish u v invT eT invT′ eT′
