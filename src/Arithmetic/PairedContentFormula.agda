{-# OPTIONS --safe --without-K #-}
-- The content of the minors of P(x) = A diag(w_e x_e) Bᵗ for integer matrices A, B with the same columns E.
-- A and B may have different numbers of rows.
--
--     D_j = gcd_K |∏_{e∈K} w_e| · (gcd_I |det A_{I,K}|) · (gcd_J |det B_{J,K}|),
--
-- K over increasing j-words of columns, I and J over j-words of rows.
--
--   `coeff-supp`, `coeff-off`  the squarefree coefficients of the minor of P with rows I and columns J;
--   `content-formula`          the gcd of all these coefficients is the displayed gcd;
--   `content-term`, `content-greatest`, `content-witness`  D_j as the gcd of the selected coefficients;
--   `independent-formula`      only the column sets independent in A and in B contribute.
--
-- A minor of P with rows I and columns J is a minor of the problem given by the rows I of A and the rows J of B,
-- which has j rows on both sides. So `Arithmetic.SymbolicMinorCoefficient` applies although A and B have
-- different row sets. The coefficients of monomials that are not squarefree are zero
-- (`Arithmetic.SymbolicMinorContent.symbolic-minor`) and are not listed.
--
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1 and Appendix N.1,
-- https://hexagonmath.org/pdf/2612.06018v1 .
module Arithmetic.PairedContentFormula where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; _^_) renaming (_*_ to _*ℕ_)
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; finToFun; funToFin)
open import Data.Fin.Properties using (finToFun-funToFin; any?)
open import Data.Integer.Base using (ℤ; +_; _*_) renaming (∣_∣ to abs)
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup-allFin; lookup∘tabulate; tabulate∘lookup; tabulate-cong; ≡-dec)
import Data.Bool.Properties as Bool
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (_×?_; ¬?; dec-true)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (true)
open import Finite.Enum using (enum; module Enumeration)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; ∏)
open import Matrix.Compound Z.+-*-commutativeRing using (minor; minor-det)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (Increasing; increasing?)
open import Presentation.SubsetIndex using (enc; dec; dec-enc)
open import Polynomial.Multivariate Z.+-*-commutativeRing using (Multi; embed; var)
open import Polynomial.SquarefreeCoefficient Z.+-*-commutativeRing using (sq; supp; sq-cong)
import Matrix.Compound as MC
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; family-gcd-divides; family-gcd-greatest;
  minors-gcd; minors-gcd-divides; minors-gcd-greatest; choice) renaming (minor to submatrix)
open import Arithmetic.MinorGcdLaws using (family-gcd-product; family-gcd-support; family-gcd-cong; columns-minor)
import Arithmetic.SymbolicMinorCoefficient Z.+-*-commutativeRing as SMC

private
  variable m n j : ℕ

  -- The j-words of letters, listed by Fin (n ^ j).
  word : ∀ n j → Fin (n ^ j) → Vec (Fin n) j
  word n j i = tabulate (finToFun i)

  index : Vec (Fin n) j → Fin (n ^ j)
  index v = funToFin (lookup v)

  word-index : (v : Vec (Fin n) j) → word n j (index v) ≡ v
  word-index v = trans (tabulate-cong (finToFun-funToFin (lookup v))) (tabulate∘lookup v)

-- The columns K of a matrix.
columnsOf : Matrix m n → Vec (Fin n) j → Matrix m j
columnsOf A K i b = A i (lookup K b)

module Content {dA dB k : ℕ} (A : Matrix dA k) (B : Matrix dB k) (w : Fin k → ℤ) (j : ℕ) where

  private
    module S = SMC k
    module P = CommutativeRing (Multi k)
    module M = MC (Multi k)

  -- A diag(w_e x_e) Bᵗ over ℤ[x₀,…,x_{k−1}].
  pencil : Fin dA → Fin dB → P.Carrier
  pencil i l = S.AxBt {d = 1} (λ _ → A i) (λ _ → B l) w zero zero

  -- The coefficient of the squarefree monomial x^b in the minor with rows I and columns J.
  coefficient : Vec (Fin dA) j → Vec (Fin dB) j → Vec Bool k → ℤ
  coefficient I J b = sq k (M.minor pencil I J) b

  private
    rowsA : Vec (Fin dA) j → Matrix j k
    rowsA I a = A (lookup I a)

    rowsB : Vec (Fin dB) j → Matrix j k
    rowsB J a = B (lookup J a)

    -- The minor of the pencil is the full minor of the row-selected problem.
    select : ∀ I J b → coefficient I J b ≡ sq k (M.minor (S.AxBt (rowsA I) (rowsB J) w) (allFin j) (allFin j)) b
    select I J b = sq-cong k (P.trans (M.minor-det pencil I J)
      (P.sym (P.trans (M.minor-det (S.AxBt (rowsA I) (rowsB J) w) (allFin j) (allFin j))
        (det-cong′ (λ a c → P.reflexive (cong₂ (λ x y → pencil (lookup I x) (lookup J y))
          (lookup-allFin a) (lookup-allFin c))))))) b
      where open import Matrix.Determinant (Multi k) using () renaming (det-cong to det-cong′)

  term : Vec (Fin dA) j → Vec (Fin dB) j → Vec (Fin k) j → ℤ
  term I J K = (minor A I K * ∏ (λ b → w (lookup K b))) * minor B J K

  coeff-supp : ∀ I J K → Increasing 0 K → coefficient I J (supp K) ≡ term I J K
  coeff-supp I J K inc = trans (select I J (supp K))
    (trans (S.coefficient-at-supp (rowsA I) (rowsB J) w (allFin j) (allFin j) K inc)
      (cong₂ (λ x y → (x * ∏ (λ b → w (lookup K b))) * y) (restrict A I K) (restrict B J K)))
    where
    restrict : ∀ {d} (C : Matrix d k) (I : Vec (Fin d) j) K →
      minor (λ a → C (lookup I a)) (allFin j) K ≡ minor C I K
    restrict C I K = trans (minor-det (λ a → C (lookup I a)) (allFin j) K)
      (trans (det-cong (λ a c → cong (λ x → C (lookup I x) (lookup K c)) (lookup-allFin a)))
        (sym (minor-det C I K)))

  coeff-off : ∀ I J b → (∀ K → Increasing 0 K → ¬ (b ≡ supp K)) → coefficient I J b ≡ + 0
  coeff-off I J b h = trans (select I J b) (S.coefficient-off-supp (rowsA I) (rowsB J) w (allFin j) (allFin j) b h)

  ----------------------------------------------------------------------
  -- The two sides

  -- D_j.
  content : ℕ
  content = family-gcd {dA ^ j} λ i → family-gcd {dB ^ j} λ l → family-gcd {2 ^ k} λ s →
    abs (coefficient (word dA j i) (word dB j l) (dec s))

  weight : Vec (Fin k) j → ℕ
  weight K = abs (∏ (λ b → w (lookup K b)))

  mA mB : Vec (Fin k) j → ℕ
  mA K = minors-gcd (columnsOf A K) j
  mB K = minors-gcd (columnsOf B K) j

  private
    guard : ∀ {K : Vec (Fin k) j} → Dec (Increasing 0 K) → ℕ → ℕ
    guard (yes _) x = x
    guard (no _) _ = 0

  product : ℕ
  product = family-gcd {k ^ j} λ n → guard (increasing? 0 (word k j n)) (weight (word k j n) *ℕ (mA (word k j n) *ℕ mB (word k j n)))

  private
    abs-term : ∀ I J K → abs (term I J K) ≡ weight K *ℕ (abs (minor A I K) *ℕ abs (minor B J K))
    abs-term I J K = trans (Z.abs-* (minor A I K * ∏ (λ b → w (lookup K b))) (minor B J K))
      (trans (cong (_*ℕ abs (minor B J K)) (trans (Z.abs-* (minor A I K) _) (NP.*-comm (abs (minor A I K)) (weight K))))
        (NP.*-assoc (weight K) (abs (minor A I K)) _))

    -- The gcd over row words is the gcd of the maximal minors of the columns K.
    rows-gcd : ∀ {d} (C : Matrix d k) (K : Vec (Fin k) j) →
      family-gcd (λ i → abs (minor C (word d j i) K)) ND.∣ minors-gcd (columnsOf C K) j
    rows-gcd {d} C K = minors-gcd-greatest (columnsOf C K) j λ i l →
      ND.∣-trans (ND.∣-trans (family-gcd-divides _ (index (tabulate i)))
          (ND.∣-reflexive (cong abs (trans (cong (λ v → minor C v K) (word-index (tabulate i)))
            (trans (minor-det C (tabulate i) K)
              (det-cong (λ a c → cong (λ x → C x (lookup K c)) (lookup∘tabulate i a))))))))
        (columns-minor (λ a c → C (i a) (lookup K c)) l)

    minor-gcd : ∀ {d} (C : Matrix d k) (I : Vec (Fin d) j) (K : Vec (Fin k) j) →
      minors-gcd (columnsOf C K) j ND.∣ abs (minor C I K)
    minor-gcd C I K = ND.∣-trans (minors-gcd-divides (columnsOf C K) j (lookup I) (λ c → c))
      (ND.∣-reflexive (cong abs (sym (minor-det C I K))))

    divides-product : content ND.∣ product
    divides-product = family-gcd-greatest _ λ n → each (word k j n) (increasing? 0 (word k j n))
      where
      at : ∀ K → Increasing 0 K → ∀ r s →
        content ND.∣ weight K *ℕ (abs (minor A (word dA j r) K) *ℕ abs (minor B (word dB j s) K))
      at K inc r s = ND.∣-trans (ND.∣-trans (family-gcd-divides _ r) (ND.∣-trans (family-gcd-divides _ s)
          (family-gcd-divides _ (enc (supp K)))))
        (ND.∣-reflexive (trans (cong (λ b → abs (coefficient (word dA j r) (word dB j s) b)) (dec-enc (supp K)))
          (trans (cong abs (coeff-supp (word dA j r) (word dB j s) K inc)) (abs-term (word dA j r) (word dB j s) K))))
      each : ∀ K (d : Dec (Increasing 0 K)) → content ND.∣ guard d (weight K *ℕ (mA K *ℕ mB K))
      each K (no _) = content ND.∣0
      each K (yes inc) = ND.∣-trans (family-gcd-product {g = content} {c = weight K} (λ r → abs (minor A (word dA j r) K)) (λ s → abs (minor B (word dB j s) K)) (at K inc))
        (ND.*-monoʳ-∣ (weight K) (ND.*-pres-∣ (rows-gcd A K) (rows-gcd B K)))

    product-divides : product ND.∣ content
    product-divides = family-gcd-greatest _ λ i → family-gcd-greatest _ λ l → family-gcd-greatest _ λ s →
      each (word dA j i) (word dB j l) (dec s)
      where
      each : ∀ I J b → product ND.∣ abs (coefficient I J b)
      each I J b with any? {n = k ^ j} (λ n → increasing? 0 (word k j n) ×? ≡-dec Bool._≟_ b (supp (word k j n)))
      ... | no none = subst (product ND.∣_) (sym (cong abs (coeff-off I J b λ K inc e → none
              (index K , subst (Increasing 0) (sym (word-index K)) inc , trans e (cong supp (sym (word-index K)))))))
            (product ND.∣0)
      ... | yes (n , inc , e) = ND.∣-trans (ND.∣-trans (family-gcd-divides _ n) (bound (increasing? 0 K)))
          (ND.∣-reflexive (sym (trans (cong (λ b → abs (coefficient I J b)) e)
            (trans (cong abs (coeff-supp I J K inc)) (abs-term I J K)))))
        where
        K = word k j n
        bound : (d : Dec (Increasing 0 K)) →
          guard d (weight K *ℕ (mA K *ℕ mB K)) ND.∣ weight K *ℕ (abs (minor A I K) *ℕ abs (minor B J K))
        bound (no ¬inc) = ⊥-elim (¬inc inc)
        bound (yes _) = ND.*-monoʳ-∣ (weight K) (ND.*-pres-∣ (minor-gcd A I K) (minor-gcd B J K))

  content-formula : content ≡ product
  content-formula = ND.∣-antisym divides-product product-divides

  -- D_j divides every selected coefficient, and is the greatest such number.
  content-term : ∀ I J K → Increasing 0 K → content ND.∣ abs (term I J K)
  content-term I J K inc = ND.∣-trans (family-gcd-divides _ (index I)) (ND.∣-trans (family-gcd-divides _ (index J))
    (ND.∣-trans (family-gcd-divides _ (enc (supp K))) (ND.∣-reflexive
      (cong abs (trans (cong (λ b → coefficient (word dA j (index I)) (word dB j (index J)) b) (dec-enc (supp K)))
        (trans (cong₂ (λ x y → coefficient x y (supp K)) (word-index I) (word-index J)) (coeff-supp I J K inc)))))))

  content-greatest : ∀ {d} → (∀ I J K → Increasing 0 K → d ND.∣ abs (term I J K)) → d ND.∣ content
  content-greatest {d} h = family-gcd-greatest _ λ i → family-gcd-greatest _ λ l → family-gcd-greatest _ λ s →
    each (word dA j i) (word dB j l) (dec s)
    where
    each : ∀ I J b → d ND.∣ abs (coefficient I J b)
    each I J b with any? {n = k ^ j} (λ n → increasing? 0 (word k j n) ×? ≡-dec Bool._≟_ b (supp (word k j n)))
    ... | yes (n , inc , e) = subst (d ND.∣_) (cong abs (sym (trans (cong (coefficient I J) e)
            (coeff-supp I J (word k j n) inc)))) (h I J (word k j n) inc)
    ... | no none = subst (d ND.∣_) (sym (cong abs (coeff-off I J b λ K inc e → none
            (index K , subst (Increasing 0) (sym (word-index K)) inc , trans e (cong supp (sym (word-index K)))))))
          (d ND.∣0)

  -- If d does not divide D_j, some selected coefficient is not divisible by d.
  content-witness : ∀ d → ¬ (d ND.∣ content) →
    ∃ λ I → ∃ λ J → ∃ λ K → Increasing 0 K × ¬ (d ND.∣ abs (term I J K))
  content-witness d nd with any? {n = dA ^ j} (λ i → any? {n = dB ^ j} (λ l → any? {n = k ^ j} (λ n →
      increasing? 0 (word k j n) ×? ¬? (d ND.∣? abs (term (word dA j i) (word dB j l) (word k j n))))))
  ... | yes (i , l , n , inc , h) = word dA j i , word dB j l , word k j n , inc , h
  ... | no none = ⊥-elim (nd (content-greatest λ I J K inc → all I J K inc))
    where
    all : ∀ I J K → Increasing 0 K → d ND.∣ abs (term I J K)
    all I J K inc with d ND.∣? abs (term I J K)
    ... | yes h = h
    ... | no h = ⊥-elim (none (index I , index J , index K , subst (Increasing 0) (sym (word-index K)) inc ,
      λ q → h (subst (d ND.∣_) (cong abs (trans (cong₂ (λ x y → term x y (word k j (index K))) (word-index I) (word-index J))
        (cong (term I J) (word-index K)))) q)))

  ----------------------------------------------------------------------
  -- Restriction to independent column sets

  Independent : Vec (Fin k) j → Set
  Independent K = Increasing 0 K × (mA K ≢ 0) × (mB K ≢ 0)

  private
    independent? : ∀ K → Dec (Independent K)
    independent? K = increasing? 0 K ×? (¬? (mA K NP.≟ 0) ×? ¬? (mB K NP.≟ 0))

    module E = Enumeration (enum (λ n → does (independent? (word k j n))))

    truth : ∀ {X : Set} (d : Dec X) → does d ≡ true → X
    truth (yes x) _ = x
    truth (no _) ()

  -- The independent column sets, listed without repetition of positions.
  count : ℕ
  count = E.n

  columns : Fin count → Vec (Fin k) j
  columns a = word k j (E.elt a)

  independent : ∀ a → Independent (columns a)
  independent a = truth (independent? (columns a)) (E.in-S a)

  independent-formula : content ≡ family-gcd (λ a → weight (columns a) *ℕ (mA (columns a) *ℕ mB (columns a)))
  independent-formula = trans content-formula (trans
    (family-gcd-support each E.elt (λ n nz → E.index n (dec-true (independent? (word k j n)) (support n nz))))
    (family-gcd-cong λ a → value (E.elt a) (increasing? 0 (columns a)) (proj₁ (independent a))))
    where
    each : Fin (k ^ j) → ℕ
    each n = guard (increasing? 0 (word k j n)) (weight (word k j n) *ℕ (mA (word k j n) *ℕ mB (word k j n)))
    value : ∀ n (d : Dec (Increasing 0 (word k j n))) → Increasing 0 (word k j n) →
      guard d (weight (word k j n) *ℕ (mA (word k j n) *ℕ mB (word k j n)))
        ≡ weight (word k j n) *ℕ (mA (word k j n) *ℕ mB (word k j n))
    value n (yes _) _ = refl
    value n (no ¬inc) inc = ⊥-elim (¬inc inc)
    support : ∀ n → each n ≢ 0 → Independent (word k j n)
    support n nz = go (increasing? 0 (word k j n)) nz
      where
      K : Vec (Fin k) j
      K = word k j n
      go : (d : Dec (Increasing 0 K)) → guard d (weight K *ℕ (mA K *ℕ mB K)) ≢ 0 → Independent K
      go (no _) nz = ⊥-elim (nz refl)
      go (yes inc) nz = inc ,
        (λ z → nz (trans (cong (λ x → weight K *ℕ (x *ℕ mB K)) z) (NP.*-zeroʳ (weight K)))) ,
        (λ z → nz (trans (cong (λ x → weight K *ℕ (mA K *ℕ x)) z)
          (trans (cong (weight K *ℕ_) (NP.*-zeroʳ (mA K))) (NP.*-zeroʳ (weight K)))))
