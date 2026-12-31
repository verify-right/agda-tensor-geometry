{-# OPTIONS --safe --without-K #-}
-- Square minors of a line matrix with unit columns (Lemma 2 of the general-line allocation bound).
--
-- Let Λ be an integer d × p matrix (rows indexed by Fin d, columns by Fin p) whose columns include
-- the standard basis: column β a is the basis vector e_a. Assume every d × d minor with injective
-- column selection is in {−1,0,1}. Then every square minor of Λ with injective row selection is in
-- {−1,0,1}, for arbitrary column selections. Repeated columns or rows give determinant 0.
--
-- Proof, by descending induction on the number k of rows. If the row set e has k < d elements,
-- some row a is missing from e. Put a in front of e and β a in front of the column list. The new
-- first column is e_a restricted to the rows, so `Matrix.Determinant.Block.det-block` gives
-- det(new minor) = 1 · det(old minor): no sign and no complementary minor appear. The base case
-- k = d reduces to a d × d minor by a row permutation, whose determinant is a unit (`rowsAt`).
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII (Laplace expansion and
-- determinants of block matrices). The argument is the usual Laplace expansion along a unit column.
module Arithmetic.LineMinorUnit where

open import Data.Nat.Base as N using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Properties using (any?; all?; _≟_; _<?_; <-cmp; <⇒notInjective; injective⇒≤)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; +_; -[1+_]; 0ℤ; 1ℤ; -_)
import Data.Integer.Properties as IP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.IncidenceMinors using (Small; neg; nil; pos; δ; hit; miss; Injection)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; D; det-cong; det-mul; det-identity)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Matrix.Adjugate IP.+-*-commutativeRing using (repeated-rows)
open import Data.Vec.Base using (tabulate; map; lookup)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Matrix.Determinant.Block IP.+-*-commutativeRing using (det-block)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (I)
open import Matrix.Selection (CommutativeRing.semiring IP.+-*-commutativeRing) using (rowsAt; colsAt; select-rows; rowsAt-colsAt)

-- Insert a value at the front of a finite family (Data.Fin.Base does not export cons here).
cons : ∀ {n} {A : Set} → A → (Fin n → A) → Fin (suc n) → A
cons x f F.zero = x
cons _ f (F.suc i) = f i

------------------------------------------------------------------------
-- Small integers, as absolute values.

abs-small : ∀ {x} → Small x → ∣ x ∣ ≤ 1
abs-small neg = NP.≤-refl
abs-small nil = z≤n
abs-small pos = NP.≤-refl

small-of-abs : ∀ x → ∣ x ∣ ≤ 1 → Small x
small-of-abs (+ zero) _ = nil
small-of-abs (+ suc zero) _ = pos
small-of-abs (+ suc (suc n)) (s≤s ())
small-of-abs (-[1+ zero ]) _ = neg
small-of-abs (-[1+ suc n ]) (s≤s ())

-- If u · v = 1 in ℤ then |u| ≤ 1.
unit-abs : ∀ u v → u Z.* v ≡ 1ℤ → ∣ u ∣ ≤ 1
unit-abs u v uv = go ∣ v ∣ (trans (sym (IP.abs-* u v)) (cong ∣_∣ uv))
  where
  zero-not-one : 0 ≡ 1 → ⊥
  zero-not-one ()
  go : ∀ n → ∣ u ∣ N.* n ≡ 1 → ∣ u ∣ ≤ 1
  go zero eq = ⊥-elim (zero-not-one (trans (sym (NP.*-zeroʳ ∣ u ∣)) eq))
  go (suc m) eq = NP.≤-trans (NP.≤-reflexive (sym (NP.*-identityʳ ∣ u ∣)))
    (NP.≤-trans (NP.*-monoʳ-≤ ∣ u ∣ (s≤s z≤n)) (NP.≤-reflexive eq))

------------------------------------------------------------------------
-- Missing rows. A map Fin k → Fin d with k < d misses some element of Fin d.

pick : ∀ {k d} (e : Fin k → Fin d) → ¬ (∃ λ a → ∀ i → e i ≢ a) → (a : Fin d) → ∃ λ i → e i ≡ a
pick e ¬m a with any? (λ i → e i ≟ a)
... | yes p = p
... | no ¬p = ⊥-elim (¬m (a , λ i eq → ¬p (i , eq)))

missing-absurd : ∀ {k d} (e : Fin k → Fin d) → suc k ≤ d → ¬ (∃ λ a → ∀ i → e i ≢ a) → ⊥
missing-absurd {k} {d} e kd ¬m = <⇒notInjective {f = h} kd hinj
  where
  h : Fin d → Fin k
  h a = proj₁ (pick e ¬m a)
  hinj : ∀ {x y} → h x ≡ h y → x ≡ y
  hinj {x} {y} eq = trans (sym (proj₂ (pick e ¬m x))) (trans (cong e eq) (proj₂ (pick e ¬m y)))

missing : ∀ {k d} (e : Fin k → Fin d) → suc k ≤ d → ∃ λ a → ∀ i → e i ≢ a
missing {k} {d} e kd with any? (λ a → all? (λ i → ¬? (e i ≟ a)))
... | yes (a , q) = a , q
... | no ¬m = ⊥-elim (missing-absurd e kd ¬m)

------------------------------------------------------------------------
-- Repeated columns and the split into a repeated pair or an injective column list.

-- A repeated column gives determinant 0 (transpose, then `repeated-rows`).
repeated-col : ∀ {d p} (Λ : Fin d → Fin p → ℤ) (c : Fin d → Fin p) {i j : Fin d} → i F.< j → c i ≡ c j →
  det (λ r s → Λ r (c s)) ≡ 0ℤ
repeated-col {d} {p} Λ c {i} {j} i<j e = trans (sym (det-transpose (λ r s → Λ r (c s))))
  (trans (cong D (tabulate-∘ A′ c)) (repeated-rows A′ (tabulate c) i<j rep))
  where
  A′ : Fin p → Fin d → ℤ
  A′ l r = Λ r l
  rep : lookup (tabulate c) i ≡ lookup (tabulate c) j
  rep = trans (lookup∘tabulate c i) (trans e (sym (lookup∘tabulate c j)))

-- A repeated row gives determinant 0 (`repeated-rows` on the row vectors of the minor).
repeated-row : ∀ {d p k} (Λ : Fin d → Fin p → ℤ) (e : Fin k → Fin d) (c : Fin k → Fin p) {i j : Fin k} →
  i F.< j → e i ≡ e j → det (λ r s → Λ (e r) (c s)) ≡ 0ℤ
repeated-row {d} {p} {k} Λ e c {i} {j} i<j q = trans (cong D (tabulate-∘ A′ e)) (repeated-rows A′ (tabulate e) i<j rep)
  where
  A′ : Fin d → Fin k → ℤ
  A′ x s = Λ x (c s)
  rep : lookup (tabulate e) i ≡ lookup (tabulate e) j
  rep = trans (lookup∘tabulate e i) (trans q (sym (lookup∘tabulate e j)))

-- Either two positions i < j carry the same value, or the map is injective.
split : ∀ {n m} (f : Fin n → Fin m) → (∃ λ i → ∃ λ j → (i F.< j) × (f i ≡ f j)) ⊎ Injection f
split f with any? (λ i → any? (λ j → (i <? j) ×? (f i ≟ f j)))
... | yes (i , j , i<j , e) = inj₁ (i , j , i<j , e)
... | no none = inj₂ inj
  where
  inj : Injection f
  inj {i} {j} e with <-cmp i j
  ... | tri< i<j _ _ = ⊥-elim (none (i , j , i<j , e))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ j<i = ⊥-elim (none (j , i , j<i , sym e))

------------------------------------------------------------------------
-- The line matrix and its unit columns.

module _ {d p : ℕ} (Λ : Fin d → Fin p → ℤ) (β : Fin d → Fin p)
         (unit : ∀ a i → Λ i (β a) ≡ δ a i) where

  -- Unit column expansion: a missing row a with its basis column in front.
  expand : ∀ {k} (e : Fin k → Fin d) (c : Fin k → Fin p) (a : Fin d) → (∀ i → e i ≢ a) →
    det (λ i j → Λ (cons a e i) (cons (β a) c j)) ≡ det (λ i j → Λ (e i) (c j))
  expand {k} e c a miss-e = trans (det-block M first-col)
    (trans (cong (λ x → x Z.* det (λ i j → M (F.suc i) (F.suc j))) m00) (IP.*-identityˡ _))
    where
    M : Fin (suc k) → Fin (suc k) → ℤ
    M i j = Λ (cons a e i) (cons (β a) c j)
    first-col : ∀ i → M (F.suc i) F.zero ≡ 0ℤ
    first-col i = trans (unit a (e i)) (miss (λ eq → miss-e i (sym eq)))
    m00 : M F.zero F.zero ≡ 1ℤ
    m00 = trans (unit a a) (hit refl)

  module _ (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) where

    -- Base case: a d × d minor with a row permutation e. The permutation matrix rowsAt e
    -- has determinant ±1, because rowsAt e · colsAt e = I.
    base-abs : ∀ (e : Fin d → Fin d) → Injection e → ∀ (c : Fin d → Fin p) →
      ∣ det (λ i j → Λ (e i) (c j)) ∣ ≤ 1
    base-abs e inj c = NP.≤-trans (NP.≤-reflexive (trans (cong ∣_∣ minor-eq) (IP.abs-* (det (rowsAt e)) (det Mat))))
      (NP.≤-trans (NP.*-mono-≤ (unit-abs (det (rowsAt e)) (det (colsAt e)) unit-prod)
                    (bound-of-col c))
        NP.≤-refl)
      where
      bound-of-col : ∀ (c′ : Fin d → Fin p) → ∣ det (λ i j → Λ i (c′ j)) ∣ ≤ 1
      bound-of-col c′ with split c′
      ... | inj₁ (i , j , i<j , q) = subst (λ x → ∣ x ∣ ≤ 1) (sym (repeated-col Λ c′ i<j q)) z≤n
      ... | inj₂ injc = abs-small (Hinj c′ injc)
      Mat : Fin d → Fin d → ℤ
      Mat i j = Λ i (c j)
      minor-eq : det (λ i j → Λ (e i) (c j)) ≡ det (rowsAt e) Z.* det Mat
      minor-eq = trans (det-cong (λ i j → sym (select-rows e Mat i j))) (det-mul (rowsAt e) Mat)
      unit-prod : det (rowsAt e) Z.* det (colsAt e) ≡ 1ℤ
      unit-prod = trans (sym (det-mul (rowsAt e) (colsAt e)))
        (trans (det-cong (rowsAt-colsAt e inj)) (det-identity d))

    -- Descending induction on the number n = d − k of missing rows.
    bound : ∀ n {k} → k + n ≡ d → (e : Fin k → Fin d) → Injection e → (c : Fin k → Fin p) →
      ∣ det (λ i j → Λ (e i) (c j)) ∣ ≤ 1
    bound zero {k} eq = base-case (trans (sym (NP.+-identityʳ k)) eq)
      where
      base-case : ∀ {k′} → k′ ≡ d → (e : Fin k′ → Fin d) → Injection e → (c : Fin k′ → Fin p) →
        ∣ det (λ i j → Λ (e i) (c j)) ∣ ≤ 1
      base-case refl = base-abs
    bound (suc n) {k} eq e inj c = subst (λ x → ∣ x ∣ ≤ 1) (expand e c a miss-a)
      (bound n eq2 (cons a e) inj′ (cons (β a) c))
      where
      kd : suc k ≤ d
      kd = NP.≤-trans (s≤s (NP.m≤m+n k n)) (NP.≤-reflexive (trans (sym (NP.+-suc k n)) eq))
      eq2 : suc k + n ≡ d
      eq2 = trans (sym (NP.+-suc k n)) eq
      aa = missing e kd
      a = proj₁ aa
      miss-a = proj₂ aa
      inj′ : Injection (cons a e)
      inj′ {F.zero} {F.zero} _ = refl
      inj′ {F.zero} {F.suc j} q = ⊥-elim (miss-a j (sym q))
      inj′ {F.suc i} {F.zero} q = ⊥-elim (miss-a i q)
      inj′ {F.suc i} {F.suc j} q = cong F.suc (inj q)

  -- Lemma 2: every square minor with injective row selection is in {−1,0,1}.
  lemma2 : (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) →
    ∀ {k} (e : Fin k → Fin d) → Injection e → (c : Fin k → Fin p) →
    Small (det (λ i j → Λ (e i) (c j)))
  lemma2 Hinj {k} e inj c = small-of-abs _ (bound Hinj (d ∸ k) (NP.m+[n∸m]≡n (injective⇒≤ inj)) e inj c)

  -- Lemma 2 for arbitrary row selections: a repeated row gives 0, an injective one is Lemma 2.
  lemma2-any : (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) →
    ∀ {k} (e : Fin k → Fin d) → (c : Fin k → Fin p) →
    Small (det (λ i j → Λ (e i) (c j)))
  lemma2-any Hinj e c with split e
  ... | inj₁ (i , j , i<j , q) = subst Small (sym (repeated-row Λ e c i<j q)) nil
  ... | inj₂ inj = lemma2 Hinj e inj c
