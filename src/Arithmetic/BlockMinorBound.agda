{-# OPTIONS --safe --without-K #-}
-- Square minors of a labelled block-sparse matrix have |det| ≤ 1 (piece (d) of the block-sparse minor lemma).
--
-- Data. Λ : d × p integer matrix; β : Fin d → Fin p with Λ i (β a) = δ a i; and every d × d minor with
-- injective column selection lies in {−1, 0, 1} (`Hinj`). For n, row labels R, column labels C : Fin n → ℕ,
-- row selection e : Fin n → Fin d and column selection c : Fin n → Fin p, put
--     E i t = δ(R i, C t) · Λ(e t, c i).
-- This is the minor B((j,b),t) = δ(j, j_t) Λ(a_t, b) with R i = j, c i = b, C t = j_t, e t = a_t.
--
-- Theorem (`bound`). If R and C are monotone, then |det E| ≤ 1.
-- Proof, by strong induction on n. Put r₀ = R 0 and c₀ = C 0; monotone labels are minimal at 0.
--   * r₀ < c₀ (or c₀ < r₀): the first a = pre R r₀ rows (or columns) vanish against the rest, so
--     `Arithmetic.ZeroBlockDet.zero-block` (applied to E or its transpose) gives det E = 0.
--   * r₀ = c₀ = r: let a, b be the run lengths of r in R and C. If b < a (a < b), `zero-block` (on the
--     transpose) gives det E = 0.
--   * a = b = n: E i t = Λ(e t, c i) everywhere; `LineMinorUnit.lemma2-any` bounds the minor.
--   * a = b < n: `two-block-cast` splits det E into det(top) · det(bottom) with blocks of sizes a and n − a.
--     Both blocks are instances of E of smaller size, so the induction hypothesis bounds each by 1.
module Arithmetic.BlockMinorBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _<_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ; cast; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (toℕ-cast; toℕ-↑ˡ; toℕ-↑ʳ; toℕ<n)
open import Data.Integer.Base using (ℤ; 0ℤ; ∣_∣; _*_)
import Data.Integer.Properties as IP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.IncidenceMinors using (Small; Injection; δ)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; I)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; det-identity)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Matrix.DeterminantReindex IP.+-*-commutativeRing using (det-cast)
open import Arithmetic.LineMinorUnit using (abs-small; lemma2-any)
open import Arithmetic.PrefixLength
open import Arithmetic.TwoBlockSplit using (two-block; top; bottom)
open import Arithmetic.ZeroBlockDet using (zero-block)


-- `Family`: the same bound when the lines depend on the block label, E i t = δ(R i, C t) · Λ_{C t}(e t, c i).
-- Each Λ_l needs its own unit columns β_l and the minor hypothesis; the proof is unchanged, because a leaf has
-- a single label.
module Family {d p : ℕ} (Λ : ℕ → Fin d → Fin p → ℤ) (β : ℕ → Fin d → Fin p)
  (unit : ∀ l a i → Λ l i (β l a) ≡ δ a i)
  (Hinj : ∀ l (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ l i (c j)))) where
  ------------------------------------------------------------------------
  -- Entries.

  sel : ∀ {A : Set} → Dec A → ℤ → ℤ
  sel (yes _) x = x
  sel (no _) _ = 0ℤ

  E : ∀ {n} → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → Fin d) → (Fin n → Fin p) → Matrix n n
  E R C e c i t = sel (R i NP.≟ C t) (Λ (C t) (e t) (c i))

  E-zero : ∀ {n} (R C : Fin n → ℕ) (e : Fin n → Fin d) (c : Fin n → Fin p) (i t : Fin n) →
    R i ≢ C t → E R C e c i t ≡ 0ℤ
  E-zero R C e c i t ne = aux (R i NP.≟ C t) ne
    where
    aux : ∀ (q : Dec (R i ≡ C t)) → R i ≢ C t → sel q (Λ (C t) (e t) (c i)) ≡ 0ℤ
    aux (yes q) ne′ = ⊥-elim (ne′ q)
    aux (no _) _ = refl

  E-eq : ∀ {n} (R C : Fin n → ℕ) (e : Fin n → Fin d) (c : Fin n → Fin p) (i t : Fin n) →
    R i ≡ C t → E R C e c i t ≡ Λ (C t) (e t) (c i)
  E-eq R C e c i t q = aux (R i NP.≟ C t) q
    where
    aux : ∀ (q′ : Dec (R i ≡ C t)) → R i ≡ C t → sel q′ (Λ (C t) (e t) (c i)) ≡ Λ (C t) (e t) (c i)
    aux (yes _) _ = refl
    aux (no ¬q) q″ = ⊥-elim (¬q q″)

  -- Two strict orders that cannot both hold: x < y ≤ z and x = z.
  lt-⊥ : ∀ {x y z : ℕ} → x ℕ.< y → y ℕ.≤ z → x ≡ z → ⊥
  lt-⊥ x<y y≤z x≡z = NP.<-irrefl x≡z (NP.<-≤-trans x<y y≤z)

  -- A zero block (see `zero-block`) gives |det| ≤ 1.
  zb-result : ∀ {n a b} (N : Matrix n n) → a ℕ.≤ n → b ℕ.< a →
    (∀ (i t : Fin n) → toℕ i ℕ.< a → b ℕ.≤ toℕ t → N i t ≡ 0ℤ) → ∣ det N ∣ ℕ.≤ 1
  zb-result N ha hb v = subst (λ x → ∣ x ∣ ℕ.≤ 1) (sym (zero-block ha hb N v)) z≤n

  -- The empty matrix has determinant 1.
  det-empty : (N : Matrix zero zero) → ∣ det N ∣ ℕ.≤ 1
  det-empty N = subst (λ x → ∣ x ∣ ℕ.≤ 1) (sym (trans (det-cong {M = N} {N = I} (λ ())) (det-identity zero))) (s≤s z≤n)

  -- A bound for the transpose gives the bound for the matrix.
  transpose-bound : ∀ {n} (N : Matrix n n) → ∣ det (λ i j → N j i) ∣ ℕ.≤ 1 → ∣ det N ∣ ℕ.≤ 1
  transpose-bound N h = subst (λ x → ∣ x ∣ ℕ.≤ 1) (det-transpose N) h

  -- Zero determinant gives |det| ≤ 1.
  zero-result : ∀ {n} {N : Matrix n n} → det N ≡ 0ℤ → ∣ det N ∣ ℕ.≤ 1
  zero-result {N = N} h = subst (λ x → ∣ x ∣ ℕ.≤ 1) (sym h) z≤n

  abs-prod : ∀ {x y : ℤ} → ∣ x ∣ ℕ.≤ 1 → ∣ y ∣ ℕ.≤ 1 → ∣ x * y ∣ ℕ.≤ 1
  abs-prod {x} {y} hx hy = NP.≤-trans (NP.≤-reflexive (IP.abs-* x y)) (NP.*-mono-≤ hx hy)

  -- Leaf: all labels equal, so E is the Λ-minor (up to transposition).
  leaf-bound : ∀ {n} (l : ℕ) (e : Fin n → Fin d) (c : Fin n → Fin p) (M : Matrix n n) →
    (∀ i t → M i t ≡ Λ l (e t) (c i)) → ∣ det M ∣ ℕ.≤ 1
  leaf-bound l e c M h = subst (λ x → ∣ x ∣ ℕ.≤ 1) (sym (trans (det-cong (λ i j → h i j)) (det-transpose (λ x y → Λ l (e x) (c y)))))
    (abs-small (lemma2-any (Λ l) (β l) (unit l) (Hinj l) e c))

  -- Strong induction on n.
  strong : ∀ (Φ : ℕ → Set) → (∀ n → (∀ m → m < n → Φ m) → Φ n) → ∀ n → Φ n
  strong Φ step = go
    where
    all : ∀ k m → m < k → Φ m
    all zero _ ()
    all (suc k) m (s≤s m≤k) with m NP.<? k
    ... | yes m<k = all k m m<k
    ... | no ¬m<k = subst Φ (sym (NP.≤-antisym m≤k (NP.≮⇒≥ ¬m<k))) (step k (all k))
    go : ∀ n → Φ n
    go n = all (suc n) n (s≤s NP.≤-refl)

  ------------------------------------------------------------------------
  -- Splitting off a block.

  two-block-cast : ∀ (a m′ : ℕ) {n} (eq : a ℕ.+ m′ ≡ n) (N : Matrix n n) →
    (∀ (i : Fin m′) (j : Fin a) → N (cast eq (a ↑ʳ i)) (cast eq (j ↑ˡ m′)) ≡ 0ℤ) →
    det N ≡ det (top a m′ (λ x y → N (cast eq x) (cast eq y))) * det (bottom a m′ (λ x y → N (cast eq x) (cast eq y)))
  two-block-cast a m′ eq N low = trans (sym (det-cast eq N))
    (two-block {a} {m′} (λ x y → N (cast eq x) (cast eq y)) low)

  -- Positions of the blocks after a cast.
  cast-↑ˡ : ∀ {n a m′} (eq : a ℕ.+ m′ ≡ n) (i : Fin a) → toℕ (cast eq (i ↑ˡ m′)) ≡ toℕ i
  cast-↑ˡ {a = a} {m′ = m′} eq i = P.trans (toℕ-cast eq (i ↑ˡ m′)) (toℕ-↑ˡ i m′)

  cast-↑ʳ : ∀ {n a m′} (eq : a ℕ.+ m′ ≡ n) (i : Fin m′) → toℕ (cast eq (a ↑ʳ i)) ≡ a ℕ.+ toℕ i
  cast-↑ʳ {a = a} eq i = P.trans (toℕ-cast eq (a ↑ʳ i)) (toℕ-↑ʳ a i)

  sub-lt : ∀ m a → suc zero ℕ.≤ a → (suc m ∸ a) ℕ.< suc m
  sub-lt m zero ()
  sub-lt m (suc a) _ = s≤s (NP.m∸n≤m m a)

  ------------------------------------------------------------------------
  -- The bound.

  Bound : ℕ → Set
  Bound n = ∀ (R C : Fin n → ℕ) (e : Fin n → Fin d) (c : Fin n → Fin p) → Mono R → Mono C →
    ∣ det (E R C e c) ∣ ℕ.≤ 1

  -- Case r₀ < c₀: the first a rows vanish in all columns.
  case-lt : ∀ m (R C : Fin (suc m) → ℕ) (e : Fin (suc m) → Fin d) (c : Fin (suc m) → Fin p) →
    Mono R → Mono C → R F.zero ℕ.< C F.zero → ∣ det (E R C e c) ∣ ℕ.≤ 1
  case-lt m R C e c mR mC r<c = zb-result (E R C e c) a≤n 0<a vanish
    where
    a : ℕ
    a = pre (suc m) R (R F.zero)
    a≤n : a ℕ.≤ suc m
    a≤n = pre≤ (suc m) R (R F.zero)
    0<a : zero ℕ.< a
    0<a = pre-pos m R (R F.zero) refl
    vanish : ∀ i t → toℕ i ℕ.< a → zero ℕ.≤ toℕ t → E R C e c i t ≡ 0ℤ
    vanish i t ia _ = E-zero R C e c i t (λ q → lt-⊥ r<c (mC z≤n) (trans (sym (prefix-eq (suc m) R (R F.zero) i ia)) q))

  -- Case c₀ < r₀: the same for the transpose.
  case-gt : ∀ m (R C : Fin (suc m) → ℕ) (e : Fin (suc m) → Fin d) (c : Fin (suc m) → Fin p) →
    Mono R → Mono C → C F.zero ℕ.< R F.zero → ∣ det (E R C e c) ∣ ℕ.≤ 1
  case-gt m R C e c mR mC c<r = transpose-bound (E R C e c) (zb-result (λ i j → E R C e c j i) a≤n 0<a vanish)
    where
    a : ℕ
    a = pre (suc m) C (C F.zero)
    a≤n : a ℕ.≤ suc m
    a≤n = pre≤ (suc m) C (C F.zero)
    0<a : zero ℕ.< a
    0<a = pre-pos m C (C F.zero) refl
    vanish : ∀ i t → toℕ i ℕ.< a → zero ℕ.≤ toℕ t → (λ i j → E R C e c j i) i t ≡ 0ℤ
    vanish i t ia _ = E-zero R C e c t i (λ q → lt-⊥ c<r (mR z≤n)
      (trans (sym (prefix-eq (suc m) C (C F.zero) i ia)) (sym q)))

  -- Case r₀ = c₀ = r: compare the run lengths a (rows) and b (columns).
  case-eq : ∀ m → (∀ k → k ℕ.< suc m → Bound k) → (R C : Fin (suc m) → ℕ) (e : Fin (suc m) → Fin d)
    (c : Fin (suc m) → Fin p) → Mono R → Mono C → R F.zero ≡ C F.zero → ∣ det (E R C e c) ∣ ℕ.≤ 1
  case-eq m ih R C e c mR mC r≡c = aux (NP.<-cmp a b)
    where
    r : ℕ
    r = R F.zero
    a b : ℕ
    a = pre (suc m) R r
    b = pre (suc m) C r
    lowR : ∀ i → r ℕ.≤ R i
    lowR i = mR z≤n
    lowC : ∀ t → r ℕ.≤ C t
    lowC t = subst (λ x → x ℕ.≤ C t) (sym r≡c) (mC z≤n)
    a≤n : a ℕ.≤ suc m
    a≤n = pre≤ (suc m) R r
    b≤n : b ℕ.≤ suc m
    b≤n = pre≤ (suc m) C r
    pR : ∀ i → toℕ i ℕ.< a → R i ≡ r
    pR i ia = prefix-eq (suc m) R r i ia
    pC : ∀ t → toℕ t ℕ.< b → C t ≡ r
    pC t tb = prefix-eq (suc m) C r t tb
    a≥1 : suc zero ℕ.≤ a
    a≥1 = pre-pos m R r refl

    aux : Tri (a ℕ.< b) (a ≡ b) (b ℕ.< a) → ∣ det (E R C e c) ∣ ℕ.≤ 1
    aux (tri< a<b _ _) = transpose-bound (E R C e c) (zb-result (λ i j → E R C e c j i) b≤n a<b vanish-t)
      where
      vanish-t : ∀ i t → toℕ i ℕ.< b → a ℕ.≤ toℕ t → (λ i j → E R C e c j i) i t ≡ 0ℤ
      vanish-t i t ib at = E-zero R C e c t i (λ q → lt-⊥ {x = r} {y = R t} {z = R t}
        (prefix-gt (suc m) R r lowR mR t at) NP.≤-refl (sym (trans q (pC i ib))))
    aux (tri> _ _ b<a) = zb-result (E R C e c) a≤n b<a vanish
      where
      vanish : ∀ i t → toℕ i ℕ.< a → b ℕ.≤ toℕ t → E R C e c i t ≡ 0ℤ
      vanish i t ia bt = E-zero R C e c i t (λ q → lt-⊥ {x = r} {y = C t} {z = C t}
        (prefix-gt (suc m) C r lowC mC t bt) NP.≤-refl (trans (sym (pR i ia)) q))
    aux (tri≈ _ a≡b _) = size-case (NP.<-cmp a (suc m))
      where
      split-case : a ℕ.< suc m → a ≡ b → ∣ det (E R C e c) ∣ ℕ.≤ 1
      split-case a<sm ab = final
        where
        m′ : ℕ
        m′ = suc m ∸ a
        eqs : a ℕ.+ m′ ≡ suc m
        eqs = NP.m+[n∸m]≡n a≤n
        hR : ∀ (i : Fin m′) → a ℕ.≤ toℕ (cast eqs (a ↑ʳ i))
        hR i = subst (a ℕ.≤_) (sym (cast-↑ʳ eqs i)) (NP.m≤m+n a (toℕ i))
        jb : ∀ (j : Fin a) → toℕ (cast eqs (j ↑ˡ m′)) ℕ.< b
        jb j = subst (λ x → x ℕ.< b) (sym (cast-↑ˡ eqs j))
                 (subst (toℕ j ℕ.<_) ab (toℕ<n j))
        low : ∀ (i : Fin m′) (j : Fin a) → E R C e c (cast eqs (a ↑ʳ i)) (cast eqs (j ↑ˡ m′)) ≡ 0ℤ
        low i j = E-zero R C e c _ _ (λ q → lt-⊥ (prefix-gt (suc m) R r lowR mR _ (hR i)) NP.≤-refl
                    (sym (trans q (pC _ (jb j)))))
        fup : ∀ {i j : Fin a} → toℕ i ℕ.≤ toℕ j → toℕ (cast eqs (i ↑ˡ m′)) ℕ.≤ toℕ (cast eqs (j ↑ˡ m′))
        fup {i} {j} le = P.subst₂ ℕ._≤_ (sym (cast-↑ˡ eqs i)) (sym (cast-↑ˡ eqs j)) le
        fdown : ∀ {i j : Fin m′} → toℕ i ℕ.≤ toℕ j → toℕ (cast eqs (a ↑ʳ i)) ℕ.≤ toℕ (cast eqs (a ↑ʳ j))
        fdown {i} {j} le = P.subst₂ ℕ._≤_ (sym (cast-↑ʳ eqs i)) (sym (cast-↑ʳ eqs j)) (NP.+-mono-≤ NP.≤-refl le)
        topB : ∣ det (top a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y))) ∣ ℕ.≤ 1
        topB = ih a a<sm (λ i → R (cast eqs (i ↑ˡ m′))) (λ i → C (cast eqs (i ↑ˡ m′)))
                 (λ i → e (cast eqs (i ↑ˡ m′))) (λ i → c (cast eqs (i ↑ˡ m′)))
                 (λ le → mR (fup le)) (λ le → mC (fup le))
        botB : ∣ det (bottom a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y))) ∣ ℕ.≤ 1
        botB = ih m′ (sub-lt m a a≥1) (λ i → R (cast eqs (a ↑ʳ i))) (λ i → C (cast eqs (a ↑ʳ i)))
                 (λ i → e (cast eqs (a ↑ʳ i))) (λ i → c (cast eqs (a ↑ʳ i)))
                 (λ le → mR (fdown le)) (λ le → mC (fdown le))
        split-eq : det (E R C e c) ≡ det (top a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y)))
                     * det (bottom a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y)))
        split-eq = two-block-cast a m′ eqs (E R C e c) low
        final : ∣ det (E R C e c) ∣ ℕ.≤ 1
        final = subst (λ x → ∣ x ∣ ℕ.≤ 1) (sym split-eq)
                  (abs-prod {x = det (top a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y)))}
                  {y = det (bottom a m′ (λ x y → E R C e c (cast eqs x) (cast eqs y)))} topB botB)
      size-case : Tri (a ℕ.< suc m) (a ≡ suc m) (suc m ℕ.< a) → ∣ det (E R C e c) ∣ ℕ.≤ 1
      size-case (tri< a<sm _ _) = split-case a<sm a≡b
      size-case (tri≈ _ a≡sm _) = leaf-bound r e c (E R C e c)
        (λ i t → trans (E-eq R C e c i t (trans (pR i (subst (toℕ i ℕ.<_) (sym a≡sm) (toℕ<n i))) (sym (pCt t))))
                       (cong (λ l → Λ l (e t) (c i)) (pCt t)))
        where
        pCt : ∀ t → C t ≡ r
        pCt t = pC t (subst (toℕ t ℕ.<_) (sym (trans (sym a≡b) a≡sm)) (toℕ<n t))
      size-case (tri> _ _ sm<a) = ⊥-elim (lt-⊥ sm<a a≤n refl)

  bound-step : ∀ n → (∀ k → k ℕ.< n → Bound k) → Bound n
  bound-step zero _ R C e c _ _ = det-empty (E R C e c)
  bound-step (suc m) ih R C e c mR mC with NP.<-cmp (R F.zero) (C F.zero)
  ... | tri< r<c _ _ = case-lt m R C e c mR mC r<c
  ... | tri≈ _ r≡c _ = case-eq m ih R C e c mR mC r≡c
  ... | tri> _ _ c<r = case-gt m R C e c mR mC c<r

  -- Main statement: for monotone labels, every square minor of the labelled block-sparse matrix is in [−1, 1].
  bound : ∀ n → Bound n
  bound = strong Bound bound-step

-- The original statement: one set of lines for every label.
module Params {d p : ℕ} (Λ : Fin d → Fin p → ℤ) (β : Fin d → Fin p)
  (unit : ∀ a i → Λ i (β a) ≡ δ a i)
  (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) =
  Family (λ _ → Λ) (λ _ → β) (λ _ → unit) (λ _ → Hinj)
