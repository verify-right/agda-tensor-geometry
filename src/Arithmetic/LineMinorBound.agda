{-# OPTIONS --safe --without-K #-}
-- Lemma 3: the minor bound of `AllocationBound.minor-bound` for an arbitrary set of lines.
--
-- Setting. V is an integer r × m matrix. Each of k selected columns s has an original column col s ∈ Fin m and
-- a line lin s ∈ Fin p, the column index of an integer d × p matrix Λ. Expanded rows are pairs (j , a) with
-- j < r and a < d; the pair is the index combine j a ∈ Fin (r · d). For ρ : Fin k → Fin (r · d) the minor is
--     M ρ (s , t) = V (j_t , col s) · Λ (a_t , lin s),        where (j_t , a_t) = ρ t.
--
-- Theorem (`minor-bound`). If every d × d minor of Λ with injective column selection lies in {−1, 0, 1}, and
-- Λ has the standard basis among its columns (`Params` hypotheses of `Arithmetic.BlockMinorBound`), then
--     |det (M ρ)| ≤ ∏_s Σ_j |V (j , col s)|.
--
-- Proof (Cauchy–Binet with a 0/1 middle index). Put the middle index (j , c) ∈ Fin r × Fin p and
--     A (s , (j , c)) = V (j , col s) · δ(c , lin s),          B ((j , c) , t) = δ(j , j_t) · Λ (a_t , c).
-- Then A · B = M ρ, because the only middle index that survives is (j_t , lin s).
--   * `IncidenceMixture.mixture`: |det (A · B)| ≤ volume (tabulate A), provided every k × k minor of B is
--     in [−1, 1]. Such a minor is an instance of the block-sparse matrix E of `BlockMinorBound`, with arbitrary
--     labels, so `SelectedMinorBound.Any.bound-any` applies.
--   * volume (tabulate A) = volume (tabulate (λ s j → V j (col s))): row s of A has, for each j, the single
--     block of entries V (j , col s) in the column (j , lin s). The row sums are equal by the combine decomposition
--     of sums (`Matrix.Kronecker.sum-combine`).
--
-- The case Λ = [[1,0,1],[0,1,1]] (lines A, B, C) gives back `AllocationBound.minor-bound` (module
-- `Arithmetic.AllocationLineInstance`, a separate commit).
module Arithmetic.LineMinorBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; 0ℤ; 1ℤ)
import Data.Integer.Properties as IP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; sum; sum-cong-≋; _·_)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; Row)
open import Matrix.IncidenceMinors using (Small; Injection; δ; hit; miss; nil; pos; neg)
open import Data.Integer.Base using (-[1+_]; +_)
open import Matrix.Kronecker NP.+-*-commutativeSemiring using () renaming (sum-combine to sumℕ-combine)
open import Matrix.Base NP.+-*-semiring using () renaming (sum to sumℕ; sum-cong-≋ to sumℕ-cong)
open import Arithmetic.IncidenceMixture using (mixture; volume)
open import Arithmetic.MinorProductBound using (sumN)
import Arithmetic.BlockMinorBound as BMB
import Arithmetic.SelectedMinorBound as SMB

------------------------------------------------------------------------
-- Index arithmetic on Fin (r · q).

qt : ∀ {r q} → Fin (r ℕ.* q) → Fin r
qt {r} {q} l = proj₁ (remQuot {r} q l)

rm : ∀ {r q} → Fin (r ℕ.* q) → Fin q
rm {r} {q} l = proj₂ (remQuot {r} q l)

qt-combine : ∀ {r q} (j : Fin r) (a : Fin q) → qt {r} {q} (combine j a) ≡ j
qt-combine j a = cong proj₁ (FP.remQuot-combine j a)

rm-combine : ∀ {r q} (j : Fin r) (a : Fin q) → rm {r} {q} (combine j a) ≡ a
rm-combine j a = cong proj₂ (FP.remQuot-combine j a)

-- δ at a pair index factors through its two coordinates.
δ-pair : ∀ {r q} (l : Fin (r ℕ.* q)) (j : Fin r) (c : Fin q) →
  δ l (combine j c) ≡ δ (qt {r} {q} l) j Z.* δ (rm {r} {q} l) c
δ-pair {r} {q} l j c = go (qt {r} {q} l FP.≟ j) (rm {r} {q} l FP.≟ c)
  where
  go : Dec (qt {r} {q} l ≡ j) → Dec (rm {r} {q} l ≡ c) → δ l (combine j c) ≡ δ (qt {r} {q} l) j Z.* δ (rm {r} {q} l) c
  go (yes e₁) (yes e₂) = trans (hit {m = r ℕ.* q} (trans (sym (combine-qr l)) (cong₂ combine e₁ e₂)))
    (sym (cong₂ Z._*_ (hit {m = r} e₁) (hit {m = q} e₂)))
    where
    combine-qr : ∀ (x : Fin (r ℕ.* q)) → combine {r} {q} (qt {r} {q} x) (rm {r} {q} x) ≡ x
    combine-qr x = FP.combine-remQuot {r} q x
  go (no n₁) _ = trans (miss {m = r ℕ.* q} (λ eq → n₁ (trans (cong (qt {r} {q}) eq) (qt-combine j c))))
    (sym (trans (cong (Z._* δ (rm {r} {q} l) c) (miss {m = r} n₁)) (IP.*-zeroˡ (δ (rm {r} {q} l) c))))
  go (yes _) (no n₂) = trans (miss {m = r ℕ.* q} (λ eq → n₂ (trans (cong (rm {r} {q}) eq) (rm-combine j c))))
    (sym (trans (cong (δ (qt {r} {q} l) j Z.*_) (miss {m = q} n₂)) (IP.*-zeroʳ (δ (qt {r} {q} l) j))))

------------------------------------------------------------------------
-- Facts about δ.

private
  δ-sym : ∀ {n} (x y : Fin n) → δ x y ≡ δ y x
  δ-sym x y = go (x FP.≟ y)
    where
    go : Dec (x ≡ y) → δ x y ≡ δ y x
    go (yes e) = trans (hit e) (sym (hit (sym e)))
    go (no ne) = trans (miss ne) (sym (miss (λ e → ne (sym e))))

  -- Replacing the value of a function at x by its value at y, under the indicator δ x y.
  repl : ∀ {n} (h : Fin n → ℤ) (x y : Fin n) → h x Z.* δ x y ≡ h y Z.* δ x y
  repl h x y = go (x FP.≟ y)
    where
    go : Dec (x ≡ y) → h x Z.* δ x y ≡ h y Z.* δ x y
    go (yes e) = cong (Z._* δ x y) (cong h e)
    go (no ne) = trans (trans (cong (h x Z.*_) (miss ne)) (IP.*-zeroʳ (h x)))
                   (sym (trans (cong (h y Z.*_) (miss ne)) (IP.*-zeroʳ (h y))))

  -- Sums of integers against δ: the value at the selected index.
  δ-suc : ∀ {n} → (l x : Fin n) → δ (F.suc l) (F.suc x) ≡ δ l x
  δ-suc {n} l x = go (l FP.≟ x)
    where
    go : Dec (l ≡ x) → δ (F.suc l) (F.suc x) ≡ δ l x
    go (yes eq) = trans (hit (cong F.suc eq)) (sym (hit eq))
    go (no ne) = trans (miss (λ eq → ne (FP.suc-injective eq))) (sym (miss ne))

  sum-zero : ∀ {n} (x : Fin n → ℤ) → (∀ j → x j ≡ 0ℤ) → sum x ≡ 0ℤ
  sum-zero {zero} x h = refl
  sum-zero {suc n} x h = cong₂ Z._+_ (h F.zero) (sum-zero (λ j → x (F.suc j)) (λ j → h (F.suc j)))

  -- Σ_j x_j δ(j₀ , j) = x_{j₀}.
  sum-δ-first : ∀ {n} (x : Fin n → ℤ) (j₀ : Fin n) → sum (λ j → x j Z.* δ j₀ j) ≡ x j₀
  sum-δ-first {suc n} x F.zero = trans
    (cong₂ Z._+_ (trans (cong (x F.zero Z.*_) (hit {m = suc n} {i = F.zero} {j = F.zero} refl)) (IP.*-identityʳ (x F.zero)))
      (sum-zero _ (λ j → trans (cong (x (F.suc j) Z.*_) (miss {m = suc n} {i = F.zero} {j = F.suc j} (λ ()))) (IP.*-zeroʳ (x (F.suc j))))))
    (IP.+-identityʳ (x F.zero))
  sum-δ-first {suc n} x (F.suc j₀) = trans
    (cong₂ Z._+_ (trans (cong (x F.zero Z.*_) (miss {i = F.suc j₀} {j = F.zero} (λ ()))) (IP.*-zeroʳ (x F.zero)))
      (trans (sum-cong-≋ (λ j → cong (x (F.suc j) Z.*_) (δ-suc j₀ j))) (sum-δ-first (λ j → x (F.suc j)) j₀)))
    (IP.+-identityˡ (x (F.suc j₀)))

  -- Σ_j x_j δ(j , j₀) = x_{j₀}.
  sum-δ-last : ∀ {n} (x : Fin n → ℤ) (j₀ : Fin n) → sum (λ j → x j Z.* δ j j₀) ≡ x j₀
  sum-δ-last x j₀ = trans (sum-cong-≋ (λ j → cong (x j Z.*_) (δ-sym j j₀))) (sum-δ-first x j₀)

  -- Σ_c x_c |δ(c , c₀)| = x_{c₀} over ℕ.
  abs-δ-hit : ∀ {n} (x : Fin n) → ∣ δ x x ∣ ≡ 1
  abs-δ-hit {n} x = cong ∣_∣ (hit {m = n} {i = x} {j = x} refl)

  abs-δ-miss : ∀ {n} {x y : Fin n} → x ≢ y → ∣ δ x y ∣ ≡ 0
  abs-δ-miss ne = cong ∣_∣ (miss ne)

  sum-zeroℕ : ∀ {n} (x : Fin n → ℕ) → (∀ j → x j ≡ 0) → sumℕ x ≡ 0
  sum-zeroℕ {zero} x h = refl
  sum-zeroℕ {suc n} x h = cong₂ ℕ._+_ (h F.zero) (sum-zeroℕ (λ j → x (F.suc j)) (λ j → h (F.suc j)))

  sum-ind : ∀ {n} (x : Fin n → ℕ) (c₀ : Fin n) → sumℕ (λ c → x c ℕ.* ∣ δ c c₀ ∣) ≡ x c₀
  sum-ind {zero} x ()
  sum-ind {suc n} x F.zero = trans
    (cong₂ ℕ._+_ (trans (cong (x F.zero ℕ.*_) (abs-δ-hit {n = suc n} F.zero)) (NP.*-identityʳ (x F.zero)))
      (sum-zeroℕ _ (λ c → trans (cong (x (F.suc c) ℕ.*_) (abs-δ-miss {n = suc n} {x = F.suc c} {y = F.zero} (λ ()))) (NP.*-zeroʳ (x (F.suc c))))))
    (NP.+-identityʳ (x F.zero))
  sum-ind {suc n} x (F.suc c₀) = trans
    (cong₂ ℕ._+_ (trans (cong (x F.zero ℕ.*_) (abs-δ-miss {x = F.zero} {y = F.suc c₀} (λ ()))) (NP.*-zeroʳ (x F.zero)))
      (trans (sumℕ-cong (λ c → cong (x (F.suc c) ℕ.*_) (cong ∣_∣ (δ-suc c c₀))))
        (sum-ind (λ c → x (F.suc c)) c₀)))
    (NP.+-identityˡ (x (F.suc c₀)))

  sumN-is-sum : ∀ {n} (f : Fin n → ℕ) → sumN f ≡ sumℕ f
  sumN-is-sum {zero} f = refl
  sumN-is-sum {suc n} f = cong (f F.zero ℕ.+_) (sumN-is-sum (λ i → f (F.suc i)))

  -- Commutative ring law used to rearrange products of four integers.
  ring4 : ∀ a b c e → (a Z.* b) Z.* (c Z.* e) ≡ (a Z.* c) Z.* (b Z.* e)
  ring4 = solve-∀

  -- A minor with entries in {−1,0,1} from a bound by 1, as in `Params.Small` of `Matrix.IncidenceMinors`.
  small-of-abs : ∀ {x : ℤ} → ∣ x ∣ ℕ.≤ 1 → Small x
  small-of-abs {+ zero} _ = nil
  small-of-abs {+ suc zero} _ = pos
  small-of-abs {+ suc (suc n)} (s≤s ())
  small-of-abs { -[1+ zero ]} _ = neg
  small-of-abs { -[1+ suc n ]} (s≤s ())

------------------------------------------------------------------------
-- The lines Λ with their hypotheses.

-- `Family`: the lines of row group j are the columns of Λ_j (label toℕ j). The minor is
--     M ρ (s , t) = V (j_t , col s) · Λ_{j_t} (a_t , lin s),
-- and the bound and its proof are unchanged: B is block diagonal by row group, so each block uses one Λ_j.
-- A frame change by E_j⁻¹ on row group j replaces Λ by E_j⁻¹ Λ (`Arithmetic.FramedLiftBound`).
module Family {d p : ℕ} (Λ : ℕ → Fin d → Fin p → ℤ) (β : ℕ → Fin d → Fin p)
  (unit : ∀ l a i → Λ l i (β l a) ≡ δ a i)
  (Hinj : ∀ l (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ l i (c j)))) where

  open BMB.Family Λ β unit Hinj using (E; sel)
  open SMB.Family Λ β unit Hinj using (bound-any)

  -- The indicator δ as the selector used by `E`.
  sel-δ : ∀ {n} (x y : Fin n) (z : ℤ) → sel (toℕ x NP.≟ toℕ y) z ≡ δ x y Z.* z
  sel-δ x y z = go (toℕ x NP.≟ toℕ y)
    where
    go : (q : Dec (toℕ x ≡ toℕ y)) → sel q z ≡ δ x y Z.* z
    go (yes eq) = sym (trans (cong (Z._* z) (hit (FP.toℕ-injective eq))) (IP.*-identityˡ z))
    go (no ne) = sym (trans (cong (Z._* z) (miss (λ e → ne (cong toℕ e)))) (IP.*-zeroˡ z))

  -- The minor M ρ, and the factors A and B of the Cauchy–Binet decomposition.
  minor : ∀ {r m k} → Matrix r m → (Fin k → Fin m) → (Fin k → Fin p) → (Fin k → Fin (r ℕ.* d)) → Matrix k k
  minor {r} V col lin ρ s t = V (qt {r} {d} (ρ t)) (col s) Z.* Λ (toℕ (qt {r} {d} (ρ t))) (rm {r} {d} (ρ t)) (lin s)

  A : ∀ {r m k} → Matrix r m → (Fin k → Fin m) → (Fin k → Fin p) → Matrix k (r ℕ.* p)
  A {r} V col lin s l = V (qt {r} {p} l) (col s) Z.* δ (rm {r} {p} l) (lin s)

  B : ∀ {r k} → (Fin k → Fin (r ℕ.* d)) → Matrix (r ℕ.* p) k
  B {r} ρ l t = δ (qt {r} {p} l) (qt {r} {d} (ρ t)) Z.* Λ (toℕ (qt {r} {d} (ρ t))) (rm {r} {d} (ρ t)) (rm {r} {p} l)

  -- One term of the product A · B.
  term-eq : ∀ {r} (f : Fin r → ℤ) (g : Fin p → ℤ) (l : Fin (r ℕ.* p)) (j : Fin r) (c : Fin p) →
    (f (qt {r} {p} l) Z.* δ (rm {r} {p} l) c) Z.* (δ (qt {r} {p} l) j Z.* g (rm {r} {p} l)) ≡ (f j Z.* g c) Z.* δ l (combine j c)
  term-eq {r} f g l j c = trans (ring4 (f (qt {r} {p} l)) (δ (rm {r} {p} l) c) (δ (qt {r} {p} l) j) (g (rm {r} {p} l)))
    (trans (cong (Z._* (δ (rm {r} {p} l) c Z.* g (rm {r} {p} l))) (repl f (qt {r} {p} l) j))
      (trans (cong ((f j Z.* δ (qt {r} {p} l) j) Z.*_) (trans (IP.*-comm (δ (rm {r} {p} l) c) (g (rm {r} {p} l))) (repl g (rm {r} {p} l) c)))
        (trans (ring4 (f j) (δ (qt {r} {p} l) j) (g c) (δ (rm {r} {p} l) c))
          (cong ((f j Z.* g c) Z.*_) (sym (δ-pair {r} {p} l j c))))))

  AB-eq : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → Fin p) (ρ : Fin k → Fin (r ℕ.* d))
    (s t : Fin k) → (A {r} V col lin · B {r} ρ) s t ≡ minor V col lin ρ s t
  AB-eq {r} V col lin ρ s t = trans (sum-cong-≋ (λ l → term-eq (λ j → V j (col s)) (λ c → Λ (toℕ (qt {r} {d} (ρ t))) (rm {r} {d} (ρ t)) c) l (qt {r} {d} (ρ t)) (lin s)))
    (sum-δ-last (λ _ → V (qt {r} {d} (ρ t)) (col s) Z.* Λ (toℕ (qt {r} {d} (ρ t))) (rm {r} {d} (ρ t)) (lin s)) (combine (qt {r} {d} (ρ t)) (lin s)))

  -- Row sums of |A| equal the row sums of |V|.
  row-eq : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → Fin p) (s : Fin k) →
    sumN (λ l → ∣ A {r} V col lin s l ∣) ≡ sumN (λ j → ∣ V j (col s) ∣)
  row-eq {r} V col lin s = trans (sumN-is-sum (λ l → ∣ A {r} V col lin s l ∣))
    (trans (sumℕ-cong {n = r ℕ.* p} (λ l → IP.abs-* (V (qt {r} {p} l) (col s)) (δ (rm {r} {p} l) (lin s))))
      (trans (sumℕ-combine r {p} (λ l → ∣ V (qt {r} {p} l) (col s) ∣ ℕ.* ∣ δ (rm {r} {p} l) (lin s) ∣))
        (trans (sumℕ-cong {n = r} (λ i → sumℕ-cong {n = p} (λ c → cong₂ (λ a b → ∣ V a (col s) ∣ ℕ.* ∣ δ b (lin s) ∣)
                   (qt-combine {r} {p} i c) (rm-combine {r} {p} i c))))
          (trans (sumℕ-cong {n = r} (λ i → sum-ind (λ _ → ∣ V i (col s) ∣) (lin s)))
            (sym (sumN-is-sum (λ i → ∣ V i (col s) ∣)))))))

  vol-eq : ∀ {n m m′} (X : Vec (Row m) n) (Y : Vec (Row m′) n) →
    (∀ i → sumN (λ l → ∣ lookup X i l ∣) ≡ sumN (λ j → ∣ lookup Y i j ∣)) → volume X ≡ volume Y
  vol-eq [] [] _ = refl
  vol-eq (a ∷ X) (b ∷ Y) h = cong₂ ℕ._*_ (h F.zero) (vol-eq X Y (λ i → h (F.suc i)))

  volume-tab : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → Fin p) →
    volume (tabulate (A {r} V col lin)) ≡ volume (tabulate (λ s j → V j (col s)))
  volume-tab {r} V col lin = vol-eq (tabulate (A {r} V col lin)) (tabulate (λ s j → V j (col s))) rows
    where
    rows : ∀ s → sumN (λ l → ∣ lookup (tabulate (A {r} V col lin)) s l ∣)
                 ≡ sumN (λ j → ∣ lookup (tabulate (λ s′ j′ → V j′ (col s′))) s j ∣)
    rows s = trans (cong (λ R → sumN (λ l → ∣ R l ∣)) (lookup∘tabulate (A {r} V col lin) s))
      (trans (row-eq V col lin s)
        (sym (cong (λ R → sumN (λ j → ∣ R j ∣)) (lookup∘tabulate (λ s′ j′ → V j′ (col s′)) s))))

  -- Every k × k minor of B lies in {−1, 0, 1}: its labels are arbitrary, so `bound-any` applies.
  B-small : ∀ {r k} (ρ : Fin k → Fin (r ℕ.* d)) (e : Fin k → Fin (r ℕ.* p)) → Small (det (λ i j → B {r} ρ (e i) j))
  B-small {r} {k} ρ e = subst Small (sym eqd) (small-of-abs (bound-any {n = k} (λ i → toℕ (qt {r} {p} (e i))) (λ t → toℕ (qt {r} {d} (ρ t)))
                  (λ t → rm {r} {d} (ρ t)) (λ i → rm {r} {p} (e i))))
    where
    eqd : det (λ i j → B {r} ρ (e i) j) ≡ det (E {n = k} (λ i → toℕ (qt {r} {p} (e i))) (λ t → toℕ (qt {r} {d} (ρ t)))
                                       (λ t → rm {r} {d} (ρ t)) (λ i → rm {r} {p} (e i)))
    eqd = det-cong (λ i t → sym (sel-δ (qt {r} {p} (e i)) (qt {r} {d} (ρ t)) (Λ (toℕ (qt {r} {d} (ρ t))) (rm {r} {d} (ρ t)) (rm {r} {p} (e i)))))

  -- Lemma 3.
  minor-bound : ∀ {r m k} (V : Matrix r m) (col : Fin k → Fin m) (lin : Fin k → Fin p) (ρ : Fin k → Fin (r ℕ.* d)) →
    ∣ det (minor V col lin ρ) ∣ ℕ.≤ volume (tabulate (λ s j → V j (col s)))
  minor-bound {r} V col lin ρ = NP.≤-trans (NP.≤-reflexive (cong ∣_∣ (sym (det-cong (λ s t → AB-eq V col lin ρ s t)))))
    (NP.≤-trans (mixture (A {r} V col lin) (B {r} ρ) (B-small {r} ρ)) (NP.≤-reflexive (volume-tab {r} V col lin)))

-- The original statement: the same lines Λ in every row group.
module _ {d p : ℕ} (Λ : Fin d → Fin p → ℤ) (β : Fin d → Fin p)
  (unit : ∀ a i → Λ i (β a) ≡ δ a i)
  (Hinj : ∀ (c : Fin d → Fin p) → Injection c → Small (det (λ i j → Λ i (c j)))) where
  open Family (λ _ → Λ) (λ _ → β) (λ _ → unit) (λ _ → Hinj) public
