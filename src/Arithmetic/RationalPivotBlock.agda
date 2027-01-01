{-# OPTIONS --safe --without-K #-}
-- Scored minors of a pivot block diag(w, S) over a valued ℚ.
--
-- Setting as in `Arithmetic.RationalMinorMultiplier`. For w ≠ 0 and S an m × n rational matrix let
--     blk w S = [w 0; 0 S]   ((m+1) × (n+1)),
-- with row scores h, column scores g on blk and the restricted scores h ∘ suc, g ∘ suc on S. The pivot score is
--     p = h 0 + g 0 − t·v(w).
-- Results.
--   * `pivot-extend`: for every nonzero k-minor (I, J) of S, the (k+1)-minor (0 ∷ I, 0 ∷ J) of blk is nonzero with
--     score p + sc_S(I, J) (`Matrix.Determinant.Block.det-block`).
--   * `classify`: every nonzero (k+1)-minor (I, J) of blk either avoids index 0 on both sides and equals a nonzero
--     (k+1)-minor of S with the same score (`Outer`), or uses 0 on both sides and has score p + sc_S(I′, J′) for a
--     nonzero k-minor (I′, J′) of S (`Pivot`). A minor using 0 on one side only vanishes (`zero-row`).
--     Proof of the second case: transpositions move the two occurrences of 0 to the front; this multiplies the
--     determinant by units u with u² = 1, so valuations are unchanged, and permutes the score sums
--     (`Algebra.Properties.CommutativeMonoid.Sum.sum-permute`). Repeated indices give equal rows or columns and
--     hence a zero determinant (`dup-rows`), so the remaining indices are nonzero; `det-block` then factors w out.
--   * `block-max`: if a is the maximal score of nonzero k-minors of S and every nonzero (k+1)-minor of S has score
--     ≤ p + a, then p + a is the maximal score of nonzero (k+1)-minors of blk. With a concave profile of S and
--     pivot maximality D₁(S) ≤ p, the hypothesis holds, which is the Schur recurrence D_{k+1}(blk) = p + D_k(S)
--     assumed by `Arithmetic.ScoredProfileConcave.schur-concave`.
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Q
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
module Arithmetic.RationalPivotBlock
  (v : (x : ℚ) → .(x ≢ 0ℚ) → ℤ)
  (v-mul : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (nxy : x Q.* y ≢ 0ℚ) → v (x Q.* y) nxy ≡ v x nx + v y ny)
  (v-ultra : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (ns : x Q.+ y ≢ 0ℚ) → ∀ w → w ≤ v x nx → w ≤ v y ny → w ≤ v (x Q.+ y) ns)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Fin.Permutation.Components using (transpose; transpose[i,j,i]≡j)
import Data.Fin.Permutation as Perm
import Data.Integer.Properties as ZP
import Data.Rational.Properties as QP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (Matrix; _ᵀ)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; det-cong)
open import Matrix.Determinant.Transpose QP.+-*-commutativeRing using (det-transpose)
open import Matrix.Determinant.Block QP.+-*-commutativeRing using (det-block)
open import Matrix.Selection (CommutativeRing.semiring QP.+-*-commutativeRing) using (rowsAt)
open import Algebra.Properties.CommutativeMonoid.Sum ZP.+-0-commutativeMonoid using (sum; sum-permute)
open import Arithmetic.RationalValuation 0 using (xy≢0)
open import Arithmetic.RationalMinorMultiplier v v-mul v-ultra using (ΣF; score; v-cong; v-one)
open import Arithmetic.RationalMinorReorder
  using (rows-det; cols-det; unit-square; transpose-inj; dup-rows; zero-row)

------------------------------------------------------------------------
-- The pivot block.

blk : ∀ {m n} → ℚ → Matrix m n → Matrix (suc m) (suc n)
blk w S fz fz = w
blk w S fz (fs j) = 0ℚ
blk w S (fs i) fz = 0ℚ
blk w S (fs i) (fs j) = S i j

cons : ∀ {k m} → (Fin k → Fin m) → Fin (suc k) → Fin (suc m)
cons I fz = fz
cons I (fs a) = fs (I a)

unfs : ∀ {m} (x : Fin (suc m)) → x ≢ fz → Fin m
unfs fz ne = ⊥-elim (ne refl)
unfs (fs y) _ = y

unfs-spec : ∀ {m} (x : Fin (suc m)) (ne : x ≢ fz) → fs (unfs x ne) ≡ x
unfs-spec fz ne = ⊥-elim (ne refl)
unfs-spec (fs y) _ = refl

private
  col0 : ∀ {m n} w (S : Matrix m n) x → x ≢ fz → blk w S x fz ≡ 0ℚ
  col0 w S fz ne = ⊥-elim (ne refl)
  col0 w S (fs x) _ = refl

  row0 : ∀ {m n} w (S : Matrix m n) y → y ≢ fz → blk w S fz y ≡ 0ℚ
  row0 w S fz ne = ⊥-elim (ne refl)
  row0 w S (fs y) _ = refl

  inner : ∀ {m n} w (S : Matrix m n) x y (nx : x ≢ fz) (ny : y ≢ fz) → blk w S x y ≡ S (unfs x nx) (unfs y ny)
  inner w S fz y nx ny = ⊥-elim (nx refl)
  inner w S (fs x) fz nx ny = ⊥-elim (ny refl)
  inner w S (fs x) (fs y) nx ny = refl

  ΣF-cong : ∀ {k} {f f′ : Fin k → ℤ} → (∀ a → f a ≡ f′ a) → ΣF f ≡ ΣF f′
  ΣF-cong {zero} e = refl
  ΣF-cong {suc k} e = cong₂ _+_ (e fz) (ΣF-cong (λ a → e (fs a)))

  ΣF-sum : ∀ {k} (f : Fin k → ℤ) → ΣF f ≡ sum f
  ΣF-sum {zero} f = refl
  ΣF-sum {suc k} f = cong (λ z → f fz + z) (ΣF-sum (λ a → f (fs a)))

  ΣF-swap : ∀ {k} (f : Fin k → ℤ) (a b : Fin k) → ΣF (λ x → f (transpose a b x)) ≡ ΣF f
  ΣF-swap {k} f a b = trans (ΣF-sum (λ x → f (transpose a b x))) (trans (sym (sum-permute {k} {k} f (Perm.transpose a b))) (sym (ΣF-sum f)))

  double-zero : ∀ a → a + a ≡ 0ℤ → a ≡ 0ℤ
  double-zero a e with ZP.i*j≡0⇒i≡0∨j≡0 (+ 2) {a} (trans (two a) e)
    where
    two : ∀ a → + 2 * a ≡ a + a
    two = solve-∀
  ... | inj₁ ()
  ... | inj₂ z = z


  1≢0 : 1ℚ ≢ 0ℚ
  1≢0 ()

  unit≢0 : ∀ {u} → u Q.* u ≡ 1ℚ → u ≢ 0ℚ
  unit≢0 {u} uu refl = 1≢0 (trans (sym uu) (QP.*-zeroˡ 0ℚ))

  v-unit : ∀ {u} (uu : u Q.* u ≡ 1ℚ) (nu : u ≢ 0ℚ) → v u nu ≡ 0ℤ
  v-unit {u} uu nu = double-zero (v u nu) (trans (sym (v-mul u u nu nu nuu)) (trans (v-cong uu nuu 1≢0) (v-one 1≢0)))
    where
    nuu : u Q.* u ≢ 0ℚ
    nuu e = 1≢0 (trans (sym uu) e)

  unit-nz : ∀ {u x} → u Q.* u ≡ 1ℚ → x ≢ 0ℚ → u Q.* x ≢ 0ℚ
  unit-nz {u} {x} uu nx = xy≢0 u x (unit≢0 uu) nx

  unit-v : ∀ {u x} (uu : u Q.* u ≡ 1ℚ) (nx : x ≢ 0ℚ) (nux : u Q.* x ≢ 0ℚ) → v (u Q.* x) nux ≡ v x nx
  unit-v {u} {x} uu nx nux = trans (v-mul u x (unit≢0 uu) nx nux) (trans (cong (λ z → z + v x nx) (v-unit uu (unit≢0 uu))) (ZP.+-identityˡ _))

  arith : ∀ a H b G tt x y → (a + H) + (b + G) - tt * (x + y) ≡ (a + b - tt * x) + (H + G - tt * y)
  arith = solve-∀

------------------------------------------------------------------------
-- Extension of a minor of S by the pivot.

module _ {m n : ℕ} (t : ℕ) (h : Fin (suc m) → ℤ) (g : Fin (suc n) → ℤ) (w : ℚ) (nw : w ≢ 0ℚ) (S : Matrix m n) where

  hS : Fin m → ℤ
  hS i = h (fs i)
  gS : Fin n → ℤ
  gS j = g (fs j)

  p : ℤ
  p = h fz + g fz - + t * v w nw

  B : Matrix (suc m) (suc n)
  B = blk w S

  pivot-det : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → B (cons I a) (cons J b)) ≡ w Q.* det (λ a b → S (I a) (J b))
  pivot-det I J = det-block (λ a b → B (cons I a) (cons J b)) (λ i → refl)

  pivot-extend : ∀ {k} (I : Fin k → Fin m) (J : Fin k → Fin n) (nz : det (λ a b → S (I a) (J b)) ≢ 0ℚ) →
    ∃ λ (nz′ : det (λ a b → B (cons I a) (cons J b)) ≢ 0ℚ) →
      score t h g B (cons I) (cons J) nz′ ≡ p + score t hS gS S I J nz
  pivot-extend I J nz = nz′ , trans (cong (λ z → ΣF (λ a → h (cons I a)) + ΣF (λ b → g (cons J b)) - + t * z) vv)
      (arith (h fz) (ΣF (λ a → hS (I a))) (g fz) (ΣF (λ b → gS (J b))) (+ t) (v w nw) (v (det (λ a b → S (I a) (J b))) nz))
    where
    nwd : w Q.* det (λ a b → S (I a) (J b)) ≢ 0ℚ
    nwd = xy≢0 w (det (λ a b → S (I a) (J b))) nw nz
    nz′ : det (λ a b → B (cons I a) (cons J b)) ≢ 0ℚ
    nz′ e = nwd (trans (sym (pivot-det I J)) e)
    vv : v (det (λ a b → B (cons I a) (cons J b))) nz′ ≡ v w nw + v (det (λ a b → S (I a) (J b))) nz
    vv = trans (v-cong (pivot-det I J) nz′ nwd) (v-mul w (det (λ a b → S (I a) (J b))) nw nz nwd)

  ----------------------------------------------------------------------
  -- Classification of the nonzero minors of blk.

  Outer : ∀ {k} (I : Fin (suc k) → Fin (suc m)) (J : Fin (suc k) → Fin (suc n)) → .(det (λ a b → B (I a) (J b)) ≢ 0ℚ) → Set
  Outer {k} I J nz = ∃ λ (I′ : Fin (suc k) → Fin m) → ∃ λ (J′ : Fin (suc k) → Fin n) →
    ∃ λ (nz′ : det (λ a b → S (I′ a) (J′ b)) ≢ 0ℚ) → score t h g B I J nz ≡ score t hS gS S I′ J′ nz′

  Pivot : ∀ {k} (I : Fin (suc k) → Fin (suc m)) (J : Fin (suc k) → Fin (suc n)) → .(det (λ a b → B (I a) (J b)) ≢ 0ℚ) → Set
  Pivot {k} I J nz = ∃ λ (I′ : Fin k → Fin m) → ∃ λ (J′ : Fin k → Fin n) →
    ∃ λ (nz′ : det (λ a b → S (I′ a) (J′ b)) ≢ 0ℚ) → score t h g B I J nz ≡ p + score t hS gS S I′ J′ nz′

  classify : ∀ {k} (I : Fin (suc k) → Fin (suc m)) (J : Fin (suc k) → Fin (suc n))
    (nz : det (λ a b → B (I a) (J b)) ≢ 0ℚ) → Outer I J nz ⊎ Pivot I J nz
  classify {k} I J nz = go (any? (λ a → I a ≟ fz)) (any? (λ b → J b ≟ fz))
    where
    M : Matrix (suc k) (suc k)
    M x y = B (I x) (J y)
    go : Dec (∃ λ a → I a ≡ fz) → Dec (∃ λ b → J b ≡ fz) → Outer I J nz ⊎ Pivot I J nz
    go (no noI) (yes (b , Jb)) = ⊥-elim (nz (trans (sym (det-transpose M)) (zero-row (M ᵀ) b colz)))
      where
      colz : ∀ a → (M ᵀ) b a ≡ 0ℚ
      colz a = trans (cong (B (I a)) Jb) (col0 w S (I a) (λ e → noI (a , e)))
    go (yes (a , Ia)) (no noJ) = ⊥-elim (nz (zero-row M a rowz))
      where
      rowz : ∀ b → M a b ≡ 0ℚ
      rowz b = trans (cong (λ x → B x (J b)) Ia) (row0 w S (J b) (λ e → noJ (b , e)))
    go (no noI) (no noJ) = inj₁ (I′ , J′ , nz′ , trans (cong (λ z → ΣF (λ a → h (I a)) + ΣF (λ b → g (J b)) - + t * z) (v-cong eq nz nz′))
                                        (cong₂ (λ x y → x + y - + t * v (det (λ a b → S (I′ a) (J′ b))) nz′)
                                          (ΣF-cong (λ a → cong h (sym (unfs-spec (I a) (ni a)))))
                                          (ΣF-cong (λ b → cong g (sym (unfs-spec (J b) (nj b)))))))
      where
      ni : ∀ a → I a ≢ fz
      ni a e = noI (a , e)
      nj : ∀ b → J b ≢ fz
      nj b e = noJ (b , e)
      I′ : Fin (suc k) → Fin m
      I′ a = unfs (I a) (ni a)
      J′ : Fin (suc k) → Fin n
      J′ b = unfs (J b) (nj b)
      eq : det (λ a b → B (I a) (J b)) ≡ det (λ a b → S (I′ a) (J′ b))
      eq = det-cong (λ a b → inner w S (I a) (J b) (ni a) (nj b))
      nz′ : det (λ a b → S (I′ a) (J′ b)) ≢ 0ℚ
      nz′ e = nz (trans eq e)
    go (yes (a , Ia)) (yes (b , Jb)) = inj₂ (I′ , J′ , nzS , final)
      where
      τa = transpose fz a
      τb = transpose fz b
      M1 : Matrix (suc k) (suc k)
      M1 x y = M (τa x) y
      M2 : Matrix (suc k) (suc k)
      M2 x y = M1 x (τb y)
      τa-inj : ∀ {x y} → τa x ≡ τa y → x ≡ y
      τa-inj = transpose-inj fz a
      τb-inj : ∀ {x y} → τb x ≡ τb y → x ≡ y
      τb-inj = transpose-inj fz b
      u1 = det (rowsAt τa)
      u2 = det (rowsAt τb)
      uu1 : u1 Q.* u1 ≡ 1ℚ
      uu1 = unit-square τa τa-inj
      uu2 : u2 Q.* u2 ≡ 1ℚ
      uu2 = unit-square τb τb-inj
      eq2 : det M2 ≡ u2 Q.* (u1 Q.* det M)
      eq2 = trans (cols-det τb M1) (cong (u2 Q.*_) (rows-det τa M))
      n1 : u1 Q.* det M ≢ 0ℚ
      n1 = unit-nz {u1} {det M} uu1 nz
      n2 : u2 Q.* (u1 Q.* det M) ≢ 0ℚ
      n2 = unit-nz {u2} {u1 Q.* det M} uu2 n1
      nM2 : det M2 ≢ 0ℚ
      nM2 e = n2 (trans (sym eq2) e)
      vM2 : v (det M2) nM2 ≡ v (det M) nz
      vM2 = trans (v-cong eq2 nM2 n2) (trans (unit-v {u2} {u1 Q.* det M} uu2 n1 n2) (unit-v {u1} {det M} uu1 nz n1))
      τa0 : τa fz ≡ a
      τa0 = transpose[i,j,i]≡j fz a
      τb0 : τb fz ≡ b
      τb0 = transpose[i,j,i]≡j fz b
      fs≢0 : ∀ {x : Fin k} → fs x ≢ fz
      fs≢0 ()
      ri : ∀ x → I (τa (fs x)) ≢ fz
      ri x e = nz (dup-rows M (τa (fs x)) a (λ e′ → fs≢0 (τa-inj (trans e′ (sym τa0))))
                 (λ l → cong (λ r → B r (J l)) (trans e (sym Ia))))
      cj : ∀ y → J (τb (fs y)) ≢ fz
      cj y e = nz (trans (sym (det-transpose M)) (dup-rows (M ᵀ) (τb (fs y)) b (λ e′ → fs≢0 (τb-inj (trans e′ (sym τb0))))
                 (λ l → cong (B (I l)) (trans e (sym Jb)))))
      I′ : Fin k → Fin m
      I′ x = unfs (I (τa (fs x))) (ri x)
      J′ : Fin k → Fin n
      J′ y = unfs (J (τb (fs y))) (cj y)
      top : M2 fz fz ≡ w
      top = cong₂ B (trans (cong I τa0) Ia) (trans (cong J τb0) Jb)
      below : ∀ x → M2 (fs x) fz ≡ 0ℚ
      below x = trans (cong (B (I (τa (fs x)))) (trans (cong J τb0) Jb)) (col0 w S (I (τa (fs x))) (ri x))
      lower : det (λ x y → M2 (fs x) (fs y)) ≡ det (λ x y → S (I′ x) (J′ y))
      lower = det-cong (λ x y → inner w S (I (τa (fs x))) (J (τb (fs y))) (ri x) (cj y))
      eqS : det M2 ≡ w Q.* det (λ x y → S (I′ x) (J′ y))
      eqS = trans (det-block M2 below) (cong₂ Q._*_ top lower)
      nwS : w Q.* det (λ x y → S (I′ x) (J′ y)) ≢ 0ℚ
      nwS e = nM2 (trans eqS e)
      nzS : det (λ x y → S (I′ x) (J′ y)) ≢ 0ℚ
      nzS e = nwS (trans (cong (w Q.*_) e) (QP.*-zeroʳ w))
      vS : v (det M) nz ≡ v w nw + v (det (λ x y → S (I′ x) (J′ y))) nzS
      vS = trans (sym vM2) (trans (v-cong eqS nM2 nwS) (v-mul w (det (λ x y → S (I′ x) (J′ y))) nw nzS nwS))
      hsum : ΣF (λ x → h (I x)) ≡ h fz + ΣF (λ x → hS (I′ x))
      hsum = trans (sym (ΣF-swap (λ x → h (I x)) fz a))
        (cong₂ _+_ (cong h (trans (cong I τa0) Ia)) (ΣF-cong (λ x → cong h (sym (unfs-spec (I (τa (fs x))) (ri x))))))
      gsum : ΣF (λ y → g (J y)) ≡ g fz + ΣF (λ y → gS (J′ y))
      gsum = trans (sym (ΣF-swap (λ y → g (J y)) fz b))
        (cong₂ _+_ (cong g (trans (cong J τb0) Jb)) (ΣF-cong (λ y → cong g (sym (unfs-spec (J (τb (fs y))) (cj y))))))
      final : score t h g B I J nz ≡ p + score t hS gS S I′ J′ nzS
      final = trans (cong₂ (λ x y → x - + t * y) (cong₂ _+_ hsum gsum) vS)
        (arith (h fz) (ΣF (λ x → hS (I′ x))) (g fz) (ΣF (λ y → gS (J′ y))) (+ t) (v w nw) (v (det (λ x y → S (I′ x) (J′ y))) nzS))

  ----------------------------------------------------------------------
  -- The Schur recurrence for the pivot block.

  -- `IsMax M hh gg k a`: a is attained by a nonzero k-minor of M and bounds every nonzero k-minor.
  IsMax : ∀ {r c} → Matrix r c → (Fin r → ℤ) → (Fin c → ℤ) → ℕ → ℤ → Set
  IsMax {r} {c} M hh gg k a =
    (∃ λ (I : Fin k → Fin r) → ∃ λ (J : Fin k → Fin c) → ∃ λ (nz : det (λ x y → M (I x) (J y)) ≢ 0ℚ) → score t hh gg M I J nz ≡ a)
    × (∀ (I : Fin k → Fin r) (J : Fin k → Fin c) (nz : det (λ x y → M (I x) (J y)) ≢ 0ℚ) → score t hh gg M I J nz ≤ a)

  block-max : ∀ {k a} → IsMax S hS gS k a →
    (∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) (nz : det (λ x y → S (I x) (J y)) ≢ 0ℚ) → score t hS gS S I J nz ≤ p + a) →
    IsMax B h g (suc k) (p + a)
  block-max {k} {a} ((I , J , nz , e) , up) next = attain , bound
    where
    attain : ∃ λ (I″ : Fin (suc k) → Fin (suc m)) → ∃ λ (J″ : Fin (suc k) → Fin (suc n)) →
      ∃ λ (nz″ : det (λ x y → B (I″ x) (J″ y)) ≢ 0ℚ) → score t h g B I″ J″ nz″ ≡ p + a
    attain = cons I , cons J , proj₁ pe , trans (proj₂ pe) (cong (λ z → p + z) e)
      where
      pe : ∃ λ (nz′ : det (λ x y → B (cons I x) (cons J y)) ≢ 0ℚ) → score t h g B (cons I) (cons J) nz′ ≡ p + score t hS gS S I J nz
      pe = pivot-extend I J nz
    bound : ∀ (I″ : Fin (suc k) → Fin (suc m)) (J″ : Fin (suc k) → Fin (suc n)) (nz″ : det (λ x y → B (I″ x) (J″ y)) ≢ 0ℚ) →
      score t h g B I″ J″ nz″ ≤ p + a
    bound I″ J″ nz″ with classify I″ J″ nz″
    ... | inj₁ (I′ , J′ , nz′ , e′) = subst (_≤ p + a) (sym e′) (next I′ J′ nz′)
    ... | inj₂ (I′ , J′ , nz′ , e′) = subst (_≤ p + a) (sym e′) (ZP.+-monoʳ-≤ p (up I′ J′ nz′))
