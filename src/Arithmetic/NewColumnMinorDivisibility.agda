{-# OPTIONS --safe --without-K #-}
-- Appending a column to an integer matrix: divisibility of the larger minors.
--
-- Let A be an m × n integer matrix and `ext A c` the m × (n+1) matrix with new first column c.
-- Let h be an integer such that h divides every r × r minor of A and every (r+1) × (r+1) minor of A
-- is 0. Then h divides every (r+1) × (r+1) minor of `ext A c`   (`new-column-divides`).
-- Proof. A minor with rows i and columns j is the determinant of the vector of its columns.
-- If no column of j is the new one it is a minor of A, hence 0. If two columns are new, the vector
-- has a repeated entry and the determinant vanishes (`Arithmetic.AlternatingPosition`). If exactly one
-- is new, move it to the front up to sign and expand along it (Laplace expansion along the first
-- row, `Matrix.LaplaceFirstRow.det-first-row`, for the transpose): every cofactor is an r × r minor of A.
-- `prefix-divisor`: if the Smith certificates of A and `ext A c` have pivot counts r and r+1, then the
-- determinantal divisor d_r(A) divides d_{r+1}(ext A c), by `Certificate.greatest`.
-- Source: Laplace expansion, S. Lang, Algebra, Chapter XIII, Prop. 4.16; the divisibility step is the
-- one used for nested determinantal divisors (Smith normal form of prefix column matrices).
module Arithmetic.NewColumnMinorDivisibility where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; punchIn; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?; _≟_)
open import Data.Vec.Base using (Vec; _∷_; tabulate; lookup; removeAt; insertAt)
open import Data.Vec.Properties using (insertAt-removeAt; insertAt-punchIn; lookup∘tabulate; tabulate∘lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣n⇒∣m*n)
open import Data.Product.Base using (_,_; Σ; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; D; D-alternating; det-cong; Row)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Matrix.LaplaceFirstRow ZP.+-*-commutativeRing using (det-first-row; minor; ep)
open import Algebra.Alternating ZP.+-*-commutativeRing using (Alternating)
import Data.Nat.Properties as NP
open import Integer.Smith using (∣-sum; Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.AlternatingPosition using (repeat-zero′; divides-move)

-- The matrix with new first column c.
ext : ∀ {m n} → Matrix m n → (Fin m → ℤ) → Matrix m (suc n)
ext A c a fz = c a
ext A c a (fs b) = A a b

old : ∀ {n} (y : Fin (suc n)) → y ≢ fz → Fin n
old fz nz = ⊥-elim (nz refl)
old (fs y) _ = y

ext-old : ∀ {m n} (A : Matrix m n) c (y : Fin (suc n)) (nz : y ≢ fz) a → ext A c a y ≡ A a (old y nz)
ext-old A c fz nz a = ⊥-elim (nz refl)
ext-old A c (fs y) nz a = refl

zero-∣ : ∀ h {x} → x ≡ + 0 → h ∣ x
zero-∣ h refl = divides (+ 0) (sym (ZP.*-zeroˡ h))

module _ {m n r : ℕ} (h : ℤ) (A : Matrix m n) (c : Fin m → ℤ)
  (H1 : ∀ (i : Fin r → Fin m) (j : Fin r → Fin n) → h ∣ det (λ a b → A (i a) (j b)))
  (H2 : ∀ (i : Fin (suc r) → Fin m) (j : Fin (suc r) → Fin n) → det (λ a b → A (i a) (j b)) ≡ + 0)
  (i : Fin (suc r) → Fin m) (j : Fin (suc r) → Fin (suc n)) where

  private
    M : Matrix (suc r) (suc r)
    M a b = ext A c (i a) (j b)

    colAt : Fin (suc n) → Row (suc r)
    colAt y a = ext A c (i a) y

    rs : Vec (Row (suc r)) (suc r)
    rs = tabulate (λ b → colAt (j b))

    lrs : ∀ b → lookup rs b ≡ colAt (j b)
    lrs b = lookup∘tabulate (λ b → colAt (j b)) b

    det-rows : D rs ≡ det M
    det-rows = det-transpose M

    -- no new column: a minor of A
    none-case : (∀ b → j b ≢ fz) → h ∣ det M
    none-case nz = zero-∣ h (trans (det-cong (λ a b → ext-old A c (j b) (nz b) (i a)))
                               (H2 i (λ b → old (j b) (nz b))))

    -- a new column at position p
    found-case : ∀ p → j p ≡ fz → h ∣ D rs
    found-case p jp = go (any? (λ q → j (punchIn p q) ≟ fz))
      where
        u : Row (suc r)
        u = lookup rs p
        ws : Vec (Row (suc r)) r
        ws = removeAt rs p
        eqrs : insertAt ws p u ≡ rs
        eqrs = insertAt-removeAt rs p
        lws : ∀ x → lookup ws x ≡ lookup rs (punchIn p x)
        lws x = trans (sym (insertAt-punchIn ws p u x)) (cong (λ v → lookup v (punchIn p x)) eqrs)

        Q : Matrix (suc r) (suc r)
        Q = lookup (u ∷ ws)

        Q0 : ∀ a → Q fz a ≡ lookup rs p a
        Q0 a = refl

        Qs : ∀ x y → Q (fs x) y ≡ lookup rs (punchIn p x) y
        Qs x y = cong (λ v → v y) (lws x)

        -- cofactor of Q is an r-minor of A (transposed)
        cof : ∀ (nz : ∀ x → j (punchIn p x) ≢ fz) (a : Fin (suc r)) → h ∣ det (minor a Q)
        cof nz a = subst (h ∣_) (sym (trans (det-cong {M = minor a Q} {N = λ x y → N y x} cc) (det-transpose N))) (H1 (λ x → i (punchIn a x)) (λ y → old (j (punchIn p y)) (nz y)))
          where
            N : Matrix r r
            N y x = A (i (punchIn a y)) (old (j (punchIn p x)) (nz x))
            cc : ∀ x y → minor a Q x y ≡ N y x
            cc x y = trans (Qs x (punchIn a y)) (trans (cong (λ v → v (punchIn a y)) (lrs (punchIn p x))) (ext-old A c (j (punchIn p x)) (nz x) (i (punchIn a y))))

        DQ : (∀ x → j (punchIn p x) ≢ fz) → h ∣ D (u ∷ ws)
        DQ nz = subst (h ∣_) (sym (trans (cong D (sym (tabulate∘lookup (u ∷ ws)))) (det-first-row Q)))
                  (∣-sum h _ (λ a → ∣n⇒∣m*n (ep (toℕ a)) (∣n⇒∣m*n (Q fz a) (cof nz a))))

        go : Dec (∃ λ q → j (punchIn p q) ≡ fz) → h ∣ D rs
        go (yes (q , jq)) = zero-∣ h (trans (sym (cong D eqrs)) (trans (cong (λ v → D (insertAt ws p v)) uq) (repeat-zero′ (D-alternating (suc r)) ws q p)))
          where uq : u ≡ lookup ws q
                uq = trans (lrs p) (trans (cong colAt jp) (trans (sym (cong colAt jq)) (sym (trans (lws q) (lrs (punchIn p q))))))
        go (no nq) = subst (h ∣_) eqD (divides-move (D-alternating (suc r)) u ws p (DQ (λ x e → nq (x , e))))
          where eqD = cong D eqrs

  new-column-divides : h ∣ det M
  new-column-divides = subst (h ∣_) det-rows (case (any? (λ b → j b ≟ fz)))
    where
      case : Dec (∃ λ b → j b ≡ fz) → h ∣ D rs
      case (yes (p , e)) = found-case p e
      case (no n) = subst (h ∣_) (sym det-rows) (none-case (λ b e → n (b , e)))

module _ {m n} {A : Matrix m n} (c : Fin m → ℤ) (s : Result A) (s′ : Result (ext A c)) where
  private
    module C = Certificate s
    module C′ = Certificate s′

  -- Determinantal divisors of successive column prefixes are nested.
  prefix-divisor : C′.r ≡ suc C.r → + C.d ∣ + C′.d
  prefix-divisor e = C′.greatest (+ C.d) (λ i j → subst (λ k → ∀ (i : Fin k → Fin m) (j : Fin k → Fin (suc n)) →
      + C.d ∣ det (λ a b → ext A c (i a) (j b))) (sym e)
        (λ i′ j′ → new-column-divides (+ C.d) A c C.minor
          (C.larger-zero (NP.n<1+n C.r)) i′ j′) i j)
