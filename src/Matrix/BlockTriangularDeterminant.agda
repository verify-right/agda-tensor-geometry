{-# OPTIONS --safe --without-K #-}
-- The determinant of a block-upper-triangular matrix over a commutative ring.
--
--     det [P C; 0 S] = det P · det S                                              (`det-ut`)
--
-- for P : k × k, C : k × n, S : n × n. Proof: the factorisation
--     [P C; 0 S] = [I C; 0 S] · [P 0; 0 I]
-- reduces the claim, by multiplicativity of det, to two one-sided cases.
--   * `det-ut-I`: det [I C; 0 S] = det S, by induction on the size of the identity block. Its first column is the
--     unit vector e₀, so `Matrix.Determinant.Block.det-block` strips one row and column, and the minor has the same
--     shape with C losing its first row.
--   * det [P 0; 0 I] = det P is `Matrix.DeterminantBlockDiagonal.det-bd-right`.
-- This generalises `det-block` (the case k = 1) and `det-bd` (the case C = 0).
-- References: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4; R. Horn and C. Johnson, Matrix Analysis,
--   2nd ed., §0.8.5; Mathlib `Matrix.det_fromBlocks_zero₂₁` (the same statement, proved there by permutation sums).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.BlockTriangularDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-trans; ·-identityˡ; ·-identityʳ; sum-cong-≋; sum-zero)
open import Matrix.BlockCat semiring using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; vcat-·; ·-hcat; hcat-vcat; vcat-cong; hcat-cong; hcat-⊞)
open import Matrix.BlockDiagonal R using (bd)
open import Freyd.RingBridge R using (zero-·)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Matrix.Determinant R using (det; det-cong; det-mul)
open import Matrix.Determinant.Block R using (det-block)
open import Matrix.DeterminantBlockDiagonal R using (det-bd-right)

-- The zero block and its absorbing laws.
Zm : ∀ {m n} → Matrix m n
Zm _ _ = 0#

zl : ∀ {m k n} (X : Matrix k n) → (Zm {m} {k} · X) ≋ Zm
zl = zero-·

zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

-- [P C; 0 S]
ut : ∀ {k n} → Matrix k k → Matrix k n → Matrix n n → Matrix (k ℕ.+ n) (k ℕ.+ n)
ut {k} {n} P C S = vcat (hcat P C) (hcat (Zm {n} {k}) S)

ut-ll : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) a b → ut P C S (a ↑ˡ n) (b ↑ˡ n) P.≡ P a b
ut-ll {k} {n} P C S a b = P.trans (vcat-↑ˡ (hcat P C) (hcat (Zm {n} {k}) S) a (b ↑ˡ n)) (hcat-↑ˡ P C a b)

ut-lr : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) a y → ut P C S (a ↑ˡ n) (k ↑ʳ y) P.≡ C a y
ut-lr {k} {n} P C S a y = P.trans (vcat-↑ˡ (hcat P C) (hcat (Zm {n} {k}) S) a (k ↑ʳ y)) (hcat-↑ʳ P C a y)

ut-rl : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) x b → ut P C S (k ↑ʳ x) (b ↑ˡ n) P.≡ 0#
ut-rl {k} {n} P C S x b = P.trans (vcat-↑ʳ (hcat P C) (hcat (Zm {n} {k}) S) x (b ↑ˡ n)) (hcat-↑ˡ (Zm {n} {k}) S x b)

ut-rr : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) x y → ut P C S (k ↑ʳ x) (k ↑ʳ y) P.≡ S x y
ut-rr {k} {n} P C S x y = P.trans (vcat-↑ʳ (hcat P C) (hcat (Zm {n} {k}) S) x (k ↑ʳ y)) (hcat-↑ʳ (Zm {n} {k}) S x y)

-- det [I C; 0 S] = det S, by induction on the size of the identity block.
det-ut-I : ∀ k {n} (C : Matrix k n) (S : Matrix n n) → det (ut (I {k}) C S) ≈ det S
det-ut-I zero {n} C S = det-cong {M = ut (I {0}) C S} {N = S} (λ i j → refl)
det-ut-I (suc k) {n} C S = begin
  det M                              ≈⟨ det-block M below ⟩
  M Fin.zero Fin.zero * det minor    ≈⟨ *-identityˡ _ ⟩
  det minor                          ≈⟨ det-cong minor-is-ut ⟩
  det (ut (I {k}) C′ S)              ≈⟨ det-ut-I k C′ S ⟩
  det S                              ∎
  where
  M : Matrix (suc (k ℕ.+ n)) (suc (k ℕ.+ n))
  M = ut (I {suc k}) C S

  C′ : Matrix k n
  C′ i j = C (Fin.suc i) j

  minor : Matrix (k ℕ.+ n) (k ℕ.+ n)
  minor i j = M (Fin.suc i) (Fin.suc j)

  below : ∀ i → M (Fin.suc i) Fin.zero ≈ 0#
  below = fin-cases k n _
    (λ a → reflexive (ut-ll (I {suc k}) C S (Fin.suc a) Fin.zero))
    (λ y → reflexive (ut-rl (I {suc k}) C S y Fin.zero))

  minor-is-ut : minor ≋ ut (I {k}) C′ S
  minor-is-ut = fin-cases k n _
    (λ a → fin-cases k n _
      (λ b → reflexive (P.trans (ut-ll (I {suc k}) C S (Fin.suc a) (Fin.suc b)) (P.sym (ut-ll (I {k}) C′ S a b))))
      (λ y → reflexive (P.trans (ut-lr (I {suc k}) C S (Fin.suc a) y) (P.sym (ut-lr (I {k}) C′ S a y)))))
    (λ x → fin-cases k n _
      (λ b → reflexive (P.trans (ut-rl (I {suc k}) C S x (Fin.suc b)) (P.sym (ut-rl (I {k}) C′ S x b))))
      (λ y → reflexive (P.trans (ut-rr (I {suc k}) C S x y) (P.sym (ut-rr (I {k}) C′ S x y)))))

-- A block row times a block-diagonal matrix.
hcat-bd : ∀ {r k m} (A : Matrix r k) (B : Matrix r m) (P : Matrix k k) (Q : Matrix m m) →
  (hcat A B · bd P Q) ≋ hcat (A · P) (B · Q)
hcat-bd {r} {k} {m} A B P Q =
  ≋-trans (hcat-vcat A B (hcat P Zm) (hcat Zm Q))
  (≋-trans (⊞-cong (·-hcat A P Zm) (·-hcat B Zm Q))
  (≋-trans (hcat-⊞ (A · P) (B · Zm) (A · Zm) (B · Q))
           (hcat-cong (⊞-zeroʳ′) (⊞-zeroˡ′))))
  where
  ⊞-zeroʳ′ : ((A · P) ⊞ (B · Zm {m} {k})) ≋ (A · P)
  ⊞-zeroʳ′ i j = trans (+-cong refl (zr B i j)) (+-identityʳ _)
  ⊞-zeroˡ′ : ((A · Zm {k} {m}) ⊞ (B · Q)) ≋ (B · Q)
  ⊞-zeroˡ′ i j = trans (+-cong (zr A i j) refl) (+-identityˡ _)

-- [P C; 0 S] = [I C; 0 S] · [P 0; 0 I]
ut-factor : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) →
  ut P C S ≋ (ut (I {k}) C S · bd P (I {n}))
ut-factor {k} {n} P C S = ≋-trans (vcat-cong top bottom) (≋-sym′ (vcat-· (hcat I C) (hcat (Zm {n} {k}) S) (bd P I)))
  where
  ≋-sym′ : ∀ {a b} {X Y : Matrix a b} → X ≋ Y → Y ≋ X
  ≋-sym′ e i j = sym (e i j)
  top : hcat P C ≋ (hcat (I {k}) C · bd P (I {n}))
  top = ≋-sym′ (≋-trans (hcat-bd I C P I) (hcat-cong (·-identityˡ P) (·-identityʳ C)))
  bottom : hcat (Zm {n} {k}) S ≋ (hcat (Zm {n} {k}) S · bd P (I {n}))
  bottom = ≋-sym′ (≋-trans (hcat-bd Zm S P I) (hcat-cong (zl P) (·-identityʳ S)))

-- The determinant of a block-upper-triangular matrix.
det-ut : ∀ {k n} (P : Matrix k k) (C : Matrix k n) (S : Matrix n n) → det (ut P C S) ≈ det P * det S
det-ut {k} {n} P C S = begin
  det (ut P C S)                              ≈⟨ det-cong (ut-factor P C S) ⟩
  det (ut (I {k}) C S · bd P (I {n}))         ≈⟨ det-mul (ut (I {k}) C S) (bd P (I {n})) ⟩
  det (ut (I {k}) C S) * det (bd P (I {n}))   ≈⟨ *-cong (det-ut-I k C S) (det-bd-right P n) ⟩
  det S * det P                               ≈⟨ *-comm _ _ ⟩
  det P * det S                               ∎
