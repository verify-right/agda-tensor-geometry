{-# OPTIONS --safe --without-K #-}
-- Rank defects of block-diagonal matrices add.
--
--   bdiag P Q = [[P, 0], [0, Q]]            (P : m × n, Q : p × q; any shapes)
--   defect-bdiag  Defect r A A′ → Defect s B B′ → Defect (r + s) (bdiag A B) (bdiag A′ B′)
--
-- Proof.  bdiag P Q · bdiag P′ Q′ ≋ bdiag (P·P′) (Q·Q′), and bdiag is additive
-- on entrywise differences.  Hence from A − A′ = X·Y and B − B′ = X′·Y′,
--   bdiag A B − bdiag A′ B′ = bdiag (X·Y) (X′·Y′) = bdiag X X′ · bdiag Y Y′,
-- a factorisation through r + s columns.
-- This generalises `Matrix.BlockDiagonal.bd` (square blocks) to rectangular blocks.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)

module Matrix.RankDefect.BlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (_≈_; _-_; 0#; semiring; ring; refl; sym; trans; +-cong; +-identityʳ; +-identityˡ; zeroʳ; -‿cong;
  -‿inverseʳ)
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.RankDefect.Core R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (_,_)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-zeroʳ : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-zeroʳ X i j = +-identityʳ _

  ⊞-zeroˡ : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-zeroˡ X i j = +-identityˡ _

bdiag : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
bdiag {m} {n} {p} {q} P Q = vcat (hcat P (Zm {m} {q})) (hcat (Zm {p} {n}) Q)

bdiag-vcat : ∀ {m n p q k} (P : Matrix m n) (Q : Matrix p q) (X : Matrix n k) (Y : Matrix q k) →
  (bdiag P Q · vcat X Y) ≋ vcat (P · X) (Q · Y)
bdiag-vcat {m} {n} {p} {q} {k} P Q X Y =
  ≋-trans (vcat-· (hcat P (Zm {m} {q})) (hcat (Zm {p} {n}) Q) (vcat X Y)) (vcat-cong top bottom)
  where
  top : (hcat P (Zm {m} {q}) · vcat X Y) ≋ (P · X)
  top = ≋-trans (hcat-vcat P Zm X Y) (≋-trans (⊞-cong {A = P · X} {A′ = P · X} ≋-refl (zero-· Y)) (⊞-zeroʳ _))
  bottom : (hcat (Zm {p} {n}) Q · vcat X Y) ≋ (Q · Y)
  bottom = ≋-trans (hcat-vcat Zm Q X Y) (≋-trans (⊞-cong {B = Q · Y} {B′ = Q · Y} (zero-· X) ≋-refl) (⊞-zeroˡ _))

-- Block-diagonal matrices multiply blockwise.
bdiag-· : ∀ {m n p q a b} (P′ : Matrix m n) (P : Matrix n a) (Q′ : Matrix p q) (Q : Matrix q b) →
  (bdiag P′ Q′ · bdiag P Q) ≋ bdiag (P′ · P) (Q′ · Q)
bdiag-· {m} {n} {p} {q} {a} {b} P′ P Q′ Q =
  ≋-trans (bdiag-vcat P′ Q′ (hcat P (Zm {n} {b})) (hcat (Zm {q} {a}) Q)) (vcat-cong top bottom)
  where
  top : (P′ · hcat P (Zm {n} {b})) ≋ hcat (P′ · P) (Zm {m} {b})
  top = ≋-trans (·-hcat P′ P Zm) (hcat-cong {A = P′ · P} {A′ = P′ · P} ≋-refl (zr P′))
  bottom : (Q′ · hcat (Zm {q} {a}) Q) ≋ hcat (Zm {p} {a}) (Q′ · Q)
  bottom = ≋-trans (·-hcat Q′ Zm Q) (hcat-cong {B = Q′ · Q} {B′ = Q′ · Q} (zr Q′) ≋-refl)

-- Additivity of bdiag on entrywise differences.
bdiag-⊟ : ∀ {m n p q} (A A′ : Matrix m n) (B B′ : Matrix p q) →
  (bdiag (A ⊟ A′) (B ⊟ B′)) ≋ (bdiag A B ⊟ bdiag A′ B′)
bdiag-⊟ {m} {n} {p} {q} A A′ B B′ i j =
  fin-cases m p (λ i → bdiag (A ⊟ A′) (B ⊟ B′) i j ≈ (bdiag A B ⊟ bdiag A′ B′) i j)
    (λ a → fin-cases n q (λ j → bdiag (A ⊟ A′) (B ⊟ B′) (a ↑ˡ p) j ≈ (bdiag A B ⊟ bdiag A′ B′) (a ↑ˡ p) j)
      (λ b → LL a b) (λ y → LR a y) j)
    (λ x → fin-cases n q (λ j → bdiag (A ⊟ A′) (B ⊟ B′) (m ↑ʳ x) j ≈ (bdiag A B ⊟ bdiag A′ B′) (m ↑ʳ x) j)
      (λ b → RL x b) (λ y → RR x y) j) i
  where
  zz : (0# - 0#) ≈ 0#
  zz = -‿inverseʳ 0#
  LL : ∀ a b → bdiag (A ⊟ A′) (B ⊟ B′) (a ↑ˡ p) (b ↑ˡ q) ≈ (bdiag A B ⊟ bdiag A′ B′) (a ↑ˡ p) (b ↑ˡ q)
  LL a b rewrite vcat-↑ˡ (hcat (A ⊟ A′) (Zm {m} {q})) (hcat (Zm {p} {n}) (B ⊟ B′)) a (b ↑ˡ q)
               | hcat-↑ˡ (A ⊟ A′) (Zm {m} {q}) a b
               | vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) a (b ↑ˡ q)
               | hcat-↑ˡ A (Zm {m} {q}) a b
               | vcat-↑ˡ (hcat A′ (Zm {m} {q})) (hcat (Zm {p} {n}) B′) a (b ↑ˡ q)
               | hcat-↑ˡ A′ (Zm {m} {q}) a b = refl
  LR : ∀ a y → bdiag (A ⊟ A′) (B ⊟ B′) (a ↑ˡ p) (n ↑ʳ y) ≈ (bdiag A B ⊟ bdiag A′ B′) (a ↑ˡ p) (n ↑ʳ y)
  LR a y rewrite vcat-↑ˡ (hcat (A ⊟ A′) (Zm {m} {q})) (hcat (Zm {p} {n}) (B ⊟ B′)) a (n ↑ʳ y)
               | hcat-↑ʳ (A ⊟ A′) (Zm {m} {q}) a y
               | vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) a (n ↑ʳ y)
               | hcat-↑ʳ A (Zm {m} {q}) a y
               | vcat-↑ˡ (hcat A′ (Zm {m} {q})) (hcat (Zm {p} {n}) B′) a (n ↑ʳ y)
               | hcat-↑ʳ A′ (Zm {m} {q}) a y = sym zz
  RL : ∀ x b → bdiag (A ⊟ A′) (B ⊟ B′) (m ↑ʳ x) (b ↑ˡ q) ≈ (bdiag A B ⊟ bdiag A′ B′) (m ↑ʳ x) (b ↑ˡ q)
  RL x b rewrite vcat-↑ʳ (hcat (A ⊟ A′) (Zm {m} {q})) (hcat (Zm {p} {n}) (B ⊟ B′)) x (b ↑ˡ q)
               | hcat-↑ˡ (Zm {p} {n}) (B ⊟ B′) x b
               | vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) x (b ↑ˡ q)
               | hcat-↑ˡ (Zm {p} {n}) B x b
               | vcat-↑ʳ (hcat A′ (Zm {m} {q})) (hcat (Zm {p} {n}) B′) x (b ↑ˡ q)
               | hcat-↑ˡ (Zm {p} {n}) B′ x b = sym zz
  RR : ∀ x y → bdiag (A ⊟ A′) (B ⊟ B′) (m ↑ʳ x) (n ↑ʳ y) ≈ (bdiag A B ⊟ bdiag A′ B′) (m ↑ʳ x) (n ↑ʳ y)
  RR x y rewrite vcat-↑ʳ (hcat (A ⊟ A′) (Zm {m} {q})) (hcat (Zm {p} {n}) (B ⊟ B′)) x (n ↑ʳ y)
               | hcat-↑ʳ (Zm {p} {n}) (B ⊟ B′) x y
               | vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) x (n ↑ʳ y)
               | hcat-↑ʳ (Zm {p} {n}) B x y
               | vcat-↑ʳ (hcat A′ (Zm {m} {q})) (hcat (Zm {p} {n}) B′) x (n ↑ʳ y)
               | hcat-↑ʳ (Zm {p} {n}) B′ x y = refl

defect-bdiag : ∀ {m n p q r s} {A A′ : Matrix m n} {B B′ : Matrix p q}
             → Defect r A A′ → Defect s B B′ → Defect (r ℕ.+ s) (bdiag A B) (bdiag A′ B′)
defect-bdiag {A = A} {A′} {B} {B′} (X , Y , e) (X′ , Y′ , e′) =
  bdiag X X′ , bdiag Y Y′ ,
  ≋-trans (≋-sym (bdiag-⊟ A A′ B B′))
    (≋-trans (bdiag-cong e e′) (≋-sym (bdiag-· X Y X′ Y′)))
  where
  bdiag-cong : ∀ {m n p q} {P P′ : Matrix m n} {Q Q′ : Matrix p q} → P ≋ P′ → Q ≋ Q′ → bdiag P Q ≋ bdiag P′ Q′
  bdiag-cong {m} {n} {p} {q} e f = vcat-cong (hcat-cong e (≋-refl {A = Zm {m} {q}})) (hcat-cong (≋-refl {A = Zm {p} {n}}) f)
