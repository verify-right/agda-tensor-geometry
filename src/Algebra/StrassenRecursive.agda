{-# OPTIONS --safe --without-K #-}
-- Recursive Strassen multiplication of 2^k × 2^k matrices over a commutative ring, with correctness.
--
-- Matrices have size `sz k`, where `sz 0 = 1` and `sz (suc k) = sz k + sz k` (so `sz k = 2^k`, definitionally
-- in the recursion). `S (suc k)` splits both arguments into 2×2 blocks (`Matrix.BlockSplit`), forms the seven
-- Strassen products with `S k` as block multiplication, and joins the four output blocks; `S 0` is the scalar product.
-- Correctness `S k A B ≋ A · B` is by induction: the recursive products equal the block products
-- (induction hypothesis), the scheme equals the block product over the ring `Mat n` of square matrices
-- (`Algebra.StrassenCorrect.strassen-correct`, valid in noncommutative rings), and `join` is multiplicative
-- (`Matrix.BlockSplit.join-⊡`). Equalities are pointwise; no commutativity of matrices and no extensionality.
-- Source of the scheme: V. Strassen, "Gaussian elimination is not optimal", Numer. Math. 13 (1969), 354–356.
open import Algebra.Bundles using (CommutativeRing; Ring)
module Algebra.StrassenRecursive {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R using (semiring)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-trans; ·-cong)
open import Matrix.BlockSplit semiring using (Blocks; blocks; _⊡_; split; join; join-⊡; join-cong; join-split; ≃-trans; eqb)
  renaming (_≃_ to _≃ᵇ_)
import Matrix.SquareRing R as SR

sz : ℕ → ℕ
sz zero = 1
sz (suc k) = sz k +ₙ sz k

-- The scheme of `Algebra.StrassenCorrect`, with the block product `m` as parameter.
module Step (n : ℕ) where
  Mat = SR.Mat n
  open Ring Mat using (_+_; _-_; +-cong; -‿cong; _≈_) renaming (Carrier to M)
  open import Algebra.StrassenCorrect Mat using (M2; mat; strassen; strassen-correct; standard)
    renaming (_≋_ to _≋₂_)
  open M2
  open Blocks

  strassenBy : (M → M → M) → M2 → M2 → M2
  strassenBy m x y = mat (m₁ + m₄ - m₅ + m₇) (m₃ + m₅) (m₂ + m₄) (m₁ - m₂ + m₃ + m₆)
    where
    m₁ = m (a x + d x) (a y + d y)
    m₂ = m (c x + d x) (a y)
    m₃ = m (a x) (b y - d y)
    m₄ = m (d x) (c y - a y)
    m₅ = m (a x + b x) (d y)
    m₆ = m (c x - a x) (a y + b y)
    m₇ = m (b x - d x) (c y + d y)

  strassenBy-cong : ∀ (m : M → M → M) → (∀ P Q → m P Q ≈ (P · Q)) → ∀ x y → strassenBy m x y ≋₂ strassen x y
  strassenBy-cong m h x y = record
    { a≈ = +-cong (-cong₂ (+-cong h₁ h₄) h₅) h₇
    ; b≈ = +-cong h₃ h₅
    ; c≈ = +-cong h₂ h₄
    ; d≈ = +-cong (+-cong (+-cong h₁ (-‿cong h₂)) h₃) h₆ }
    where
    h₁ = h _ _
    h₂ = h _ _
    h₃ = h _ _
    h₄ = h _ _
    h₅ = h _ _
    h₆ = h _ _
    h₇ = h _ _
    -cong₂ : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → (p - q) ≈ (p′ - q′)
    -cong₂ e f = +-cong e (-‿cong f)

  fromBlocks : Blocks n → M2
  fromBlocks X = mat (tl X) (tr X) (bl X) (br X)

  toBlocks : M2 → Blocks n
  toBlocks z = blocks (a z) (b z) (c z) (d z)

  -- the scheme over block matrices computes the block product
  toBlocks-cong : ∀ {z w} → z ≋₂ w → toBlocks z ≃ᵇ toBlocks w
  toBlocks-cong e = eqb (_≋₂_.a≈ e) (_≋₂_.b≈ e) (_≋₂_.c≈ e) (_≋₂_.d≈ e)

  strassen-⊡ : ∀ X Y → toBlocks (strassen (fromBlocks X) (fromBlocks Y)) ≃ᵇ (X ⊡ Y)
  strassen-⊡ X Y = eqb (_≋₂_.a≈ e) (_≋₂_.b≈ e) (_≋₂_.c≈ e) (_≋₂_.d≈ e)
    where e = strassen-correct (fromBlocks X) (fromBlocks Y)

open Step using (strassenBy; strassenBy-cong; fromBlocks; toBlocks; strassen-⊡; toBlocks-cong)

-- Recursive Strassen product.
S : ∀ k → Matrix (sz k) (sz k) → Matrix (sz k) (sz k) → Matrix (sz k) (sz k)
S zero A B = A · B
S (suc k) A B = join (toBlocks (sz k) (strassenBy (sz k) (S k) (fromBlocks (sz k) (split (sz k) A)) (fromBlocks (sz k) (split (sz k) B))))

S-correct : ∀ k A B → S k A B ≋ (A · B)
S-correct zero A B = λ i j → CommutativeRing.refl R
S-correct (suc k) A B = ≋-trans (join-cong step) (join-⊡-split)
  where
  n = sz k
  X = split n A
  Y = split n B
  step = ≃-trans (toBlocks-cong n (strassenBy-cong n (S k) (S-correct k) (fromBlocks n X) (fromBlocks n Y))) (strassen-⊡ n X Y)
  join-⊡-split = ≋-trans (join-⊡ X Y) (·-cong (join-split n A) (join-split n B))
