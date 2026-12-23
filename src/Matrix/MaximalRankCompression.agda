{-# OPTIONS --safe --without-K #-}
-- Compression of a space of matrices of bounded rank: the block-normalization step and the 𝔽₂ obstruction.
--
-- Setting. A = diag(I_r, 0) is a matrix of rank r in a linear space of matrices of rank ≤ r. If B is in the space and
-- every (r+1)-minor of A + tB vanishes for all t, the lower-right block B₂₂ of B is zero (Flanders/Meshulam-type
-- compression; the first-order coefficient of the bordered minor Δ_ij(t) is B_ij). Then, writing
--     B = [[B₁₁, B₁₂], [B₂₁, 0]],
-- B is a sum of two matrices of rank ≤ r (`blocks`):
--     [[X₁₁, X₁₂], [X₂₁, 0]] = [I; 0]·[X₁₁ X₁₂] + [0; X₂₁]·[I 0],
-- i.e. a factorization of inner size 2r with empty sparse part, in the sense of `Matrix.SparseFactor`.
-- `two-sided` undoes the normal form A = P·diag(I_r,0)·Q.
--
-- Proved here: `blocks`, `two-sided`, and the regression example `F2.evaluate-fails` showing that "vanishing of all
-- minors at every point of K" does not imply the polynomial identity when |K| < r+2 (over 𝔽₂ the space
-- {diag(a, b, a+b)} has all matrices singular, with A = diag(1,1,0) of rank 2 = r and B = diag(1,0,1) ∈ the space has
-- B₃₃ ≠ 0). `Z.evaluate-r1` is the evaluation step for r = 1 over ℤ with nodes 1 and 2.
-- The bordered-coefficient lemma and the evaluation step for general r over a field with at least r+2 nodes are in
-- `Matrix.BorderedMinor` and `Matrix.MaximalRankCompressionField`.
-- Reference: H. Flanders, On spaces of linear transformations with bounded rank, J. London Math. Soc. 37 (1962) 10–16.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.MaximalRankCompression {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
import Relation.Binary.PropositionalEquality as P
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∉_)
open import Data.Product.Base using (_,_)
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat; ·-hcat; vcat-·; vcat-cong; hcat-cong; fin-cases; vcat-↑ˡ; vcat-↑ʳ)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.SparseFactor R
open import Relation.Binary.Reasoning.Setoid setoid

private
  Z : ∀ {a b} → Matrix a b
  Z _ _ = 0#

  zr : ∀ {m k n} (X : Matrix m k) → (X · Z {k} {n}) ≋ Z
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

vcat-⊞ : ∀ {p q n} (A A′ : Matrix p n) (B B′ : Matrix q n) → (vcat A B ⊞ vcat A′ B′) ≋ vcat (A ⊞ A′) (B ⊞ B′)
vcat-⊞ {p} {q} A A′ B B′ i j = fin-cases p q (λ i → (vcat A B ⊞ vcat A′ B′) i j ≈ vcat (A ⊞ A′) (B ⊞ B′) i j)
  (λ m → trans (+-cong (reflexive (vcat-↑ˡ A B m j)) (reflexive (vcat-↑ˡ A′ B′ m j))) (sym (reflexive (vcat-↑ˡ (A ⊞ A′) (B ⊞ B′) m j))))
  (λ m → trans (+-cong (reflexive (vcat-↑ʳ A B m j)) (reflexive (vcat-↑ʳ A′ B′ m j))) (sym (reflexive (vcat-↑ʳ (A ⊞ A′) (B ⊞ B′) m j)))) i

-- The two-term factorization of a matrix with vanishing lower-right block.
normal : ∀ {r s t} → Matrix r r → Matrix r t → Matrix s r → Matrix (r ℕ.+ s) (r ℕ.+ t)
normal X₁₁ X₁₂ X₂₁ = vcat (hcat X₁₁ X₁₂) (hcat X₂₁ Z)

blocks : ∀ {r s t} (X₁₁ : Matrix r r) (X₁₂ : Matrix r t) (X₂₁ : Matrix s r) →
  SF (r ℕ.+ r) 0 (normal X₁₁ X₁₂ X₂₁)
blocks {r} {s} {t} X₁₁ X₁₂ X₂₁ = record
  { S = Z ; U = hcat (vcat I Z) (vcat Z X₂₁) ; V = vcat C D
  ; L = [] ; bud = ℕ.z≤n ; off = λ i j _ → refl
  ; eq = λ i j → trans (sym (UV i j)) (sym (+-identityˡ _)) }
  where
  C = hcat X₁₁ X₁₂
  D = hcat I (Z {r} {t})
  AC : (vcat I (Z {s} {r}) · C) ≋ vcat C Z
  AC = ≋-trans (vcat-· I Z C) (vcat-cong (·-identityˡ C) (zero-· C))
  BD : (vcat (Z {r} {r}) X₂₁ · D) ≋ vcat Z (hcat X₂₁ Z)
  BD = ≋-trans (vcat-· Z X₂₁ D) (vcat-cong (zero-· D) (≋-trans (·-hcat X₂₁ I Z) (hcat-cong (·-identityʳ X₂₁) (zr X₂₁))))
  UV : (hcat (vcat I Z) (vcat Z X₂₁) · vcat C D) ≋ normal X₁₁ X₁₂ X₂₁
  UV = ≋-trans (hcat-vcat (vcat I Z) (vcat Z X₂₁) C D)
         (≋-trans (⊞-cong AC BD) (≋-trans (vcat-⊞ C Z Z (hcat X₂₁ Z)) (vcat-cong {A = C ⊞ Z} {A′ = C} {B = Z ⊞ hcat X₂₁ Z} {B′ = hcat X₂₁ Z} (λ i j → +-identityʳ _) (λ i j → +-identityˡ _))))

-- An empty budget forces S = 0.
zeroS : ∀ {m n r} {M : Matrix m n} (X : SF r 0 M) i j → S X i j ≈ 0#
zeroS {m} {n} X i j = go (L X) (bud X) (off X i j)
  where
  go : (L′ : List (Pos m n)) → length L′ ℕ.≤ 0 → ((i , j) ∉ L′ → S X i j ≈ 0#) → S X i j ≈ 0#
  go [] _ o = o (λ ())
  go (_ ∷ _) () _

-- Undoing the normal form: a two-sided transform keeps the factorization size.
two-sided : ∀ {m n m′ n′ r} {M : Matrix m n} (P : Matrix m′ m) (Q : Matrix n n′) → SF r 0 M → SF r 0 ((P · M) · Q)
two-sided {M = M} P Q X = record
  { S = Z ; U = P · U X ; V = V X · Q ; L = [] ; bud = ℕ.z≤n ; off = λ i j _ → refl
  ; eq = λ i j → trans (chain i j) (sym (+-identityˡ _)) }
  where
  s1 : M ≋ (U X · V X)
  s1 i j = trans (eq X i j) (trans (+-cong (zeroS X i j) refl) (+-identityˡ _))
  chain : ((P · M) · Q) ≋ ((P · U X) · (V X · Q))
  chain = ≋-trans (·-cong (·-cong ≋-refl s1) ≋-refl)
            (≋-trans (·-cong (≋-sym (·-assoc P (U X) (V X))) ≋-refl) (·-assoc (P · U X) (V X) Q))
