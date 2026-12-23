{-# OPTIONS --safe --without-K #-}
-- Flattening ranks of the diagonal tensor ⟨q⟩ on four legs, and its rank price at the vertex placement.
--
--   diag4 q = ⟨q⟩ = Σ_{i<q} e_i ⊗ e_i ⊗ e_i ⊗ e_i      (`Arithmetic.CopyRestriction.unit`)
--   rk (flattening of diag4 q along any one leg) = q    (`rank-diag4`)
--   price yv (diag4 q) = ι q ∙ ι q ∙ ι q ∙ ι q          (`price-diag4`), i.e. q⁴ in the multiplicative scale.
--
-- Upper bound: `Arithmetic.TensorFlatteningPure.rank-eval`.  Lower bound: the q × q identity block at rows (x),
-- columns (y, y, y) (`Arithmetic.RankPriceWire.rk-identity-block`), because ⟨q⟩ (x, y, y, y) = δ(x, y).
-- This is the diagonal normalisation of the flattening rank, Strassen, *The asymptotic spectrum of tensors* (1988), §2,
-- and the input of the comparison with the mean-width law in `Arithmetic.RankPriceMeanWidthGap`.
module Arithmetic.RankPriceDiagonal where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.ProductCarrier using (_∙_; ι)
open import Arithmetic.TensorFlattening using (QS; QR; rk)
open import Arithmetic.TensorFlatteningPure using (rank-eval)
open import Arithmetic.CopyRestriction QS using (unit; diagonal; unit-entry)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.RankPricePlacement using (selS)
open import Arithmetic.RankPrice using (price; P)
open import Arithmetic.RankPricePush using (yv)
open import Arithmetic.RankPriceWire using (rk-identity-block; I-sym)
open import Tensor.Finite QS using (Tensor)
open import Matrix.Base (CommutativeRing.semiring QR) using (I)

-- ⟨q⟩ on four legs of dimension q.
diag4 : ∀ q → Tensor (q ∷ q ∷ q ∷ q ∷ [])
diag4 q = unit q (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])

-- Entries of the identity matrix: δ(x, x) = 1 and δ² = δ.
I-self : ∀ {n} (x : Fin n) → I x x ≡ 1ℚ
I-self zero = refl
I-self (suc x) = I-self x

I-idem : ∀ {n} (x y : Fin n) → I x y * I x y ≡ I x y
I-idem zero zero = refl
I-idem zero (suc y) = refl
I-idem (suc x) zero = refl
I-idem (suc x) (suc y) = I-idem x y

-- δ·(δ·(δ·1)) = δ.
I-cube : ∀ {n} (x y : Fin n) → I x y * (I x y * (I x y * 1ℚ)) ≡ I x y
I-cube x y = trans (cong (λ t → I x y * (I x y * t)) (Q.*-identityʳ (I x y)))
  (trans (cong (I x y *_) (I-idem x y)) (I-idem x y))

-- ⟨q⟩ (i, j, k, l) = δ(i,j) δ(i,k) δ(i,l).
entry : ∀ {q} (i j k l : Fin q) → diag4 q (i , j , k , l , tt) ≡ I i j * (I i k * (I i l * 1ℚ))
entry {q} i j k l = unit-entry {q} {0} {0 ∷ 0 ∷ 0 ∷ []} i (j , k , l , tt)

-- The identity block: ⟨q⟩ at rows x and columns (y, y, y) is δ(x, y), one site at a time.
e₁ : ∀ {q} (x y : Fin q) → diag4 q (x , y , y , y , tt) ≡ I x y
e₁ x y = trans (entry x y y y) (I-cube x y)

e₂ : ∀ {q} (x y : Fin q) → diag4 q (y , x , y , y , tt) ≡ I x y
e₂ x y = trans (entry y x y y) (trans (cong₂ (λ s t → I y x * (s * (t * 1ℚ))) (I-self y) (I-self y))
  (trans (Q.*-identityʳ (I y x)) (I-sym y x)))

e₃ : ∀ {q} (x y : Fin q) → diag4 q (y , y , x , y , tt) ≡ I x y
e₃ x y = trans (entry y y x y) (trans (cong₂ (λ s t → s * (I y x * (t * 1ℚ))) (I-self y) (I-self y))
  (trans (Q.*-identityˡ _) (trans (Q.*-identityʳ (I y x)) (I-sym y x))))

e₄ : ∀ {q} (x y : Fin q) → diag4 q (y , y , y , x , tt) ≡ I x y
e₄ x y = trans (entry y y y x) (trans (cong₂ (λ s t → s * (t * (I y x * 1ℚ))) (I-self y) (I-self y))
  (trans (Q.*-identityˡ _) (trans (Q.*-identityˡ _) (trans (Q.*-identityʳ (I y x)) (I-sym y x)))))

private
  ds4 : (q : ℕ) → _
  ds4 q = q ∷ q ∷ q ∷ q ∷ []

-- Every flattening rank of ⟨q⟩ along one leg is q.
rank-a : ∀ q → rk (selS (ds4 q) a yv) (diag4 q) ≡ q
rank-a q = ≤-antisym (rank-eval _ (diagonal (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])))
  (rk-identity-block _ (diag4 q) q (λ x → x , tt) (λ y → y , y , y , tt) e₁)

rank-a′ : ∀ q → rk (selS (ds4 q) a′ yv) (diag4 q) ≡ q
rank-a′ q = ≤-antisym (rank-eval _ (diagonal (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])))
  (rk-identity-block _ (diag4 q) q (λ x → x , tt) (λ y → y , y , y , tt) e₂)

rank-b : ∀ q → rk (selS (ds4 q) b yv) (diag4 q) ≡ q
rank-b q = ≤-antisym (rank-eval _ (diagonal (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])))
  (rk-identity-block _ (diag4 q) q (λ x → x , tt) (λ y → y , y , y , tt) e₃)

rank-b′ : ∀ q → rk (selS (ds4 q) b′ yv) (diag4 q) ≡ q
rank-b′ q = ≤-antisym (rank-eval _ (diagonal (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])))
  (rk-identity-block _ (diag4 q) q (λ x → x , tt) (λ y → y , y , y , tt) e₄)

-- The rank price of ⟨q⟩ at the vertex placement is the product of four copies of q.
price-diag4 : ∀ q → price yv (diag4 q) ≡ ι q ∙ (ι q ∙ (ι q ∙ ι q))
price-diag4 q = cong₄ P (rank-a q) (rank-a′ q) (rank-b q) (rank-b′ q)
  where
  cong₄ : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ) {a b c d a′ b′ c′ d′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → f a b c d ≡ f a′ b′ c′ d′
  cong₄ f refl refl refl refl = refl
