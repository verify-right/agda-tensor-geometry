{-# OPTIONS --safe --without-K #-}
-- Four-site EPR counterexamples to candidate spectral points built from the site ranks.
--
-- At the vertex placement y□ (legs a, a′, b, b′) the site-rank vector of a four-leg tensor T is
--   rv T = (rk_a T, rk_a′ T, rk_b T, rk_b′ T),   rk_s = flattening rank along the leg placed at s  (`Arithmetic.RankPrice`).
-- Let U = EPR₂(a,a′) on shape 2·2·1·1, V = EPR₂(b,b′) on shape 1·1·2·2 and W = U ⊕ V on shape 3·3·3·3
-- (block diagonal: W(i,i,0,0) = 1 for i < 2, W(2,2,k,k) = 1 for k = 1,2, all other entries 0).
-- The actual ranks, computed from the definition of `rk`:
--   rv U = (2,2,1,1),  rv V = (1,1,2,2),  rv W = (3,3,3,3),  rv (U ⊗ U) = (4,4,1,1),  rv ⟨2⟩ = (2,2,2,2).
-- A spectral point R of Strassen (1988) is ⊕-additive, ⊗-multiplicative, normalised on ⟨r⟩ (R ⟨r⟩ = r), and monotone.
-- Candidates R(T) = f (rv T), with all comparisons stated on integers:
--   product      r₁r₂r₃r₄ : not normalised (16 ≠ 2 at ⟨2⟩) and not ⊕-additive (81 ≠ 4 + 4).
--   geometric mean (r₁r₂r₃r₄)^(1/4) : ⊕ would force 3⁴ = (G U + G V)⁴ = 16 · 4 = 64, but 81 ≠ 64 (`geometric-⊕`).
--   arithmetic mean ¼ Σ rᵢ : ⊗ would force 4 · Σ(U⊗U) = (Σ U)², i.e. 40 = 36 (`mean-⊗`); it is ⊕-additive (12 = 6 + 6).
--   maximum      max rᵢ : not ⊕-additive (3 ≠ 2 + 2) (`max-⊕`).
-- So the product price of `Arithmetic.RankPriceModel` is not (a power of) a spectral point, in line with Eto, v1,
-- Theorem 3.5 (a): R_y(S ⊕ T) ≥ R_y(S) + R_y(T) is only superadditivity for a preflat,
-- https://hexagonmath.org/pdf/2612.04265v1#page=10 ; the single-site rank r_a is a spectral point (Strassen 1988, §2)
-- but gives the b–b′ pair the price 0, violating the wire law.
module Arithmetic.RankPriceEPRSites where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong₂)
open import Tensor.Legwise using (Zip; leg; end)
import Tensor.Legwise
open import Arithmetic.ProductCarrier using (_∙_; ι)
open import Arithmetic.TensorFlattening using (QS; QR; rk; rk-computes; Flat; Sel; rk-cert)
open import Arithmetic.RationalRankCompute using (rank-value)
open import Arithmetic.TensorFlatteningKron using (rank-kron)
open import Arithmetic.RationalRankEntry using (rank-rows)
open import Arithmetic.RankPriceWire using (rk-identity-block)
open import Data.Nat.Properties using (≤-antisym)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.RankPricePlacement using (selS)
open import Arithmetic.RankPrice using (price; P)
open import Arithmetic.RankPricePush using (yv)
open import Arithmetic.RankPriceDiagonal using (diag4; rank-a; rank-a′; rank-b; rank-b′)
open import Tensor.Finite QS using (Tensor)
open Tensor.Legwise.Ops QS using (kron)
open import Matrix.Base (CommutativeRing.semiring QR) using (I)

------------------------------------------------------------------------
-- The tensors

U : Tensor (2 ∷ 2 ∷ 1 ∷ 1 ∷ [])
U (i , j , _ , _ , tt) = I i j

V : Tensor (1 ∷ 1 ∷ 2 ∷ 2 ∷ [])
V (_ , _ , k , l , tt) = I k l

-- U ⊕ V: the blocks (a,a′) ∈ {0,1}² × (b,b′) = (0,0) and (a,a′) = (2,2) × (b,b′) ∈ {1,2}².
W : Tensor (3 ∷ 3 ∷ 3 ∷ 3 ∷ [])
W (zero , zero , zero , zero , tt) = 1ℚ
W (suc zero , suc zero , zero , zero , tt) = 1ℚ
W (suc (suc zero) , suc (suc zero) , suc zero , suc zero , tt) = 1ℚ
W (suc (suc zero) , suc (suc zero) , suc (suc zero) , suc (suc zero) , tt) = 1ℚ
W _ = 0ℚ

UU : Tensor (4 ∷ 4 ∷ 1 ∷ 1 ∷ [])
UU = kron (leg (leg (leg (leg end)))) U U

-- EPR between the adjacent sites a and b.
Eab : Tensor (2 ∷ 1 ∷ 2 ∷ 1 ∷ [])
Eab (i , _ , k , _ , tt) = I i k

------------------------------------------------------------------------
-- Site-rank vectors

rv : ∀ {d₀ d₁ d₂ d₃} → Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) → ℕ × ℕ × ℕ × ℕ
rv {d₀} {d₁} {d₂} {d₃} T = rk (selS ds a yv) T , rk (selS ds a′ yv) T , rk (selS ds b yv) T , rk (selS ds b′ yv) T
  where ds = d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []

cong₄ : ∀ {a b c d a′ b′ c′ d′ : ℕ} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → (a , b , c , d) ≡ (a′ , b′ , c′ , d′)
cong₄ refl refl refl refl = refl

-- `rk` unfolds to the executable rank (`rk-computes`).
rkc : ∀ {ds} (bs : Sel ds) (T : Tensor ds) {n} → rank-value (Flat bs T) ≡ n → rk bs T ≡ n
rkc bs T e = trans (rk-computes bs T) e

rv-U : rv U ≡ (2 , 2 , 1 , 1)
rv-U = cong₄ (rkc _ U refl) (rkc _ U refl) (rkc _ U refl) (rkc _ U refl)

rv-V : rv V ≡ (1 , 1 , 2 , 2)
rv-V = cong₄ (rkc _ V refl) (rkc _ V refl) (rkc _ V refl) (rkc _ V refl)

rv-Eab : rv Eab ≡ (2 , 1 , 2 , 1)
rv-Eab = cong₄ (rkc _ Eab refl) (rkc _ Eab refl) (rkc _ Eab refl) (rkc _ Eab refl)

-- U ⊗ U: rank-kron, one site at a time (the selections agree with zsel₂, zsel₃ by computation).
zUU : Zip _*_ (2 ∷ 2 ∷ 1 ∷ 1 ∷ []) (2 ∷ 2 ∷ 1 ∷ 1 ∷ []) (4 ∷ 4 ∷ 1 ∷ 1 ∷ [])
zUU = leg (leg (leg (leg end)))

rv-UU : rv UU ≡ (4 , 4 , 1 , 1)
rv-UU = cong₄
  (trans (rank-kron zUU _ U U) (cong₂ _*_ (rkc _ U refl) (rkc _ U refl)))
  (trans (rank-kron zUU _ U U) (cong₂ _*_ (rkc _ U refl) (rkc _ U refl)))
  (trans (rank-kron zUU _ U U) (cong₂ _*_ (rkc _ U refl) (rkc _ U refl)))
  (trans (rank-kron zUU _ U U) (cong₂ _*_ (rkc _ U refl) (rkc _ U refl)))

-- U ⊕ V: the flattening along one leg has 3 rows, and an identity block of size 3 (`rk-identity-block`).
c e : Fin 3 → Fin 3
c zero = zero
c (suc zero) = zero
c (suc (suc zero)) = suc zero
e zero = zero
e (suc zero) = suc (suc zero)
e (suc (suc zero)) = suc (suc zero)

Wa : ∀ x y → W (x , y , c y , c y , tt) ≡ I x y
Wa zero zero = refl
Wa zero (suc zero) = refl
Wa zero (suc (suc zero)) = refl
Wa (suc zero) zero = refl
Wa (suc zero) (suc zero) = refl
Wa (suc zero) (suc (suc zero)) = refl
Wa (suc (suc zero)) zero = refl
Wa (suc (suc zero)) (suc zero) = refl
Wa (suc (suc zero)) (suc (suc zero)) = refl

Wa′ : ∀ x y → W (y , x , c y , c y , tt) ≡ I x y
Wa′ zero zero = refl
Wa′ zero (suc zero) = refl
Wa′ zero (suc (suc zero)) = refl
Wa′ (suc zero) zero = refl
Wa′ (suc zero) (suc zero) = refl
Wa′ (suc zero) (suc (suc zero)) = refl
Wa′ (suc (suc zero)) zero = refl
Wa′ (suc (suc zero)) (suc zero) = refl
Wa′ (suc (suc zero)) (suc (suc zero)) = refl

Wb : ∀ x y → W (e y , e y , x , y , tt) ≡ I x y
Wb zero zero = refl
Wb zero (suc zero) = refl
Wb zero (suc (suc zero)) = refl
Wb (suc zero) zero = refl
Wb (suc zero) (suc zero) = refl
Wb (suc zero) (suc (suc zero)) = refl
Wb (suc (suc zero)) zero = refl
Wb (suc (suc zero)) (suc zero) = refl
Wb (suc (suc zero)) (suc (suc zero)) = refl

Wb′ : ∀ x y → W (e y , e y , y , x , tt) ≡ I x y
Wb′ zero zero = refl
Wb′ zero (suc zero) = refl
Wb′ zero (suc (suc zero)) = refl
Wb′ (suc zero) zero = refl
Wb′ (suc zero) (suc zero) = refl
Wb′ (suc zero) (suc (suc zero)) = refl
Wb′ (suc (suc zero)) zero = refl
Wb′ (suc (suc zero)) (suc zero) = refl
Wb′ (suc (suc zero)) (suc (suc zero)) = refl

rv-W : rv W ≡ (3 , 3 , 3 , 3)
rv-W = cong₄
  (≤-antisym (rank-rows (rk-cert _ W)) (rk-identity-block _ W 3 (λ x → x , tt) (λ y → y , c y , c y , tt) Wa))
  (≤-antisym (rank-rows (rk-cert _ W)) (rk-identity-block _ W 3 (λ x → x , tt) (λ y → y , c y , c y , tt) Wa′))
  (≤-antisym (rank-rows (rk-cert _ W)) (rk-identity-block _ W 3 (λ x → x , tt) (λ y → e y , e y , y , tt) Wb))
  (≤-antisym (rank-rows (rk-cert _ W)) (rk-identity-block _ W 3 (λ x → x , tt) (λ y → e y , e y , y , tt) Wb′))

-- ⟨2⟩ at all four sites, from the general computation `Arithmetic.RankPriceDiagonal`.
rv-diag : ∀ q → rv (diag4 q) ≡ (q , q , q , q)
rv-diag q = cong₄ (rank-a q) (rank-a′ q) (rank-b q) (rank-b′ q)

------------------------------------------------------------------------
-- Candidates

-- price y T = P (rv T).
P-of : ∀ {d₀ d₁ d₂ d₃} {T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])} {r₀ r₁ r₂ r₃} → rv T ≡ (r₀ , r₁ , r₂ , r₃) → price yv T ≡ P r₀ r₁ r₂ r₃
P-of refl = refl

prod sum max4 : ℕ × ℕ × ℕ × ℕ → ℕ
prod (r₀ , r₁ , r₂ , r₃) = r₀ * (r₁ * (r₂ * r₃))
sum (r₀ , r₁ , r₂ , r₃) = r₀ + (r₁ + (r₂ + r₃))
max4 (r₀ , r₁ , r₂ , r₃) = max r₀ (max r₁ (max r₂ r₃))
  where
  max : ℕ → ℕ → ℕ
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

-- Product: not normalised, not ⊕-additive.
product-normalisation : ¬ (prod (2 , 2 , 2 , 2) ≡ 2)
product-normalisation ()

product-⊕ : ¬ (prod (3 , 3 , 3 , 3) ≡ prod (2 , 2 , 1 , 1) + prod (1 , 1 , 2 , 2))
product-⊕ ()

-- Geometric mean G = prod^(1/4): G U = G V and G (U ⊕ V) = G U + G V would give prod W = 16 · prod U.
geometric-⊕ : prod (2 , 2 , 1 , 1) ≡ prod (1 , 1 , 2 , 2) × ¬ (prod (3 , 3 , 3 , 3) ≡ 16 * prod (2 , 2 , 1 , 1))
geometric-⊕ = refl , λ ()

-- Arithmetic mean M = sum/4: additive (12 = 6 + 6), but not multiplicative: M (U ⊗ U) = M U · M U needs 4 · 10 = 6 · 6.
mean-⊕ : sum (3 , 3 , 3 , 3) ≡ sum (2 , 2 , 1 , 1) + sum (1 , 1 , 2 , 2)
mean-⊕ = refl

mean-⊗ : ¬ (4 * sum (4 , 4 , 1 , 1) ≡ sum (2 , 2 , 1 , 1) * sum (2 , 2 , 1 , 1))
mean-⊗ ()

-- Maximum: not ⊕-additive.
max-⊕ : ¬ (max4 (3 , 3 , 3 , 3) ≡ max4 (2 , 2 , 1 , 1) + max4 (1 , 1 , 2 , 2))
max-⊕ ()

------------------------------------------------------------------------
-- The model's price on these tensors (`Arithmetic.RankPrice.price`, the product row)

price-W : price yv W ≡ ι 81
price-W = P-of (rv-W)

price-U : price yv U ≡ ι 4
price-U = P-of (rv-U)

-- A wire between the adjacent sites a and b costs 2 · 2 = 4, like the wire a–a′ at distance 2
-- (`Arithmetic.RankPriceWire.spoke₁`: a wire O–v costs 2).
price-Eab : price yv Eab ≡ ι 4
price-Eab = P-of rv-Eab
