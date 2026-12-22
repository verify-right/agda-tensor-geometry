{-# OPTIONS --safe --without-K #-}
-- The wire law of the rank price: EPR pairs of alphabet L cost ι L per site that holds one of their legs.
--
--   price first5 (spoke)  ≤ ι L        spokes O–v of length 1 (wire law, Eto Def 3.2, Theorem 7.6 (T3))
--   price last5 (source wire) ≤ ι L    source wires v–O of length 1
--   2 × ι (q·q) ≤ price last5 (pair)   diagonals a–a′, b–b′ of length 2
--
-- Upper bounds use rk ≤ number of rows (`Arithmetic.RationalRankEntry.rank-rows`): every site of a five-leg
-- tensor holds one leg.  Lower bounds embed the identity block of the pair in the flattening
-- (`rk-identity-block`, `Arithmetic.RationalRankEntry.rank-identity`).
module Arithmetic.RankPriceWire where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; *-identityʳ)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.ProductCarrier using (M; _∙_; ι; ι-mono; ∙-mono; ∙-comm; ∙-identityˡ)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRankEntry using (rank-rows; rank-identity)
open import Arithmetic.RationalRankMono using (rank-reindex; rank-cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring QR) using (I)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.SquareSitePlacement QS using (module Placement)
open import Arithmetic.RankPricePlacement
open import Arithmetic.RankPrice
open import Arithmetic.RankPricePush using (yv)
open import Tensor.Finite QS using (Tensor)
open Placement yv O using (last5; first5)


shape5 : ℕ → ℕ → ℕ → ℕ → ℕ → Shape
shape5 d₀ d₁ d₂ d₃ d₄ = d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []

------------------------------------------------------------------------
-- Upper bounds: one leg per site

d*1 : ∀ d → d ×ₙ 1 ≡ d
d*1 = *-identityʳ

-- Centre first: the four sites hold legs 1, 2, 3, 4.
first5-bound : ∀ {d₀ d₁ d₂ d₃ d₄} (T : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) → price first5 T ≤ P d₁ d₂ d₃ d₄
first5-bound {d₀} {d₁} {d₂} {d₃} {d₄} T = P-mono
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₁)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₂)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₃)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₄)))

-- Centre last: legs 0, 1, 2, 3.
last5-bound : ∀ {d₀ d₁ d₂ d₃ d₄} (T : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) → price last5 T ≤ P d₀ d₁ d₂ d₃
last5-bound {d₀} {d₁} {d₂} {d₃} {d₄} T = P-mono
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₀)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₁)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₂)))
  (≤-trans (rank-rows (rk-cert _ T)) (≤-reflexive (d*1 d₃)))

-- One factor of dimension L among three of dimension 1: ι 1 = 0 is the unit of ∙.
idʳ : ∀ x → x ∙ 0 ≡ x
idʳ x = trans (∙-comm x 0) (∙-identityˡ x)

P-L111 : ∀ L → P L 1 1 1 ≡ ι L
P-L111 L = idʳ (ι L)

P-1L11 : ∀ L → P 1 L 1 1 ≡ ι L
P-1L11 L = trans (∙-identityˡ _) (idʳ (ι L))

P-11L1 : ∀ L → P 1 1 L 1 ≡ ι L
P-11L1 L = trans (∙-identityˡ _) (trans (∙-identityˡ _) (idʳ (ι L)))

P-111L : ∀ L → P 1 1 1 L ≡ ι L
P-111L L = trans (∙-identityˡ _) (trans (∙-identityˡ _) (∙-identityˡ _))

------------------------------------------------------------------------
-- The spokes and the source wires

private
  one≢zero : ¬ (1ℚ ≡ 0ℚ)
  one≢zero ()

import Arithmetic.SquareRadialPrice QS one≢zero as Radial
import Arithmetic.SquareSourcePrice QS one≢zero as Source

spoke₁ : ∀ q → price first5 (Radial.At.wire₁ q) ≤ ι q
spoke₁ q = ≤-trans (first5-bound _) (≤-reflexive (P-L111 q))
spoke₂ : ∀ q → price first5 (Radial.At.wire₂ q) ≤ ι q
spoke₂ q = ≤-trans (first5-bound _) (≤-reflexive (P-1L11 q))
spoke₃ : ∀ q → price first5 (Radial.At.wire₃ q) ≤ ι q
spoke₃ q = ≤-trans (first5-bound _) (≤-reflexive (P-11L1 q))
spoke₄ : ∀ q → price first5 (Radial.At.wire₄ q) ≤ ι q
spoke₄ q = ≤-trans (first5-bound _) (≤-reflexive (P-111L q))

leg₁ : ∀ q L → price last5 (Source.At.wire₁ q L) ≤ ι L
leg₁ q L = ≤-trans (last5-bound _) (≤-reflexive (P-L111 L))
leg₂ : ∀ q L → price last5 (Source.At.wire₂ q L) ≤ ι L
leg₂ q L = ≤-trans (last5-bound _) (≤-reflexive (P-1L11 L))
leg₃ : ∀ q L → price last5 (Source.At.wire₃ q L) ≤ ι L
leg₃ q L = ≤-trans (last5-bound _) (≤-reflexive (P-11L1 L))
leg₄ : ∀ q L → price last5 (Source.At.wire₄ q L) ≤ ι L
leg₄ q L = ≤-trans (last5-bound _) (≤-reflexive (P-111L L))

------------------------------------------------------------------------
-- The diagonal pairs: an identity block of size q·q at each of two sites

open import Data.Nat.Base using (_*_)

I-sym : ∀ {n} (i j : Fin n) → I i j ≡ I j i
I-sym zero zero = refl
I-sym zero (suc j) = refl
I-sym (suc i) zero = refl
I-sym (suc i) (suc j) = I-sym i j

-- An r × r identity block inside the flattening bounds its rank from below.
rk-identity-block : ∀ {ds} (bs : Sel ds) (T : Tensor ds) r
  (u : Fin r → Index (inS ds bs)) (v : Fin r → Index (outS ds bs)) →
  (∀ x y → T (merge ds bs (u x) (v y)) ≡ I x y) → r ≤ rk bs T
rk-identity-block {ds} bs T r u v e = rank-reindex f g (Flat bs T) (rk-cert bs T)
  (rank-cong entry (rank-identity r))
  where
  f : Fin r → Fin (size (inS ds bs))
  f x = idx _ (u x)
  g : Fin r → Fin (size (outS ds bs))
  g y = idx _ (v y)
  entry : ∀ x y → I x y ≡ Flat bs T (f x) (g y)
  entry x y = sym (trans (cong₂′ (enum-idx _ _) (enum-idx _ _)) (e x y))
    where
    cong₂′ : ∀ {p p′ : Index (inS ds bs)} {c c′ : Index (outS ds bs)} → p ≡ p′ → c ≡ c′ → flatI bs T p c ≡ flatI bs T p′ c′
    cong₂′ refl refl = refl

import Arithmetic.SquareDiagonalPairs QS as Pairs
open Pairs using (pairₐ; pairᵦ)

z₁ : Fin 1
z₁ = zero

-- Two sites holding rank ≥ r give 2 × ι r.
low-first : ∀ r r₁ r₂ r₃ r₄ → r ≤ r₁ → r ≤ r₂ → 2 × ι r ≤ P r₁ r₂ r₃ r₄
low-first r r₁ r₂ r₃ r₄ p₁ p₂ = ∙-mono {ι r} {ι r₁} {ι r ∙ 0} {ι r₂ ∙ (ι r₃ ∙ ι r₄)} (ι-mono p₁)
  (∙-mono {ι r} {ι r₂} {0} {ι r₃ ∙ ι r₄} (ι-mono p₂) z≤n)

low-last : ∀ r r₁ r₂ r₃ r₄ → r ≤ r₃ → r ≤ r₄ → 2 × ι r ≤ P r₁ r₂ r₃ r₄
low-last r r₁ r₂ r₃ r₄ p₃ p₄ = ≤-trans
  (≤-reflexive (trans (cong (ι r ∙_) (idʳ (ι r))) (sym (trans (∙-identityˡ _) (∙-identityˡ _)))))
  (∙-mono {0} {ι r₁} {0 ∙ (ι r ∙ ι r)} {ι r₂ ∙ (ι r₃ ∙ ι r₄)} z≤n
    (∙-mono {0} {ι r₂} {ι r ∙ ι r} {ι r₃ ∙ ι r₄} z≤n (∙-mono (ι-mono p₃) (ι-mono p₄))))

price-first : ∀ {ds} (y : Fin (length ds) → Site) (T : Tensor ds) r →
  r ≤ rk (selS ds a y) T → r ≤ rk (selS ds a′ y) T → 2 × ι r ≤ price y T
price-first {ds} y T r p₁ p₂ = low-first r (rk (selS ds a y) T) (rk (selS ds a′ y) T) (rk (selS ds b y) T) (rk (selS ds b′ y) T) p₁ p₂

price-last : ∀ {ds} (y : Fin (length ds) → Site) (T : Tensor ds) r →
  r ≤ rk (selS ds b y) T → r ≤ rk (selS ds b′ y) T → 2 × ι r ≤ price y T
price-last {ds} y T r p₃ p₄ = low-last r (rk (selS ds a y) T) (rk (selS ds a′ y) T) (rk (selS ds b y) T) (rk (selS ds b′ y) T) p₃ p₄

pair-a : ∀ q → 2 × ι (q * q) ≤ price last5 (pairₐ q)
pair-a q = price-first last5 (pairₐ q) (q * q)
  (rk-identity-block (selS (Pairs.pairShapeₐ q) a last5) (pairₐ q) (q * q)
    (λ x → x , tt) (λ y → y , z₁ , z₁ , z₁ , tt) (λ x y → refl))
  (rk-identity-block (selS (Pairs.pairShapeₐ q) a′ last5) (pairₐ q) (q * q)
    (λ x → x , tt) (λ y → y , z₁ , z₁ , z₁ , tt) (λ x y → I-sym y x))

pair-b : ∀ q → 2 × ι (q * q) ≤ price last5 (pairᵦ q)
pair-b q = price-last last5 (pairᵦ q) (q * q)
  (rk-identity-block (selS (Pairs.pairShapeᵦ q) b last5) (pairᵦ q) (q * q)
    (λ x → x , tt) (λ y → z₁ , z₁ , y , z₁ , tt) (λ x y → refl))
  (rk-identity-block (selS (Pairs.pairShapeᵦ q) b′ last5) (pairᵦ q) (q * q)
    (λ x → x , tt) (λ y → z₁ , z₁ , y , z₁ , tt) (λ x y → I-sym y x))
