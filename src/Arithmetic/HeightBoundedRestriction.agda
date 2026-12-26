{-# OPTIONS --safe --without-K #-}
-- Restriction maps of bounded height between rational tensors (the map-height clause of Definition 5.1).
--
-- Setting. Tensors and restrictions are those of `Tensor.Finite` and `Tensor.Restriction` over the commutative
-- semiring ℚ (`CS` of `Arithmetic.HeightBoundedRestrictionEntry`). A family of matrices As : Maps es ds, one per
-- leg, has height ≤ h (`HtMaps h As`) when every entry has dyadic height ≤ h (`Ht`). A restriction S ≥ T has
-- height ≤ h (`HtRestricts h S T`) when it has a witness with `HtMaps h`.
--
-- Laws proved:
--     identity        HtMaps 0 (idMaps ds)                                       (`HtMaps-id`)
--     composition     HtMaps h Bs, HtMaps h′ As, every middle dimension ≤ 2^s
--                       ⇒ HtMaps (h + h′ + s) (Bs ⊙ As)                          (`HtMaps-⊙`, `HtRestricts-trans`)
--     Kronecker       HtMaps h As, HtMaps h′ Bs ⇒ HtMaps (h + h′) (product-maps z w As Bs)   (`HtMaps-product`)
--     direct sum      HtMaps h As, HtMaps h Bs ⇒ HtMaps h (dsumMaps z w As Bs)               (`HtMaps-dsum`)
-- Heights add under composition and Kronecker product; the extra s is log₂ of the number of terms in each entry
-- of a composite, and stays O(n) when dimensions are 2^O(n). `dsumMaps` is the legwise block-diagonal family
-- (Matrix.DirectSum.dsum on each leg); its action on a direct sum of tensors is NOT proved here.
--
-- Relation to Definition 5.1 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf):
-- this module supplies only the clause "the restriction maps have dyadic entries of height O(n)". Missing for the
-- definition of ⪯M and for Lemma 5.2:
--   (a) the relation X^n = P_n + G_n + L_n with P_n a restriction of 2^(εn) direct copies of Y^n, G_n ∈ 2^(cn) ℤ,
--       |L_n| ≤ 2^(-cn), quantified over ε, c and large n (needs Tensor.Legwise.power and m-fold direct sums);
--   (b) the amplification bound: for an exact restriction with HtMaps h, an approximate input Y′ = Y + G + L gives
--       act As Y′ = act As Y + act As G + act As L, where act As G keeps divisibility 2^(c n − (denominator loss))
--       and |act As L| ≤ (terms · 2^h) |L| (an `Err` budget lift, cf. Arithmetic.DyadicErrorPreorder);
--   (c) ⊕/⊗ compatibility, Bézout unit extraction, and the flattening-rank argument over ℤ_(2).
module Arithmetic.HeightBoundedRestriction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using ([_,_]; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Tensor.Finite CS
open import Tensor.Restriction CS using (Restricts; restricts; restricts-trans)
open import Tensor.Legwise using (Zip; end; leg)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (vcat; hcat)
open import Matrix.DirectSum QP.+-*-commutativeRing using (dsum; Zm)
open import Arithmetic.RestrictionPower CS using (product-maps)
import Data.Fin.Base as Fin

private variable
  h h′ s : ℕ
  ds es fs xs ys zs : Shape

HtMat : ∀ {m n} → ℕ → Matrix m n → Set
HtMat h A = ∀ i j → Ht h (A i j)

data HtMaps (h : ℕ) : ∀ {es ds} → Maps es ds → Set where
  []  : HtMaps h []
  _∷_ : ∀ {e d es ds} {A : Matrix e d} {As : Maps es ds} → HtMat h A → HtMaps h As → HtMaps h (A ∷ As)

-- Every dimension of the shape is at most 2^s.
Dims : ℕ → Shape → Set
Dims s = All (λ d → d ≤ 2 ^ s)

HtRestricts : ℕ → ∀ {ds es} → Tensor ds → Tensor es → Set
HtRestricts h S T = Σ (Restricts S T) λ r → HtMaps h (Restricts.maps r)

------------------------------------------------------------------------
-- Matrices

HtMat-I : ∀ {n} → HtMat 0 (I {n})
HtMat-I {n} i j = go i j
  where
  go : ∀ {n} (i j : Fin n) → Ht 0 (I i j)
  go Fin.zero Fin.zero = Ht-1
  go Fin.zero (Fin.suc j) = Ht-0 0
  go (Fin.suc i) Fin.zero = Ht-0 0
  go (Fin.suc i) (Fin.suc j) = go i j

HtMat-· : ∀ {m k n} {A : Matrix m k} {B : Matrix k n} →
  k ≤ 2 ^ s → HtMat h A → HtMat h′ B → HtMat ((h +ₙ h′) +ₙ s) (A · B)
HtMat-· {k = k} {A = A} {B} le hA hB i j = Ht-sum k le (λ l → Ht-* (hA i l) (hB l j))

HtMat-vcat : ∀ {p q n} {A : Matrix p n} {B : Matrix q n} → HtMat h A → HtMat h B → HtMat h (vcat A B)
HtMat-vcat {p = p} {A = A} {B} hA hB i j = go (splitAt p i)
  where
  go : ∀ t → Ht _ ([ (λ k → A k j) , (λ k → B k j) ] t)
  go (inj₁ k) = hA k j
  go (inj₂ k) = hB k j

HtMat-hcat : ∀ {m p q} {A : Matrix m p} {B : Matrix m q} → HtMat h A → HtMat h B → HtMat h (hcat A B)
HtMat-hcat {p = p} {A = A} {B} hA hB i j = go (splitAt p j)
  where
  go : ∀ t → Ht _ ([ (λ k → A i k) , (λ k → B i k) ] t)
  go (inj₁ k) = hA i k
  go (inj₂ k) = hB i k

HtMat-Zm : ∀ {m n} → HtMat h (Zm {m} {n})
HtMat-Zm {h = h} _ _ = Ht-0 h

HtMat-dsum : ∀ {m n p q} {A : Matrix m n} {B : Matrix p q} → HtMat h A → HtMat h B → HtMat h (dsum A B)
HtMat-dsum hA hB = HtMat-vcat (HtMat-hcat hA HtMat-Zm) (HtMat-hcat HtMat-Zm hB)

------------------------------------------------------------------------
-- Families of matrices

HtMaps-id : ∀ ds → HtMaps 0 (idMaps ds)
HtMaps-id []       = []
HtMaps-id (d ∷ ds) = HtMat-I ∷ HtMaps-id ds

HtMaps-⊙ : ∀ {es fs ds} {As : Maps es fs} {Bs : Maps fs ds} →
  Dims s fs → HtMaps h As → HtMaps h′ Bs → HtMaps ((h +ₙ h′) +ₙ s) (As ⊙ Bs)
HtMaps-⊙ []         []         []         = []
HtMaps-⊙ (le ∷ dim) (hA ∷ hAs) (hB ∷ hBs) = HtMat-· le hA hB ∷ HtMaps-⊙ dim hAs hBs

HtMaps-product : ∀ {z : Zip _×ₙ_ ds es fs} {w : Zip _×ₙ_ xs ys zs} {As : Maps xs ds} {Bs : Maps ys es} →
  HtMaps h As → HtMaps h′ Bs → HtMaps (h +ₙ h′) (product-maps z w As Bs)
HtMaps-product {z = end} {end} [] [] = []
HtMaps-product {z = leg z} {leg w} (hA ∷ hAs) (hB ∷ hBs) =
  (λ a b → Ht-* (hA _ _) (hB _ _)) ∷ HtMaps-product hAs hBs

-- Legwise block-diagonal family, the direct sum of two families of maps.
dsumMaps : Zip _+ₙ_ ds es fs → Zip _+ₙ_ xs ys zs → Maps xs ds → Maps ys es → Maps zs fs
dsumMaps end end [] [] = []
dsumMaps (leg z) (leg w) (A ∷ As) (B ∷ Bs) = dsum A B ∷ dsumMaps z w As Bs

HtMaps-dsum : ∀ {z : Zip _+ₙ_ ds es fs} {w : Zip _+ₙ_ xs ys zs} {As : Maps xs ds} {Bs : Maps ys es} →
  HtMaps h As → HtMaps h Bs → HtMaps h (dsumMaps z w As Bs)
HtMaps-dsum {z = end} {end} [] [] = []
HtMaps-dsum {z = leg z} {leg w} (hA ∷ hAs) (hB ∷ hBs) = HtMat-dsum hA hB ∷ HtMaps-dsum hAs hBs

------------------------------------------------------------------------
-- Restrictions

HtRestricts-refl : ∀ {ds} (T : Tensor ds) → HtRestricts 0 T T
HtRestricts-refl {ds} T = restricts (idMaps ds) (act-id ds T) , HtMaps-id ds

-- The witness of `restricts-trans` is Bs ⊙ As; its height is h′ + h + s, s bounding the dimensions of the middle tensor.
HtRestricts-trans : ∀ {ds es fs} {S : Tensor ds} {T : Tensor es} {U : Tensor fs} →
  Dims s es → HtRestricts h S T → HtRestricts h′ T U → HtRestricts ((h′ +ₙ h) +ₙ s) S U
HtRestricts-trans dim (r , hA) (r′ , hB) = restricts-trans r r′ , HtMaps-⊙ dim hB hA
