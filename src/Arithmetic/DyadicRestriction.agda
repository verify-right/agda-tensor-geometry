{-# OPTIONS --safe --without-K #-}
-- The dyadic comparison ⪯M of Definition 5.1 on rational tensors.
--
-- Definition 5.1 ("Arithmetic tensor geometry", OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf):
-- X ⪯M Y when, for every ε > 0 and every positive integer c, all large n admit a restriction Pₙ of at most
-- 2^(εn) direct copies of Yⁿ with
--     Xⁿ = Pₙ + Gₙ + Lₙ ,   (Gₙ)ᵢ ∈ 2^(cn) ℤ ,   |(Lₙ)ᵢ| ≤ 2^(-cn) ,
-- the restriction maps having dyadic entries of height O_{X,Y,c,ε}(n).
--
-- Reading chosen here (the conservative one; see reports/Q3-relation-definition.md for alternatives).
--   * ε ranges over the rationals 1/(k+1): `Approx` asks for m copies with m^(k+1) ≤ 2^n, i.e. m ≤ 2^(n/(k+1)).
--     Every ε > 0 is at least some 1/(k+1), and fewer copies are allowed for larger ε, so this loses nothing.
--   * c = suc c′ ranges over the positive integers.
--   * "At most 2^(εn) copies" is "m copies for some m ≤ 2^(εn)"; the number m is part of the witness.
--   * The restriction Pₙ of copies m (Yⁿ) is a `HtRestricts` with maps of height ≤ B k c n, where the explicit
--     function B is a parameter of `_⪯[_]_`. `_⪯M_` asks for a B that is linear in n for each (k , c).
--   * X and Y have the same shape. The paper's "set of at least two points" is the set of legs; `TwoPoints`
--     records it and is not built into the relation.
--   * (Gₙ)ᵢ ∈ 2^(cn) ℤ is `Div2 (c·n)`; |(Lₙ)ᵢ| ≤ 2^(-cn) is `Small (c·n)`, written without division.
-- Flattening ranks do not occur in Definition 5.1; their monotonicity is a consequence (Lemma 5.2).
--
-- Proved: monotonicity in the height budget (`⪯[]-mono`, `⪯M-weaken`).
-- Not proved: reflexivity, transitivity, compatibility with ⊕ and ⊗ (Lemma 5.2, Lemma 5.3). Transitivity needs
-- the amplification of Gₙ and Lₙ by the maps of the outer comparison (an `Err` budget lift of
-- `Arithmetic.DyadicErrorPreorder` to tensors); `HtRestricts-trans` supplies only the height of the composite.
module Arithmetic.DyadicRestriction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.HeightBoundedRestriction
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; power)

private variable
  ds : Shape

------------------------------------------------------------------------
-- Direct copies

zipSuc : ∀ ds m → Zip _+ₙ_ ds (map (m ×ₙ_) ds) (map (suc m ×ₙ_) ds)
zipSuc []       m = end
zipSuc (d ∷ ds) m = leg (zipSuc ds m)

-- The direct sum of m copies of T.
copies : ∀ m → Tensor ds → Tensor (map (m ×ₙ_) ds)
copies zero    T _ = 0ℚ
copies {ds} (suc m) T = direct (zipSuc ds m) T (copies m T)

------------------------------------------------------------------------
-- The two error classes

-- q ∈ 2^k ℤ.
Div2 : ℕ → ℚ → Set
Div2 k q = Σ ℤ λ z → q ≡ P k ℚ.* ι z

-- |q| ≤ 2^(-k).
Small : ℕ → ℚ → Set
Small k q = (P k ℚ.* ℚ.∣ q ∣) ℚ.≤ 1ℚ

------------------------------------------------------------------------
-- The comparison

-- The exponent ε = 1/(k+1) copy bound, the rate c and the level n are fixed.
-- `restr` is the restriction of the m copies of Yⁿ to Pₙ, with maps of height ≤ h.
record Approx (h k c n : ℕ) (X Y : Tensor ds) : Set where
  field
    m       : ℕ
    m-bound : m ^ suc k ≤ 2 ^ n
    Pₙ Gₙ Lₙ : Tensor (map (_^ n) ds)
    restr   : HtRestricts h (copies m (power Y n)) Pₙ
    high    : ∀ i → Div2 (c ×ₙ n) (Gₙ i)
    low     : ∀ i → Small (c ×ₙ n) (Lₙ i)
    split   : ∀ i → power X n i ≡ Pₙ i ℚ.+ (Gₙ i ℚ.+ Lₙ i)

-- Comparison with the explicit height budget B k c n, for the rate suc c.
infix 4 _⪯[_]_
_⪯[_]_ : Tensor ds → (ℕ → ℕ → ℕ → ℕ) → Tensor ds → Set
X ⪯[ B ] Y = ∀ k c → Σ ℕ λ N → ∀ n → N ≤ n → Approx (B k c n) k (suc c) n X Y

-- B is O(n) for each ε and c.
Linear : (ℕ → ℕ → ℕ → ℕ) → Set
Linear B = ∀ k c → Σ ℕ λ K → ∀ n → B k c n ≤ K ×ₙ n

-- Definition 5.1.
infix 4 _⪯M_
_⪯M_ : Tensor ds → Tensor ds → Set
X ⪯M Y = Σ (ℕ → ℕ → ℕ → ℕ) λ B → Linear B × X ⪯[ B ] Y

-- The paper requires at least two points.
TwoPoints : Shape → Set
TwoPoints ds = 2 ≤ length ds

------------------------------------------------------------------------
-- Monotonicity in the height budget

HtMat-mono : ∀ {m n h h′} {A : Matrix m n} → h ≤ h′ → HtMat h A → HtMat h′ A
HtMat-mono le hA i j = Ht-mono le (hA i j)

HtMaps-mono : ∀ {es ds h h′} {As : Maps es ds} → h ≤ h′ → HtMaps h As → HtMaps h′ As
HtMaps-mono le []       = []
HtMaps-mono le (a ∷ as) = HtMat-mono le a ∷ HtMaps-mono le as

HtRestricts-mono : ∀ {es fs h h′} {S : Tensor es} {T : Tensor fs} → h ≤ h′ → HtRestricts h S T → HtRestricts h′ S T
HtRestricts-mono le (r , hA) = r , HtMaps-mono le hA

Approx-mono : ∀ {h h′ k c n} {X Y : Tensor ds} → h ≤ h′ → Approx h k c n X Y → Approx h′ k c n X Y
Approx-mono le a = record { m = m; m-bound = m-bound; Pₙ = Pₙ; Gₙ = Gₙ; Lₙ = Lₙ
  ; restr = HtRestricts-mono le restr; high = high; low = low; split = split }
  where open Approx a

-- A larger budget function gives a weaker comparison.
⪯[]-mono : ∀ {B B′} {X Y : Tensor ds} → (∀ k c n → B k c n ≤ B′ k c n) → X ⪯[ B ] Y → X ⪯[ B′ ] Y
⪯[]-mono le r k c with r k c
... | N , f = N , λ n N≤n → Approx-mono (le k c n) (f n N≤n)

-- A comparison with a budget below a linear one is a ⪯M comparison.
⪯M-weaken : ∀ {B B′} {X Y : Tensor ds} → (∀ k c n → B k c n ≤ B′ k c n) → Linear B′ → X ⪯[ B ] Y → X ⪯M Y
⪯M-weaken {B′ = B′} le lin r = B′ , lin , ⪯[]-mono le r
