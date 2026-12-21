{-# OPTIONS --safe --without-K #-}
-- The five polynomial maps of one square, as a single Tensor.Finite.Maps.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values
-- of T_C"), pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- The legs stand in the order a, a′, b, b′, O. Q = Fin (suc n). The nodes
-- are a unit-separated list `as` of length L, with the centre row at index
-- 2n, as in Arithmetic.SquareVertexMaps. A vertex leg sends Fin (q · L) to
-- Fin (q · q). The centre leg sends Fin (L · L) to Fin 1.
--
-- The four vertex matrices are those of Arithmetic.SquareVertexMaps. B and
-- B′ are A and A′ read through Diagonal′. The centre matrix is
-- Arithmetic.SquareCentreMap: at a decoded node pair (i, j) the column is
-- Centre.centrePoly of the weight restricted along toℕ and of the node
-- values lookup as. A decoded entry of the packed family is that matrix
-- entry. On a vertex it is the hit or miss formula of SquareVertexMaps. At
-- O it is SquareCentreMap.decoded. The mode-product of the family is
-- Tensor.Finite.act; the contraction, the price and the leading-coefficient
-- comparison are not formed here.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquarePolynomialMaps {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_)
open import Data.Fin.Base using (Fin; toℕ; combine)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _*_; _<_)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Polynomial.ListRing R using (polyRing; eval; _≈ₚ_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquareMonomials R using (module Diagonal; module Diagonal′)
open import Arithmetic.SquareCentrePolynomial R using (module Centre)
import Arithmetic.SquareCentreMap R as CentreMap
import Arithmetic.SquareVertexMaps R as Vertex
import Tensor.Finite (CommutativeRing.commutativeSemiring polyRing) as TF

-- The first matrix of a packed family, and the family that follows it.
-- `Tensor.Finite` has two constructors named `_∷_`; the family type selects `Maps`.
headᴹ : ∀ {e d es ds} → TF.Maps (e ∷ es) (d ∷ ds) → TF.Matrix e d
headᴹ xs = body xs
  where
  open TF
  body : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Matrix e d
  body (M ∷ _) = M

tailᴹ : ∀ {e d es ds} → TF.Maps (e ∷ es) (d ∷ ds) → TF.Maps es ds
tailᴹ xs = body xs
  where
  open TF
  body : ∀ {e d es ds} → Maps (e ∷ es) (d ∷ ds) → Maps es ds
  body (_ ∷ Ms) = Ms

-- `w` is a weight on ℕ × ℕ. The centre leg reads it on Fin q by toℕ.
module At (as : List Carrier) (sep : Sep as) (n : ℕ)
          (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
          (enough : 4 * n < length as)
          (w : Weight (ℕ × ℕ)) where

  private
    module V = Vertex.Maps as sep n centre centre≡ enough
    module C = CentreMap.Leg (CentreMap.restrict {V.q} w) V.node

  open V using (q; L; ω; node; A; A′; B; B′)

  -- Four outputs of dimension q·q and one of dimension 1.
  -- Four inputs of dimension q·L and one of dimension L·L.
  maps : TF.Maps ((q * q) ∷ (q * q) ∷ (q * q) ∷ (q * q) ∷ 1 ∷ [])
                 ((q * L) ∷ (q * L) ∷ (q * L) ∷ (q * L) ∷ (L * L) ∷ [])
  maps = pack
    where
    open TF
    pack = A ∷ A′ ∷ B ∷ B′ ∷ C.O ∷ []

  aᴹ : TF.Matrix (q * q) (q * L)
  aᴹ = headᴹ maps

  a′ᴹ : TF.Matrix (q * q) (q * L)
  a′ᴹ = headᴹ (tailᴹ maps)

  bᴹ : TF.Matrix (q * q) (q * L)
  bᴹ = headᴹ (tailᴹ (tailᴹ maps))

  b′ᴹ : TF.Matrix (q * q) (q * L)
  b′ᴹ = headᴹ (tailᴹ (tailᴹ (tailᴹ maps)))

  Oᴹ : TF.Matrix 1 (L * L)
  Oᴹ = headᴹ (tailᴹ (tailᴹ (tailᴹ (tailᴹ maps))))

  -- Leg a. A matching primary label evaluates to Diagonal.a-entry.
  a-hit : ∀ h v i ε →
    eval (aᴹ (combine h v) (combine h i)) ε ≈
      Diagonal.a-entry n (toℕ h) (ω i) (node i) ε (toℕ v)
  a-hit = V.a-hit

  -- A primary mismatch is the zero polynomial.
  a-miss : ∀ h h′ v i → h ≢ h′ → aᴹ (combine h v) (combine h′ i) ≈ₚ []
  a-miss = V.a-miss

  -- Leg a′.
  a′-hit : ∀ h v i ε →
    eval (a′ᴹ (combine h v) (combine h i)) ε ≈
      Diagonal.a′-entry n (toℕ h) (node i) ε (toℕ v)
  a′-hit = V.a′-hit

  a′-miss : ∀ h h′ v i → h ≢ h′ → a′ᴹ (combine h v) (combine h′ i) ≈ₚ []
  a′-miss = V.a′-miss

  -- Leg b, the same matrix read through Diagonal′.
  b-hit : ∀ k u i ε →
    eval (bᴹ (combine k u) (combine k i)) ε ≈
      Diagonal′.b-entry n (toℕ k) (ω i) (node i) ε (toℕ u)
  b-hit = V.b-hit

  b-miss : ∀ k k′ u i → k ≢ k′ → bᴹ (combine k u) (combine k′ i) ≈ₚ []
  b-miss = V.b-miss

  -- Leg b′.
  b′-hit : ∀ k u i ε →
    eval (b′ᴹ (combine k u) (combine k i)) ε ≈
      Diagonal′.b′-entry n (toℕ k) (node i) ε (toℕ u)
  b′-hit = V.b′-hit

  b′-miss : ∀ k k′ u i → k ≢ k′ → b′ᴹ (combine k u) (combine k′ i) ≈ₚ []
  b′-miss = V.b′-miss

  -- Leg O. Decoding the column recovers the centre polynomial.
  O-decoded : ∀ r i j →
    Oᴹ r (combine i j) ≡
      Centre.centrePoly (CentreMap.restrict {q} w) (node i) (node j)
  O-decoded = C.decoded
