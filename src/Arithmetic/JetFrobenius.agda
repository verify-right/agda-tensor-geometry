{-# OPTIONS --safe --without-K #-}
-- The jet pairing of multiplicity codes is a Frobenius form.
--
-- `Arithmetic.MultiplicityPairing` pairs polynomials by ⟨f, g⟩ = Λ (f · g), where Λ P = Σ_a Σ_{n<r} λ′ a n · jet_a^n P
-- is the top-coefficient functional of the node set: the Gram matrix in jet coordinates is
-- M (a,n) (a′,n′) = δ_{a a′} λ̄ a (n + n′), block diagonal because the jet algebra splits over the nodes, and Hankel
-- in each block because `MultiplicityPairing.block` evaluates the block as Λ_a of a product.
--
-- Once the pairing is written as Λ of a product, the Frobenius condition is associativity of multiplication:
--     `⟨⟩-assoc`  ⟨f · g, h⟩ ≈ ⟨f, g · h⟩,
--     `⟨⟩-sym`    ⟨f, g⟩ ≈ ⟨g, f⟩.
-- Together with the nondegeneracy proved in `Arithmetic.MultiplicityBoxDuality` (`box-dual`), this answers a question
-- left open in the symmetric-monoidal roadmap: the jet pairing is not merely a dual pair, it is a Frobenius form for
-- the multiplication of the jet algebra, with Λ as its trace functional. The compatible multiplication is the
-- ordinary product of polynomials; nothing further has to be invented, and no `FrobeniusMonoid` record is needed to
-- state the law.
--
-- The second Frobenius form in this development is ⟨A, B⟩ = tr (A · B) on matrices
-- (`Matrix.TracePairing` in agda-linear-algebra). Both are of the shape ⟨x, y⟩ = Λ (x · y) for a linear functional Λ,
-- which is the general reason a trace-like functional on an algebra gives an associative form.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.JetFrobenius {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; sym; trans)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Polynomial.ListRing R using (Poly; _*ₚ_; _≈ₚ_; *-assoc; *-comm; ≈-sym)
import Arithmetic.MultiplicityPairing R as MP

module _ (s r : ℕ) (node : Fin s → Carrier) (λ′ : Fin s → Fin r → Carrier) where

  private
    Λ = MP.Λ s r node λ′
    Λ-cong = MP.Λ-cong s r node λ′

  ⟨_,_⟩ : Poly → Poly → Carrier
  ⟨ f , g ⟩ = Λ (f *ₚ g)

  -- The Frobenius condition.
  ⟨⟩-assoc : ∀ f g h → ⟨ f *ₚ g , h ⟩ ≈ ⟨ f , g *ₚ h ⟩
  ⟨⟩-assoc f g h = Λ-cong (*-assoc f g h)

  ⟨⟩-sym : ∀ f g → ⟨ f , g ⟩ ≈ ⟨ g , f ⟩
  ⟨⟩-sym f g = Λ-cong (*-comm f g)
