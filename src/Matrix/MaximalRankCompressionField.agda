{-# OPTIONS --safe --without-K #-}
-- Compression of a space of matrices of bounded rank, over a field K with at least r+2 distinct nodes.
--
-- A = diag(I_r, 0) ∈ K^{(r+s)×(r+t)} and B ∈ K^{(r+s)×(r+t)}. Suppose that for r+2 distinct τ ∈ K every bordered
-- (r+1)-minor of A + τB (rows {1..r} ∪ {r+i}, columns {1..r} ∪ {r+j}) vanishes. This is what a linear space of
-- matrices of rank ≤ r containing A and B gives (all (r+1)-minors vanish on the whole space).
--   * `bordered-coeff` / `bordered-zero` (`Matrix.BorderedMinor`) give B(r+i, r+j) = 0, i.e. B₂₂ = 0 (`B22-zero`);
--   * so B = [[B₁₁, B₁₂], [B₂₁, 0]] (`normal-form`) and `compress : SF (r+r) 0 B`: B is a sum of two matrices of rank ≤ r
--     (`Matrix.MaximalRankCompression.blocks`).
-- The hypothesis |K| ≥ r+2 is necessary: see `Matrix.MaximalRankCompressionExample.F2.evaluate-fails` (r = 2, K = 𝔽₂).
-- The rows (r+i, 1..r) are in a fixed order, which changes a minor by a sign only.
-- Reference: H. Flanders, On spaces of linear transformations with bounded rank, J. London Math. Soc. 37 (1962) 10-16.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Matrix.MaximalRankCompressionField {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Ring)
open import Matrix.BorderedMinor isField _≟_ inverse 1≢0 using (bordered-zero; sep-of-distinct)
open import Polynomial.UnitNodeVanishing Ring using (Sep)
open import Matrix.Base (CommutativeRing.semiring Ring) using () renaming (Matrix to KMatrix; I to Iᴷ)
import Matrix.Determinant Ring as DK
open import Matrix.BlockCat (CommutativeRing.semiring Ring) using (hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.MaximalRankCompression Ring using (normal; blocks)
open import Matrix.SparseFactor Ring using (SF)
import Matrix.SparseFactor Ring as SF
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Relation.Binary.PropositionalEquality as P

private
  Z : ∀ {a b} → KMatrix a b
  Z _ _ = 𝟘

-- A = diag(I_r, 0).
diag : ∀ {r s t} → KMatrix (r ℕ.+ s) (r ℕ.+ t)
diag {r} {s} {t} = normal (Iᴷ {r}) (Z {r} {t}) (Z {s} {r})

-- The rows (r+i), 1..r and the columns (r+j), 1..r.
rows : ∀ {r s} → Fin s → Fin (suc r) → Fin (r ℕ.+ s)
rows {r} {s} i Fin.zero = r ↑ʳ i
rows {r} {s} i (Fin.suc a) = a ↑ˡ s

cols : ∀ {r t} → Fin t → Fin (suc r) → Fin (r ℕ.+ t)
cols {r} {t} j Fin.zero = r ↑ʳ j
cols {r} {t} j (Fin.suc b) = b ↑ˡ t

module _ {r s t : ℕ} (B : KMatrix (r ℕ.+ s) (r ℕ.+ t)) where

  -- Bordered minors of A + τB at the nodes ns vanish.
  Vanishes : List A → Set
  Vanishes ns = ∀ (i : Fin s) (j : Fin t) →
    All (λ τ → DK.det (λ u v → diag {r} {s} {t} (rows i u) (cols j v) ⊕ (τ ⊗ B (rows i u) (cols j v))) ≡ 𝟘) ns

  -- The lower right block of B vanishes.
  B22-zero : ∀ ns → Sep ns → length ns ≡ suc (suc r) → Vanishes ns → ∀ i j → B (r ↑ʳ i) (r ↑ʳ j) ≡ 𝟘
  B22-zero ns sep len van i j = bordered-zero (λ u v → diag {r} {s} {t} (rows i u) (cols j v)) (λ u v → B (rows i u) (cols j v))
    hz hl hI ns sep len (van i j)
    where
    T = hcat (Iᴷ {r}) (Z {r} {t})
    Bt = hcat (Z {s} {r}) (Z {s} {t})
    hz : ∀ v → diag {r} {s} {t} (r ↑ʳ i) (cols j v) ≡ 𝟘
    hz Fin.zero = P.trans (vcat-↑ʳ T Bt i (r ↑ʳ j)) (hcat-↑ʳ (Z {s} {r}) (Z {s} {t}) i j)
    hz (Fin.suc b) = P.trans (vcat-↑ʳ T Bt i (b ↑ˡ t)) (hcat-↑ˡ (Z {s} {r}) (Z {s} {t}) i b)
    hl : ∀ a → diag {r} {s} {t} (a ↑ˡ s) (r ↑ʳ j) ≡ 𝟘
    hl a = P.trans (vcat-↑ˡ T Bt a (r ↑ʳ j)) (hcat-↑ʳ (Iᴷ {r}) (Z {r} {t}) a j)
    hI : ∀ a b → diag {r} {s} {t} (a ↑ˡ s) (b ↑ˡ t) ≡ Iᴷ a b
    hI a b = P.trans (vcat-↑ˡ T Bt a (b ↑ˡ t)) (hcat-↑ˡ (Iᴷ {r}) (Z {r} {t}) a b)

  -- Hence B = [[B₁₁, B₁₂], [B₂₁, 0]].
  B₁₁ : KMatrix r r
  B₁₁ a b = B (a ↑ˡ s) (b ↑ˡ t)
  B₁₂ : KMatrix r t
  B₁₂ a j = B (a ↑ˡ s) (r ↑ʳ j)
  B₂₁ : KMatrix s r
  B₂₁ i b = B (r ↑ʳ i) (b ↑ˡ t)

  normal-form : (∀ i j → B (r ↑ʳ i) (r ↑ʳ j) ≡ 𝟘) → ∀ x y → B x y ≡ normal B₁₁ B₁₂ B₂₁ x y
  normal-form z x y = fin-cases r s (λ x → B x y ≡ normal B₁₁ B₁₂ B₂₁ x y)
    (λ a → fin-cases r t (λ y → B (a ↑ˡ s) y ≡ normal B₁₁ B₁₂ B₂₁ (a ↑ˡ s) y)
      (λ b → P.sym (P.trans (vcat-↑ˡ (hcat B₁₁ B₁₂) (hcat B₂₁ Z) a (b ↑ˡ t)) (hcat-↑ˡ B₁₁ B₁₂ a b)))
      (λ j → P.sym (P.trans (vcat-↑ˡ (hcat B₁₁ B₁₂) (hcat B₂₁ Z) a (r ↑ʳ j)) (hcat-↑ʳ B₁₁ B₁₂ a j))) y)
    (λ i → fin-cases r t (λ y → B (r ↑ʳ i) y ≡ normal B₁₁ B₁₂ B₂₁ (r ↑ʳ i) y)
      (λ b → P.sym (P.trans (vcat-↑ʳ (hcat B₁₁ B₁₂) (hcat B₂₁ Z) i (b ↑ˡ t)) (hcat-↑ˡ B₂₁ Z i b)))
      (λ j → P.trans (z i j) (P.sym (P.trans (vcat-↑ʳ (hcat B₁₁ B₁₂) (hcat B₂₁ Z) i (r ↑ʳ j)) (hcat-↑ʳ B₂₁ Z i j)))) y) x

  -- compress: B is a sum of two matrices of rank ≤ r.
  compress : ∀ ns → Sep ns → length ns ≡ suc (suc r) → Vanishes ns → SF (r ℕ.+ r) 0 B
  compress ns sep len van = record { S = SF.S X ; U = SF.U X ; V = SF.V X ; L = SF.L X ; bud = SF.bud X ; off = SF.off X ; eq = λ x y → P.trans (normal-form (B22-zero ns sep len van) x y) (SF.eq X x y) }
    where X = blocks B₁₁ B₁₂ B₂₁
