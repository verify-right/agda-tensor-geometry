{-# OPTIONS --safe --without-K #-}
-- Flattening rank of a product of wires across a cut.
--
-- Let W₁, W₂ be wires of width m = suc n inside tensors with other legs (`Tensor.WireInside.wireT`), cut by masks
-- N₁, N₂ whose sides at the ends are (a₁, b₁), (a₂, b₂).  Multiplying the row legs and the column legs
-- leg by leg (`kronCut`) gives a tensor whose flattening rank is the product of the flattening ranks
-- (`Tensor.CutFlattenEquality.rank-flatten-kronCut-≡`, over a field), hence
--
--   rank (W₁ ⊗ W₂) = m ^ (sep a₁ b₁) * m ^ (sep a₂ b₂) = m ^ (sep a₁ b₁ + sep a₂ b₂)     (`rank-wire-product`),
--
-- m to the number of separated wires.  Any tensor S may replace the first factor (`rank-wire-times`), so
-- the statement for k wires follows by induction on k.
-- Source: head comment of `New/Seed/Main.lean`; multiplicativity: Horn and Johnson, Topics in Matrix
-- Analysis, Theorem 4.2.15, through `LinearAlgebra.KroneckerRank`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.WireProduct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (suc; _^_; _+_) renaming (_*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; _++_; _∷_; [])
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (trans; sym; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.CutFlattenEquality isField inverse nontrivial using (rank-flatten-kronCut-≡)
open import Tensor.WireInside isField inverse nontrivial using (wireT; shape; sides; rank-wire-inside)
open import Tensor.LegContractionRank isField inverse nontrivial using (view; rankCut)
open import Tensor.MaskShape using (Sel; Unsel)
open import Tensor.PartitionMask using (Mask)
open import Tensor.Legwise using (Zip)
open import Arithmetic.FourPointCondition using (sep)
private
  S = CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })
open import Tensor.Finite S using (Tensor)
open import Tensor.CutRankProduct S using (kronCut)

module _ {n} (r : List Bool) (N : Mask (shape (suc n) r)) {a b} (h : sides (suc n) r N ≡ (a ∷ b ∷ []))
  {ds es fs gs}
  (zl : Zip _×ₙ_ ds (Sel (shape (suc n) r) N) fs) (zr : Zip _×ₙ_ es (Unsel (shape (suc n) r) N) gs)
  (T : Tensor (ds ++ es)) where

  -- Multiplying any tensor by a wire multiplies the flattening rank by m ^ (sep a b).
  rank-wire-times :
    Solve.rank (flatten {fs} {gs} (kronCut zl zr T (view N (wireT (suc n) r))))
      ≡ Solve.rank (flatten {ds} {es} T) ×ₙ (suc n ^ sep a b)
  rank-wire-times = trans (rank-flatten-kronCut-≡ zl zr T (view N (wireT (suc n) r)))
    (cong (Solve.rank (flatten {ds} {es} T) ×ₙ_) (rank-wire-inside {n} r N a b h))

-- Two wires: m ^ (sep a₁ b₁) * m ^ (sep a₂ b₂), that is m ^ (sep a₁ b₁ + sep a₂ b₂).
module _ {n} (r₁ r₂ : List Bool) (N₁ : Mask (shape (suc n) r₁)) (N₂ : Mask (shape (suc n) r₂))
  {a₁ b₁ a₂ b₂} (h₁ : sides (suc n) r₁ N₁ ≡ (a₁ ∷ b₁ ∷ [])) (h₂ : sides (suc n) r₂ N₂ ≡ (a₂ ∷ b₂ ∷ []))
  {fs gs}
  (zl : Zip _×ₙ_ (Sel (shape (suc n) r₁) N₁) (Sel (shape (suc n) r₂) N₂) fs)
  (zr : Zip _×ₙ_ (Unsel (shape (suc n) r₁) N₁) (Unsel (shape (suc n) r₂) N₂) gs) where

  rank-wire-product :
    Solve.rank (flatten {fs} {gs} (kronCut zl zr (view N₁ (wireT (suc n) r₁)) (view N₂ (wireT (suc n) r₂))))
      ≡ (suc n ^ sep a₁ b₁) ×ₙ (suc n ^ sep a₂ b₂)
  rank-wire-product = trans
    (rank-flatten-kronCut-≡ zl zr (view N₁ (wireT (suc n) r₁)) (view N₂ (wireT (suc n) r₂)))
    (cong₂ _×ₙ_ (rank-wire-inside {n} r₁ N₁ a₁ b₁ h₁) (rank-wire-inside {n} r₂ N₂ a₂ b₂ h₂))

-- k wires.  `Wires n e T` says that T (row legs ds, column legs es) is a legwise product of at least one
-- wire of width suc n, whose cuts separate e wires in total.  Each step multiplies by one more wire
-- through `kronCut`, so the induction is that of `rank-wire-times`.
data Wires (n : ℕ) : ∀ ds es → ℕ → Tensor (ds ++ es) → Set where
  one : ∀ (r : List Bool) (N : Mask (shape (suc n) r)) {a b} → sides (suc n) r N ≡ (a ∷ b ∷ []) →
    Wires n (Sel (shape (suc n) r) N) (Unsel (shape (suc n) r) N) (sep a b) (view N (wireT (suc n) r))
  more : ∀ {ds es e} {T : Tensor (ds ++ es)} → Wires n ds es e T →
    ∀ (r : List Bool) (N : Mask (shape (suc n) r)) {a b} → sides (suc n) r N ≡ (a ∷ b ∷ []) →
    ∀ {fs gs} (zl : Zip _×ₙ_ ds (Sel (shape (suc n) r) N) fs) (zr : Zip _×ₙ_ es (Unsel (shape (suc n) r) N) gs) →
    Wires n fs gs (e + sep a b) (kronCut zl zr T (view N (wireT (suc n) r)))

-- The flattening rank of a product of wires is m to the number of separated wires.
rank-wires : ∀ {n ds es e} {T : Tensor (ds ++ es)} → Wires n ds es e T →
  Solve.rank (flatten {ds} {es} T) ≡ suc n ^ e
rank-wires {n} (one r N {a} {b} h) = rank-wire-inside {n} r N a b h
rank-wires {n} (more {ds} {es} {e} {T} w r N {a} {b} h zl zr) =
  trans (rank-wire-times {n} r N h zl zr T)
    (trans (cong (_×ₙ (suc n ^ sep a b)) (rank-wires w))
      (sym (NP.^-distribˡ-+-* (suc n) e (sep a b))))
