{-# OPTIONS --safe --without-K #-}
-- Support-nonincreasing maps and distance transport.
--
-- Over a finite field, `wt v` is the Hamming weight (number of nonzero coordinates) and `wtM ψ` the weight of a
-- matrix. Contracting a product-code vector ψ (an n₁ × n₂ matrix) with a vector h̄ on the second factor,
-- P_h̄(ψ) = ψ h̄, never increases weight: wt (ψ h̄) ≤ #nonzero rows of ψ ≤ wtM ψ (`contract-weight`).
-- `distance-transport` is the general principle: a weight-nonincreasing map sending nontrivial elements to nontrivial
-- elements transports a distance lower bound back. With P_h̄ a chain map whose image detects nontriviality through a
-- dual logical witness (atg_11, Bravyi–Hastings §3), this gives d ≥ dᵢ for homological products; that instantiation
-- is not formalized here.
-- Reference: S. Bravyi, M. B. Hastings, "Homological product codes", STOC 2014, arXiv:1311.0885 (the projection
-- argument; exact lemma number still to be checked).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module QEC.SupportCalculus {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; Σ-syntax)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open import Lattice.IndicatorSum using (sumI; sumI-mono; sumI-≤; sumI-point)
import Presentation.RowComplement isField inverse nontrivial as RC
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#)

-- Hamming weight.
wt : ∀ {n} → Row n → ℕ
wt v = sumI (λ i → ¬? (v i ≟ 0#)) (λ _ → 1)

-- Rows that are not identically zero, and the weight of a matrix.
nonzero-row : ∀ {m n} → Matrix m n → Fin m → Set
nonzero-row ψ i = ¬ (∀ j → ψ i j ≡ 0#)

nonzero-row? : ∀ {m n} (ψ : Matrix m n) i → Dec (nonzero-row ψ i)
nonzero-row? ψ i = ¬? (all? (λ j → ψ i j ≟ 0#))

rows : ∀ {m n} → Matrix m n → ℕ
rows ψ = sumI (nonzero-row? ψ) (λ _ → 1)

wtM : ∀ {m n} → Matrix m n → ℕ
wtM ψ = sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → wt (ψ i))

-- A nonzero vector has positive weight.
wt-pos : ∀ {n} (v : Row n) → ¬ (∀ j → v j ≡ 0#) → 1 ≤ wt v
wt-pos v nz with any? (λ j → ¬? (v j ≟ 0#))
... | yes (j , vj) = sumI-point (λ i → ¬? (v i ≟ 0#)) (λ _ → 1) j vj
... | no none = ⊥-elim (nz (λ j → dec-zero j (v j ≟ 0#)))
  where
  dec-zero : ∀ j → Dec (v j ≡ 0#) → v j ≡ 0#
  dec-zero j (yes e) = e
  dec-zero j (no ne) = ⊥-elim (none (j , ne))

-- Contraction with h̄ does not increase weight.
contract-rows : ∀ {m n} (ψ : Matrix m n) (h : Row n) → wt (RC.apply ψ h) ≤ rows ψ
contract-rows ψ h = sumI-mono (λ i → ¬? (RC.apply ψ h i ≟ 0#)) (nonzero-row? ψ) (λ _ → 1)
  (λ i nz allz → nz (dot-zeroRow (ψ i) h allz))

rows-weight : ∀ {m n} (ψ : Matrix m n) → rows ψ ≤ wtM ψ
rows-weight ψ = ℕP.≤-trans (sumI-≤ (nonzero-row? ψ) (λ _ → 1) (λ i → wt (ψ i)) (λ i nz → wt-pos (ψ i) nz))
  (sumI-mono (nonzero-row? ψ) (λ _ → yes tt) (λ i → wt (ψ i)) (λ _ _ → tt))

contract-weight : ∀ {m n} (ψ : Matrix m n) (h : Row n) → wt (RC.apply ψ h) ≤ wtM ψ
contract-weight ψ h = ℕP.≤-trans (contract-rows ψ h) (rows-weight ψ)

-- Distance transport along weight-nonincreasing maps that preserve nontriviality.
distance-transport : ∀ {a b} {A : Set a} {B : Set b} (wtA : A → ℕ) (wtB : B → ℕ) (NA : A → Set) (NB : B → Set)
  (f : A → B) → (∀ x → NA x → NB (f x)) → (∀ x → wtB (f x) ≤ wtA x) →
  ∀ d → (∀ y → NB y → d ≤ wtB y) → ∀ x → NA x → d ≤ wtA x
distance-transport wtA wtB NA NB f pres mono d bound x nx = ℕP.≤-trans (bound (f x) (pres x nx)) (mono x)

------------------------------------------------------------------------
-- P_h̄ is a chain map: for ∂ψ = δ₁ ψ + ψ E (E = δ₂ᵀ, product differential on n₁ × n₂ matrices) and E h̄ = 0,
-- (∂ψ) h̄ = δ₁ (ψ h̄) (`contract-chain`). Hence cycles map to cycles (`contract-cycle`) and boundaries to boundaries
-- (`contract-boundary`).

open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open CommutativeRing Field using (_+_; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (cong₂)

∂ : ∀ {n₁ n₂} → Matrix n₁ n₁ → Matrix n₂ n₂ → Matrix n₁ n₂ → Matrix n₁ n₂
∂ D₁ E ψ i j = (D₁ ∙ ψ) i j + (ψ ∙ E) i j

contract-chain : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → ∀ i → RC.apply (∂ D₁ E ψ) h i ≡ RC.apply D₁ (RC.apply ψ h) i
contract-chain D₁ E ψ h Eh i = trans (dot-add-vec′ ((D₁ ∙ ψ) i) ((ψ ∙ E) i) h)
  (trans (cong₂ _+_ (sym (dot-dot (D₁ i) ψ h)) (trans (sym (dot-dot (ψ i) E h)) (trans (dot-cong (ψ i) Eh) (dot-zeroVec (ψ i))))) (+-identityʳ _))
  where
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  dot-add-vec′ : ∀ {k} (u v x : Row k) → dot (λ j → u j + v j) x ≡ dot u x + dot v x
  dot-add-vec′ u v x = trans (dot-sym _ x) (trans (dot-add-vec x u v) (cong₂ _+_ (dot-sym x u) (dot-sym x v)))

contract-cycle : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → (∀ i j → ∂ D₁ E ψ i j ≡ 0#) → ∀ i → RC.apply D₁ (RC.apply ψ h) i ≡ 0#
contract-cycle D₁ E ψ h Eh cyc i = trans (sym (contract-chain D₁ E ψ h Eh i)) (trans (dot-cong (∂ D₁ E ψ i) (λ _ → refl)) (dot-zeroRow (∂ D₁ E ψ i) h (cyc i)))

contract-boundary : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (χ ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → (∀ i j → ψ i j ≡ ∂ D₁ E χ i j) → ∀ i → RC.apply ψ h i ≡ RC.apply D₁ (RC.apply χ h) i
contract-boundary D₁ E χ ψ h Eh e i = trans (dot-cong′ h) (contract-chain D₁ E χ h Eh i)
  where
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  dot-cong′ : ∀ x → dot (ψ i) x ≡ dot (∂ D₁ E χ i) x
  dot-cong′ x = trans (dot-sym (ψ i) x) (trans (dot-cong x (e i)) (dot-sym x _))

-- Product distance lower bound, conditional on dual witnesses: if every nontrivial product cycle ψ has a cocycle h̄
-- of the second factor with ψ h̄ nontrivial in the first factor (`Witness`), and every nontrivial cycle of the first
-- factor has weight ≥ d₁, then every nontrivial product cycle has weight ≥ d₁. The existence of witnesses (from a
-- dual logical basis via Künneth) is not formalized here.
product-lower-bound : ∀ {n₁ n₂} (NT₁ : Row n₁ → Set) (NT : Matrix n₁ n₂ → Set) (d₁ : ℕ) →
  (∀ v → NT₁ v → d₁ ≤ wt v) →
  (Witness : ∀ ψ → NT ψ → Σ[ h ∈ Row n₂ ] NT₁ (RC.apply ψ h)) →
  ∀ ψ → NT ψ → d₁ ≤ wtM ψ
product-lower-bound NT₁ NT d₁ bound₁ witness ψ nt =
  let (h , nth) = witness ψ nt in ℕP.≤-trans (bound₁ _ nth) (contract-weight ψ h)
