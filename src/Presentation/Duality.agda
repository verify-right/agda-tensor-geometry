{-# OPTIONS --safe --without-K #-}
-- Annihilator duality for positive primitive images.
--
-- Let R : m × n, S : s × n and K_R the kernel generators of R. The image of ker R under S,
--     S(ker R) = {z | ∃ x. R x = 0 ∧ S x = z},
-- is the column space of M = S·K_R. Let N = K(Mᵀ) be the kernel generators of Mᵀ. Then
--     z ∈ S(ker R)  ⇔  Nᵀ z = 0.                                   (`pp-image⇒annihilated`, `annihilated⇒pp-image`)
-- So the existential formula has an equivalent system of equations Nᵀ z = 0 ("kernel presentation
-- of the image"). The proof uses `LinearAlgebra.Factorization.alternative` on Mᵀ: either z is
-- a combination of the rows of Mᵀ (z = M F, so x = K_R F is a witness), or a vector v with
-- Mᵀ v = 0 and z·v ≠ 0 exists; but v = N c by `generators-span`, so z·v = (Nᵀ z)·c = 0.
-- Conversely Nᵀ M = (Mᵀ N)ᵀ = 0. The dimension of S(ker R) is rank M = rank [R;S] − rank R
-- (`Presentation.KernelRestriction.rank-stack`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.Duality {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve; Kernel; _≐_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; dot-sym)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
open import LinearAlgebra.Factorization isField _≟_ inverse using (alternative; comb)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open CommutativeRing Field using (0#; zeroˡ) renaming (_*_ to _⋆_)

private
  dot-zeroRow : ∀ {n} (r y : Row n) → (∀ j → r j ≡ 0#) → dot r y ≡ 0#
  dot-zeroRow {n} r y z = trans (sum-cong-≋ {n} (λ j → trans (cong (_⋆ y j) (z j)) (zeroˡ _))) (zeros n)

module _ {m s n : ℕ} (R : Matrix m n) (S : Matrix s n) where
  private
    KR = K R
    M : Matrix s (Solve.nullity R)
    M = S ∙ KR
    MT = M ᵀ
    N = K MT

  -- The annihilator of S(ker R): the rows of Nᵀ.
  annihilator : Matrix (Solve.nullity MT) s
  annihilator = N ᵀ

  pp-image⇒annihilated : ∀ z → (Σ (Row n) λ x → Kernel R x × (∀ i → dot (S i) x ≡ z i)) → Kernel annihilator z
  pp-image⇒annihilated z (x , kR , sz) k = trans (dot-cong colN z≡) (trans (dot-dot colN M y) (dot-zeroRow _ y zero-entry))
    where
    colN : Row s
    colN i = N i k
    y : Row (Solve.nullity R)
    y l = dot (Coord R l) x
    span : ∀ j → dot (KR j) y ≡ x j
    span = generators-span R x kR
    z≡ : ∀ i → z i ≡ dot (M i) y
    z≡ i = trans (sym (sz i)) (trans (dot-cong (S i) (λ j → sym (span j))) (sym (Product.assoc S KR i y)))
    zero-entry : ∀ j → dot colN (λ i → M i j) ≡ 0#
    zero-entry j = trans (dot-sym colN (λ i → M i j)) (kernel-generators MT j k)

  annihilated⇒pp-image : ∀ z → Kernel annihilator z → Σ (Row n) λ x → Kernel R x × (∀ i → dot (S i) x ≡ z i)
  annihilated⇒pp-image z ann with alternative MT z
  ... | inj₁ (F , eq) = x , kx , sx
    where
    x : Row n
    x l = dot (KR l) F
    kx : Kernel R x
    kx i = trans (sym (Product.assoc R KR i F)) (dot-zeroRow _ F (kernel-generators R i))
    sx : ∀ i → dot (S i) x ≡ z i
    sx i = trans (sym (Product.assoc S KR i F)) (trans (dot-sym (M i) F) (sym (eq i)))
  ... | inj₂ (v , kv , sep) = ⊥-elim (sep zv)
    where
    c : Row _
    c i = dot (Coord MT i) v
    gs : ∀ j → dot (N j) c ≡ v j
    gs = generators-span MT v kv
    zv : dot z v ≡ 0#
    zv = trans (dot-cong z (λ j → sym (gs j))) (trans (dot-dot z N c) (dot-zeroRow _ c (λ k → trans (dot-sym z (λ j → N j k)) (ann k))))
