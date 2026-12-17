{-# OPTIONS --safe --without-K #-}
-- Constructive generalized Chinese remainder theorem for subgroups A₀,…,A_n of an abelian group.
--
-- Data: v₀,…,v_n with pairwise compatibility vᵢ − vⱼ ∈ Aᵢ + Aⱼ, given by explicit decompositions (`Compat`).
-- Hypothesis `DualDist` (recursive, constructive): an element of ⋂_{i≥1} (Aᵢ + A₀), given with its decompositions,
-- is decomposed as d + b with d ∈ ⋂_{i≥1} Aᵢ and b ∈ A₀; the same for A₁,…,A_n.
-- This is the law ⋂ᵢ (Aᵢ + A₀) = (⋂ᵢ Aᵢ) + A₀ with witnesses; it holds when the Aᵢ generate a distributive lattice,
-- and for pairwise comaximal ideals it is the classical CRT.
-- `glue`: there is w with w − vᵢ ∈ Aᵢ for all i.
-- Proof: glue v₁,…,v_n to w′ by induction; x = w′ − v₀ lies in every Aᵢ + A₀ (i ≥ 1), so x = d + b;
-- then w = w′ − d.
-- The obstruction without the hypothesis is the class of (vⱼ − vᵢ) in the first cohomology of the
-- sum complex [Maszczyk, Corollary 5](https://arxiv.org/abs/0811.3997).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.LinearCRT {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.DeletionComplex G using (Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Unit.Polymorphic using (⊤)
open import Level using (Level; _⊔_)
import Data.Product.Base

private
  -- (x − y) + (y − z) = x − z
  telescope : ∀ x y z → (x ∙ y ⁻¹) ∙ (y ∙ z ⁻¹) ≈ x ∙ z ⁻¹
  telescope x y z = trans (assoc x (y ⁻¹) (y ∙ z ⁻¹))
    (∙-congˡ (trans (sym (assoc (y ⁻¹) y (z ⁻¹))) (trans (∙-congʳ (inverseˡ y)) (identityˡ (z ⁻¹)))))

  -- (p + q) + r = (p + r) + q
  swap : ∀ p q r → (p ∙ q) ∙ r ≈ (p ∙ r) ∙ q
  swap p q r = trans (assoc p q r) (trans (∙-congˡ (comm q r)) (sym (assoc p r q)))

  -- (d + b) − d = b
  cancel : ∀ d b → (d ∙ b) ∙ d ⁻¹ ≈ b
  cancel d b = trans (swap d b (d ⁻¹)) (trans (∙-congʳ (inverseʳ d)) (identityˡ b))

module _ {p : Level} where
  Compat : ∀ {n} → (Fin n → Subgroup p) → (Fin n → A) → Set (c ⊔ ℓ ⊔ p)
  Compat As v = ∀ i j → Σ[ a ∈ A ] Σ[ b ∈ A ] (member (As i) a × member (As j) b × (v i ∙ v j ⁻¹) ≈ (a ∙ b))

  DualDist : ∀ n → (Fin (suc n) → Subgroup p) → Set (c ⊔ ℓ ⊔ p)
  DualDist zero As = ⊤
  DualDist (suc n) As =
    (∀ x → (∀ i → Σ[ a ∈ A ] Σ[ b ∈ A ] (member (As (suc i)) a × member (As zero) b × x ≈ a ∙ b)) →
      Σ[ d ∈ A ] Σ[ b ∈ A ] ((∀ i → member (As (suc i)) d) × member (As zero) b × x ≈ d ∙ b))
    × DualDist n (λ i → As (suc i))

  glue : ∀ {n} (As : Fin (suc n) → Subgroup p) → DualDist n As → (v : Fin (suc n) → A) → Compat As v →
    Σ[ w ∈ A ] (∀ i → member (As i) (w ∙ v i ⁻¹))
  glue {zero} As _ v _ = v zero , λ { zero → resp (As zero) (sym (inverseʳ (v zero))) (ε-closed (As zero)) }
  glue {suc n} As (decomp , rest) v compat = w′ ∙ d ⁻¹ , fits
    where
    sub = glue (λ i → As (suc i)) rest (λ i → v (suc i)) (λ i j → compat (suc i) (suc j))
    w′ = Data.Product.Base.proj₁ sub
    w′-fits = Data.Product.Base.proj₂ sub
    x = w′ ∙ v zero ⁻¹

    pieces : ∀ i → Σ[ a ∈ A ] Σ[ b ∈ A ] (member (As (suc i)) a × member (As zero) b × x ≈ a ∙ b)
    pieces i with compat (suc i) zero
    ... | a , b , a∈ , b∈ , e =
      (w′ ∙ v (suc i) ⁻¹) ∙ a , b , ∙-closed (As (suc i)) (w′-fits i) a∈ , b∈ ,
      trans (sym (telescope w′ (v (suc i)) (v zero)))
            (trans (∙-congˡ e) (sym (assoc (w′ ∙ v (suc i) ⁻¹) a b)))

    split = decomp x pieces
    d = Data.Product.Base.proj₁ split
    b = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ split)
    d∈ = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ split))
    b∈ = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ split)))
    x≈ = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ (Data.Product.Base.proj₂ split)))

    fits : ∀ i → member (As i) ((w′ ∙ d ⁻¹) ∙ v i ⁻¹)
    fits zero = resp (As zero) (sym (trans (swap w′ (d ⁻¹) (v zero ⁻¹)) (trans (∙-congʳ x≈) (cancel d b)))) b∈
    fits (suc i) = resp (As (suc i)) (sym (swap w′ (d ⁻¹) (v (suc i) ⁻¹)))
      (∙-closed (As (suc i)) (w′-fits i) (⁻¹-closed (As (suc i)) (d∈ i)))
