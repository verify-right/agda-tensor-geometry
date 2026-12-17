{-# OPTIONS --safe --without-K #-}
-- Degree −1 homology of the arrangement complex of three subgroups A, B, C of an abelian group:
--   H⁻¹ ≅ D = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C)).
-- The complex in degrees −2 → −1 → 0 (the signs of `Algebra.DeletionComplex` at singletons,
-- checked against `∂` in `Agreement`):
--   d₂(x, y, z) = (−(x + y), x − z, y + z)   for x ∈ A∩B, y ∈ A∩C, z ∈ B∩C,
--   d₁(a, b, c) = a + b + c.
-- The map Z₁ → D, (a, b, c) ↦ a, is onto A ∩ (B + C) (`cycle-component`, `component-cycle`),
-- and a cycle is a boundary exactly when a ∈ (A∩B) + (A∩C) (`boundary⇔`). Hence H⁻¹ ≅ D.
-- Reference: the three-subspace defect and intersection chains, Maszczyk, arXiv:0811.3997, §2.1.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.ThreeSubspaceHomology {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to X)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.Properties.Group group using (⁻¹-involutive)
open import Algebra.DeletionComplex G using (Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Level using (_⊔_)
open import Relation.Binary.Reasoning.Setoid setoid

private
  inv-∙ : ∀ x y → (x ∙ y) ⁻¹ ≈ x ⁻¹ ∙ y ⁻¹
  inv-∙ x y = sym (⁻¹-∙-comm x y)

  cancel : ∀ x y → x ⁻¹ ∙ (x ∙ y) ≈ y
  cancel x y = trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseˡ x)) (identityˡ y))

  -- From a ∙ b ∙ c ≈ ε: c ≈ a⁻¹ ∙ b⁻¹ and a ≈ b⁻¹ ∙ c⁻¹.
  solve-last : ∀ {a b c} → (a ∙ b) ∙ c ≈ ε → c ≈ (a ∙ b) ⁻¹
  solve-last {a} {b} {c} e = begin
    c                          ≈⟨ sym (identityˡ c) ⟩
    ε ∙ c                      ≈⟨ ∙-congʳ (sym (inverseˡ (a ∙ b))) ⟩
    ((a ∙ b) ⁻¹ ∙ (a ∙ b)) ∙ c ≈⟨ assoc _ _ _ ⟩
    (a ∙ b) ⁻¹ ∙ ((a ∙ b) ∙ c) ≈⟨ ∙-congˡ e ⟩
    (a ∙ b) ⁻¹ ∙ ε             ≈⟨ identityʳ _ ⟩
    (a ∙ b) ⁻¹                 ∎

module _ {p} (A B C : Subgroup p) where
  In : Subgroup p → X → Set p
  In S x = member S x

  Cycle : X → X → X → Set (p ⊔ ℓ)
  Cycle a b c = In A a × In B b × In C c × ((a ∙ b) ∙ c ≈ ε)

  d₂ : X → X → X → X × X × X
  d₂ x y z = (x ∙ y) ⁻¹ , x ∙ z ⁻¹ , y ∙ z

  d₁∘d₂ : ∀ x y z → let (a , b , c) = d₂ x y z in (a ∙ b) ∙ c ≈ ε
  d₁∘d₂ x y z = begin
    ((x ∙ y) ⁻¹ ∙ (x ∙ z ⁻¹)) ∙ (y ∙ z)          ≈⟨ ∙-congʳ (∙-congʳ (inv-∙ x y)) ⟩
    ((x ⁻¹ ∙ y ⁻¹) ∙ (x ∙ z ⁻¹)) ∙ (y ∙ z)       ≈⟨ ∙-congʳ (swap-mid (x ⁻¹) (y ⁻¹) x (z ⁻¹)) ⟩
    ((x ⁻¹ ∙ x) ∙ (y ⁻¹ ∙ z ⁻¹)) ∙ (y ∙ z)       ≈⟨ ∙-congʳ (trans (∙-congʳ (inverseˡ x)) (identityˡ _)) ⟩
    (y ⁻¹ ∙ z ⁻¹) ∙ (y ∙ z)                      ≈⟨ ∙-congʳ (⁻¹-∙-comm y z) ⟩
    (y ∙ z) ⁻¹ ∙ (y ∙ z)                         ≈⟨ inverseˡ _ ⟩
    ε                                            ∎
    where
    swap-mid : ∀ a b x y → (a ∙ b) ∙ (x ∙ y) ≈ (a ∙ x) ∙ (b ∙ y)
    swap-mid a b x y = begin
      (a ∙ b) ∙ (x ∙ y) ≈⟨ assoc a b (x ∙ y) ⟩
      a ∙ (b ∙ (x ∙ y)) ≈⟨ ∙-congˡ (sym (assoc b x y)) ⟩
      a ∙ ((b ∙ x) ∙ y) ≈⟨ ∙-congˡ (∙-congʳ (comm b x)) ⟩
      a ∙ ((x ∙ b) ∙ y) ≈⟨ ∙-congˡ (assoc x b y) ⟩
      a ∙ (x ∙ (b ∙ y)) ≈⟨ sym (assoc a x (b ∙ y)) ⟩
      (a ∙ x) ∙ (b ∙ y) ∎

  -- a lies in A ∩ (B + C).
  InSum : Subgroup p → Subgroup p → X → Set (p ⊔ c ⊔ ℓ)
  InSum S T a = ∃ λ s → ∃ λ t → In S s × In T t × a ≈ s ∙ t

  cycle-component : ∀ {a b c} → Cycle a b c → In A a × InSum B C a
  cycle-component {a} {b} {c} (ma , mb , mc , e) = ma , b ⁻¹ , c ⁻¹ , ⁻¹-closed B mb , ⁻¹-closed C mc ,
    trans (solve-first) (inv-∙ b c)
    where
    solve-first : a ≈ (b ∙ c) ⁻¹
    solve-first = solve-last (trans (trans (assoc b c a) (comm b (c ∙ a))) (trans (trans (∙-congʳ (comm c a)) (assoc a c b))
      (trans (∙-congˡ (comm c b)) (trans (sym (assoc a b c)) e))))

  component-cycle : ∀ {a} → In A a → InSum B C a → ∃ λ b → ∃ λ c → Cycle a b c
  component-cycle {a} ma (s , t , ms , mt , e) = s ⁻¹ , t ⁻¹ , ma , ⁻¹-closed B ms , ⁻¹-closed C mt , (begin
    (a ∙ s ⁻¹) ∙ t ⁻¹      ≈⟨ assoc _ _ _ ⟩
    a ∙ (s ⁻¹ ∙ t ⁻¹)      ≈⟨ ∙-cong e (⁻¹-∙-comm s t) ⟩
    (s ∙ t) ∙ (s ∙ t) ⁻¹   ≈⟨ inverseʳ _ ⟩
    ε                      ∎)

  -- A boundary of degree −2 chains with components in the pairwise intersections.
  Boundary : X → X → X → Set (p ⊔ c ⊔ ℓ)
  Boundary a b c = ∃ λ x → ∃ λ y → ∃ λ z →
    (In A x × In B x) × (In A y × In C y) × (In B z × In C z) ×
    (a ≈ proj₁ (d₂ x y z)) × (b ≈ proj₁ (proj₂ (d₂ x y z))) × (c ≈ proj₂ (proj₂ (d₂ x y z)))

  -- a ∈ (A∩B) + (A∩C).
  InPairs : X → Set (p ⊔ c ⊔ ℓ)
  InPairs a = ∃ λ u → ∃ λ v → (In A u × In B u) × (In A v × In C v) × a ≈ u ∙ v

  boundary⇔ : ∀ {a b c} → Cycle a b c → Boundary a b c ⇔ InPairs a
  boundary⇔ {a} {b} {c} (ma , mb , mc , e) = mk⇔ to from
    where
    to : Boundary a b c → InPairs a
    to (x , y , z , (xa , xb) , (ya , yc) , _ , ea , _ , _) =
      x ⁻¹ , y ⁻¹ , (⁻¹-closed A xa , ⁻¹-closed B xb) , (⁻¹-closed A ya , ⁻¹-closed C yc) , trans ea (inv-∙ x y)
    from : InPairs a → Boundary a b c
    from (u , v , (ua , ub) , (va , vc) , ea) =
      u ⁻¹ , v ⁻¹ , z , (⁻¹-closed A ua , ⁻¹-closed B ub) , (⁻¹-closed A va , ⁻¹-closed C vc) ,
        (zB , zC) , first , second , third
      where
      z = b ⁻¹ ∙ u ⁻¹
      -- c ≈ (a ∙ b)⁻¹ ≈ ((u ∙ v) ∙ b)⁻¹, so c ∙ v ≈ b⁻¹ ∙ u⁻¹.
      c≈ : c ≈ (v ⁻¹ ∙ b ⁻¹) ∙ u ⁻¹
      c≈ = begin
        c                       ≈⟨ solve-last e ⟩
        (a ∙ b) ⁻¹              ≈⟨ ⁻¹-cong (∙-congʳ ea) ⟩
        ((u ∙ v) ∙ b) ⁻¹        ≈⟨ inv-∙ _ _ ⟩
        (u ∙ v) ⁻¹ ∙ b ⁻¹       ≈⟨ ∙-congʳ (inv-∙ u v) ⟩
        (u ⁻¹ ∙ v ⁻¹) ∙ b ⁻¹    ≈⟨ ∙-congʳ (comm _ _) ⟩
        (v ⁻¹ ∙ u ⁻¹) ∙ b ⁻¹    ≈⟨ assoc _ _ _ ⟩
        v ⁻¹ ∙ (u ⁻¹ ∙ b ⁻¹)    ≈⟨ ∙-congˡ (comm _ _) ⟩
        v ⁻¹ ∙ (b ⁻¹ ∙ u ⁻¹)    ≈⟨ sym (assoc _ _ _) ⟩
        (v ⁻¹ ∙ b ⁻¹) ∙ u ⁻¹    ∎
      third : c ≈ v ⁻¹ ∙ z
      third = trans c≈ (assoc _ _ _)
      zB : In B z
      zB = ∙-closed B (⁻¹-closed B mb) (⁻¹-closed B ub)
      zC : In C z
      zC = resp C (trans (∙-congˡ third) (trans (∙-congʳ (sym (⁻¹-involutive v))) (cancel (v ⁻¹) z)))
             (∙-closed C vc mc)
      first : a ≈ (u ⁻¹ ∙ v ⁻¹) ⁻¹
      first = trans ea (trans (∙-cong (sym (⁻¹-involutive u)) (sym (⁻¹-involutive v))) (⁻¹-∙-comm _ _))
      second : b ≈ u ⁻¹ ∙ z ⁻¹
      second = sym (trans (∙-congˡ (trans (inv-∙ (b ⁻¹) (u ⁻¹))
        (trans (∙-cong (⁻¹-involutive b) (⁻¹-involutive u)) (comm b u)))) (cancel u b))

-- Agreement with the recursive boundary of `Algebra.DeletionComplex` at the singletons.
module Agreement where
  open import Data.Bool.Base using (Bool; true; false)
  open import Data.Vec.Base using (Vec; []; _∷_)
  open import Algebra.DeletionComplex G using (Chain; ∂)
  open import Algebra.Properties.Group group using (ε⁻¹≈ε)

  pairs : X → X → X → Chain 3
  pairs x y z (true ∷ true ∷ false ∷ []) = x
  pairs x y z (true ∷ false ∷ true ∷ []) = y
  pairs x y z (false ∷ true ∷ true ∷ []) = z
  pairs x y z _ = ε

  at-A : ∀ x y z → ∂ (pairs x y z) (true ∷ false ∷ false ∷ []) ≈ (x ∙ y) ⁻¹
  at-A x y z = ⁻¹-cong (∙-congˡ (identityʳ y))

  at-B : ∀ x y z → ∂ (pairs x y z) (false ∷ true ∷ false ∷ []) ≈ x ∙ z ⁻¹
  at-B x y z = ∙-congˡ (⁻¹-cong (identityʳ z))

  at-C : ∀ x y z → ∂ (pairs x y z) (false ∷ false ∷ true ∷ []) ≈ y ∙ z
  at-C x y z = ∙-congˡ (trans (∙-congˡ ε⁻¹≈ε) (identityʳ z))
