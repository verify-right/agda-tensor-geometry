{-# OPTIONS --safe --without-K #-}
-- Mayer–Vietoris for a chain of subgroups: the arrangement complex of A₀ ⊆ A₁ ⊆ ⋯ ⊆ A_{n−1} is exact in degree −1.
--
-- `Algebra.MayerVietoris` does two subgroups and `Algebra.NestedArrangement` three under a containment. For an
-- arbitrary family exactness fails (`checks/check_arrangement_exactness.py`: three lines in 𝔽₂² give dim H⁻¹ = 1),
-- so a hypothesis is needed; a monotone family is the natural one. `solve` takes elements aᵢ ∈ Aᵢ whose product is ε
-- and returns a chain g in the arrangement whose boundary at the singleton {i} is aᵢ: every degree −1 cycle bounds.
--
-- The proof is a recursion that merges the first two entries. With n ≥ 2 put
--     g (true ∷ true ∷ W) = atNone (a₀⁻¹) W,     g (true ∷ false ∷ W) = ε,     g (false ∷ V) = h V,
-- where h solves the smaller problem for the data (a₀ ∙ a₁, a₂, …, a_{n−1}) — a legitimate instance because
-- a₀ ∙ a₁ ∈ A₁ by monotonicity, and the product of the merged data is unchanged. The boundary recursion then gives
--     ∂g {0} = (a₀⁻¹ ∙ ε)⁻¹ = a₀,   ∂g {1} = a₀⁻¹ ∙ (a₀ ∙ a₁) = a₁,   ∂g {k+2} = ε ∙ a_{k+2}.
-- So the bounding chain is supported on the adjacent pairs {i, i+1} with values the inverse partial products
-- (a₀ ⋯ aᵢ)⁻¹, each of which lies in Aᵢ ∩ A_{i+1} = Aᵢ by monotonicity. This is the telescoping argument, organized
-- so that no sign bookkeeping for a cell at a general pair is needed: only the first coordinate is ever split.
--
-- Monotonicity is stated as transport along toℕ i ≤ toℕ j, which avoids indexing a successor inside `Fin n`.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.ChainArrangement {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Algebra.DeletionComplex G
  using (Chain; ∂; ∂-zero; ∂-cong; Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp; Within; none; single)

-- The chain concentrated at the empty subset.
atNone : A → ∀ {n} → Chain n
atNone x [] = x
atNone x (true ∷ V) = ε
atNone x (false ∷ V) = atNone x V

atNone-none : ∀ x {n} → atNone x (none {n}) ≡ x
atNone-none x {ℕ.zero} = P.refl
atNone-none x {ℕ.suc n} = atNone-none x {n}

-- Away from the empty subset the value is ε …
atNone-true : ∀ x {n} (V : Vec Bool n) (i : Fin n) → lookup V i ≡ true → atNone x V ≡ ε
atNone-true x (true ∷ V) i e = P.refl
atNone-true x (false ∷ V) (suc i) e = atNone-true x V i e

-- … so every value is x or ε.
atNone-cases : ∀ x {n} (V : Vec Bool n) → (atNone x V ≡ x) ⊎ (atNone x V ≡ ε)
atNone-cases x [] = inj₁ P.refl
atNone-cases x (true ∷ V) = inj₂ P.refl
atNone-cases x (false ∷ V) = atNone-cases x V

-- The product a₀ ∙ (a₁ ∙ (⋯)).
prod : ∀ {n} → (Fin n → A) → A
prod {ℕ.zero} a = ε
prod {ℕ.suc n} a = a zero ∙ prod (λ i → a (suc i))

private
  -- the zero chain has zero boundary
  zero-chain : ∀ {n} (V : Vec Bool n) → ∂ {n} (λ _ → ε) V ≈ ε
  zero-chain V = ∂-zero V

  Monotone : ∀ {p n} → (Fin n → Subgroup p) → Set _
  Monotone {p} {n} As = ∀ {x} (i j : Fin n) → toℕ i ℕ.≤ toℕ j → member (As i) x → member (As j) x

-- Every degree −1 cycle of a monotone arrangement bounds.
solve : ∀ {p n} (As : Fin n → Subgroup p) → Monotone As →
  (a : Fin n → A) → (∀ i → member (As i) (a i)) → prod a ≈ ε →
  Σ (Chain n) λ g → (∀ U → Within As U (g U)) × (∀ k → ∂ g (single k) ≈ a k)
solve {n = ℕ.zero} As mono a m cyc = (λ _ → ε) , (λ U i _ → ε-closed (As i)) , λ ()
solve {n = ℕ.suc ℕ.zero} As mono a m cyc =
  (λ _ → ε) , (λ U i _ → ε-closed (As i)) , boundary
  where
  a₀≈ε : a zero ≈ ε
  a₀≈ε = trans (sym (identityʳ (a zero))) cyc
  boundary : ∀ k → ∂ (λ _ → ε) (single k) ≈ a k
  boundary zero = trans (trans (⁻¹-cong (zero-chain [])) ε⁻¹≈ε) (sym a₀≈ε)
solve {p} {n = ℕ.suc (ℕ.suc n)} As mono a m cyc = g , support , boundary
  where
  -- the smaller problem: merge a₀ and a₁
  As′ : Fin (ℕ.suc n) → Subgroup p
  As′ i = As (suc i)

  mono′ : Monotone As′
  mono′ i j le = mono (suc i) (suc j) (s≤s le)

  a′ : Fin (ℕ.suc n) → A
  a′ zero = a zero ∙ a (suc zero)
  a′ (suc k) = a (suc (suc k))

  m′ : ∀ i → member (As′ i) (a′ i)
  m′ zero = ∙-closed (As (suc zero)) (mono zero (suc zero) z≤n (m zero)) (m (suc zero))
  m′ (suc k) = m (suc (suc k))

  cyc′ : prod a′ ≈ ε
  cyc′ = trans (∙-congʳ refl) (trans (assoc (a zero) (a (suc zero)) (prod (λ i → a (suc (suc i))))) cyc)

  rec = solve As′ mono′ a′ m′ cyc′
  h : Chain (ℕ.suc n)
  h = proj₁ rec

  g : Chain (ℕ.suc (ℕ.suc n))
  g (true ∷ true ∷ W) = atNone (a zero ⁻¹) W
  g (true ∷ false ∷ W) = ε
  g (false ∷ V) = h V

  -- support
  cell-member : ∀ (S : Subgroup p) → member S (a zero ⁻¹) → ∀ (W : Vec Bool n) → member S (atNone (a zero ⁻¹) W)
  cell-member S mx W with atNone-cases (a zero ⁻¹) W
  ... | inj₁ e = resp S (sym (reflexive e)) mx
  ... | inj₂ e = resp S (sym (reflexive e)) (ε-closed S)

  support : ∀ U → Within As U (g U)
  support (true ∷ true ∷ W) zero _ = cell-member (As zero) (⁻¹-closed (As zero) (m zero)) W
  support (true ∷ true ∷ W) (suc zero) _ =
    cell-member (As (suc zero)) (mono zero (suc zero) z≤n (⁻¹-closed (As zero) (m zero))) W
  support (true ∷ true ∷ W) (suc (suc i)) e =
    resp (As (suc (suc i))) (sym (reflexive (atNone-true (a zero ⁻¹) W i e))) (ε-closed (As (suc (suc i))))
  support (true ∷ false ∷ W) i _ = ε-closed (As i)
  support (false ∷ V) (suc i) e = proj₁ (proj₂ rec) V i e

  -- boundaries
  top : ∂ g (single zero) ≈ a zero
  top = trans (⁻¹-cong step) (⁻¹-involutive (a zero))
    where
    step : ∂ (λ W → g (true ∷ W)) (false ∷ none {n}) ≈ (a zero ⁻¹)
    step = trans (∙-cong (reflexive (atNone-none (a zero ⁻¹) {n})) (zero-chain (none {n}))) (identityʳ _)

  second : ∂ g (single (suc zero)) ≈ a (suc zero)
  second = trans (∙-cong (reflexive (atNone-none (a zero ⁻¹) {n})) (proj₂ (proj₂ rec) zero))
    (trans (sym (assoc (a zero ⁻¹) (a zero) (a (suc zero))))
      (trans (∙-congʳ (inverseˡ (a zero))) (identityˡ (a (suc zero)))))

  rest : ∀ k → ∂ g (single (suc (suc k))) ≈ a (suc (suc k))
  rest k = trans (identityˡ _) (proj₂ (proj₂ rec) (suc k))

  boundary : ∀ k → ∂ g (single k) ≈ a k
  boundary zero = top
  boundary (suc zero) = second
  boundary (suc (suc k)) = rest k
