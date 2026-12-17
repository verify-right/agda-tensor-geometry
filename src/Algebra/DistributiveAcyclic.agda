{-# OPTIONS --safe --without-K #-}
-- Distributive arrangements have no homology in negative degrees.
--
-- Setting: an abelian group G, an ambient subgroup X and subgroups A₀,…,A_{n−1}. An arrangement chain assigns to
-- each U ⊆ {0,…,n−1} an element of X ∩ ⋂_{i∈U} Aᵢ (`In`); ∂ is the signed deletion boundary of
-- `Algebra.DeletionComplex`.
--
-- Hypothesis `Dist X As` (recursive, constructive):
--   * decomposition: if x ∈ X ∩ A₀ and x = Σᵢ bᵢ with bᵢ ∈ X ∩ A_{i+1}, then x = Σᵢ aᵢ with aᵢ ∈ X ∩ A₀ ∩ A_{i+1}
--     (the distributive law A₀ ∩ Σ Aᵢ = Σ (A₀ ∩ Aᵢ) inside X, with an explicit decomposition);
--   * `Dist (X ∩ A₀) (A₀ ∩ A_{i+1})ᵢ` and `Dist X (A_{i+1})ᵢ`.
-- For subspaces of a finite-dimensional space this holds when the Aᵢ generate a distributive lattice.
--
-- `acyclic`: every arrangement cycle c with c(∅) = 0 is the boundary of an arrangement chain.
-- Proof (induction on n; no long exact sequence). Split c by membership of 0: c_t(W) = c(0 ∪ W), c_f(W) = c(W).
--   1. c_t is a cycle of the restricted arrangement (X ∩ A₀; A₀ ∩ A_{i+1}). Its value at ∅ is −Σ c_f({i}), so the
--      decomposition rewrites it as Σ aᵢ with aᵢ ∈ A₀ ∩ A_{i+1}; s = singletons a has ∂s = Σa at ∅ and 0 elsewhere.
--   2. c_t − ∂s vanishes at ∅, so by induction c_t − ∂s = ∂b″; put b_t = b″ + s, cleared at ∅ (∂ never reads ∅).
--   3. f = c_f + b_t is a cycle of (X; A_{i+1}) vanishing at ∅, so f = ∂g by induction.
--   4. b(0 ∪ W) = −b_t(W), b(W) = g(W) satisfies ∂b = c.
-- Numerical evidence for the hypothesis being needed: experiments/distributive_check.py (four planes in 𝔽₂³,
-- `Algebra.FourPlaneHomology`, are not distributive and have H⁻² ≠ 0).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.DistributiveAcyclic {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε; x∙y⁻¹≈ε⇒x≈y; ⁻¹-injective)
open import Algebra.DeletionComplex G
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (⊤)
open import Data.Empty using (⊥-elim)
open import Level using (Level; _⊔_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Small group facts

private
  inv-ε : ∀ {x} → x ⁻¹ ≈ ε → x ≈ ε
  inv-ε {x} h = trans (sym (⁻¹-involutive x)) (trans (⁻¹-cong h) ε⁻¹≈ε)

  solve : ∀ {x y} → x ∙ y ≈ ε → x ≈ y ⁻¹
  solve {x} {y} h = x∙y⁻¹≈ε⇒x≈y x (y ⁻¹) (trans (∙-congˡ (⁻¹-involutive y)) h)

  cancel-right : ∀ x y → x ⁻¹ ∙ (y ∙ x) ≈ y
  cancel-right x y = begin
    x ⁻¹ ∙ (y ∙ x) ≈⟨ ∙-congˡ (comm y x) ⟩
    x ⁻¹ ∙ (x ∙ y) ≈⟨ sym (assoc _ _ _) ⟩
    (x ⁻¹ ∙ x) ∙ y ≈⟨ ∙-congʳ (inverseˡ x) ⟩
    ε ∙ y          ≈⟨ identityˡ y ⟩
    y              ∎

  sub-cancel : ∀ x y → (x ∙ y ⁻¹) ∙ y ≈ x
  sub-cancel x y = trans (assoc _ _ _) (trans (∙-congˡ (inverseˡ y)) (identityʳ x))

  Σ-inverse : ∀ {n} (b : Fin n → A) → Σ (λ i → b i ⁻¹) ≈ Σ b ⁻¹
  Σ-inverse {zero} b = sym ε⁻¹≈ε
  Σ-inverse {suc n} b = trans (∙-congˡ (Σ-inverse (λ i → b (suc i)))) (⁻¹-∙-comm _ _)

  if-false : ∀ {b} {x y : A} → b P.≡ false → (if b then x else y) ≈ y
  if-false P.refl = refl

------------------------------------------------------------------------
-- Subgroup intersections and arrangement chains

module _ {p : Level} where
  _∩_ : Subgroup p → Subgroup p → Subgroup p
  S ∩ T = record
    { member = λ x → member S x × member T x
    ; ε-closed = ε-closed S , ε-closed T
    ; ∙-closed = λ (a , b) (a′ , b′) → ∙-closed S a a′ , ∙-closed T b b′
    ; ⁻¹-closed = λ (a , b) → ⁻¹-closed S a , ⁻¹-closed T b
    ; resp = λ e (a , b) → resp S e a , resp T e b }

  In : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → Vec Bool n → A → Set p
  In X As U x = member X x × Within As U x

  Decomp : ∀ {n} → Subgroup p → (Fin (suc n) → Subgroup p) → Set (c ⊔ ℓ ⊔ p)
  Decomp {n} X As = ∀ x (b : Fin n → A) → member X x → member (As zero) x →
    (∀ i → member X (b i) × member (As (suc i)) (b i)) → x ≈ Σ b →
    Σ[ a ∈ (Fin n → A) ] ((∀ i → member X (a i) × member (As zero) (a i) × member (As (suc i)) (a i)) × x ≈ Σ a)

  Dist : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → Set (c ⊔ ℓ ⊔ p)
  Dist {zero} X As = ⊤
  Dist {suc n} X As = Decomp X As × Dist (X ∩ As zero) (λ i → As zero ∩ As (suc i)) × Dist X (λ i → As (suc i))

------------------------------------------------------------------------
-- ∂ never reads the value at ∅; boundary of a singleton chain.

clear : ∀ {n} → Chain n → Chain n
clear f V = if isNone V then ε else f V

∂-clear : ∀ {n} (f : Chain n) → ∂ (clear f) ≋ ∂ f
∂-clear {zero} f [] = refl
∂-clear {suc n} f (false ∷ V) = ∙-congˡ (∂-clear (λ W → f (false ∷ W)) V)
∂-clear {suc n} f (true ∷ V) = refl

private
  lookup-single : ∀ {n} (i : Fin n) → lookup (single i) i P.≡ true
  lookup-single zero = P.refl
  lookup-single (suc i) = lookup-single i

  ∂-ignores : ∀ {n} (f : Chain n) → (∀ V → isNone V P.≡ false → f V ≈ ε) → ∂ f ≋ (λ _ → ε)
  ∂-ignores f h V = trans (sym (∂-clear f V)) (trans (∂-cong k V) (∂-zero V))
    where
    k : clear f ≋ (λ _ → ε)
    k W with isNone W in eq
    ... | true = refl
    ... | false = h W eq

∂-singletons : ∀ {n} (a : Fin n → A) → ∂ (singletons a) ≋ (λ V → if isNone V then Σ a else ε)
∂-singletons {zero} a [] = refl
∂-singletons {suc n} a (false ∷ V) with isNone V in eq
... | true = ∙-cong refl (trans (∂-singletons (λ i → a (suc i)) V) (if-true′ eq))
  where
  if-true′ : ∀ {b} {x y : A} → b P.≡ true → (if b then x else y) ≈ x
  if-true′ P.refl = refl
... | false = trans (∙-cong refl (trans (∂-singletons (λ i → a (suc i)) V) (if-false eq))) (identityˡ ε)
∂-singletons {suc n} a (true ∷ V) =
  trans (⁻¹-cong (∂-ignores (λ W → if isNone W then a zero else ε) (λ W e → if-false e) V)) ε⁻¹≈ε

private
  singletons-member : ∀ {p n} (S : Subgroup p) (a : Fin n → A) → (∀ i → member S (a i)) → ∀ U → member S (singletons a U)
  singletons-member {n = zero} S a m U = ε-closed S
  singletons-member {n = suc n} S a m (true ∷ V) with isNone V
  ... | true = m zero
  ... | false = ε-closed S
  singletons-member {n = suc n} S a m (false ∷ V) = singletons-member S (λ i → a (suc i)) (λ i → m (suc i)) V

  clear-in : ∀ {p n} {X : Subgroup p} {As : Fin n → Subgroup p} (f : Chain n) →
    (∀ U → In X As U (f U)) → ∀ U → In X As U (clear f U)
  clear-in {X = X} {As} f m U with isNone U
  ... | true = ε-closed X , λ i _ → ε-closed (As i)
  ... | false = m U

------------------------------------------------------------------------
-- The theorem

Cycle : ∀ {n} → Chain n → Set ℓ
Cycle f = ∂ f ≋ (λ _ → ε)

acyclic : ∀ {p n} (X : Subgroup p) (As : Fin n → Subgroup p) → Dist X As →
  ∀ (f : Chain n) → (∀ U → In X As U (f U)) → Cycle f → f none ≈ ε →
  Σ[ b ∈ Chain n ] ((∀ U → In X As U (b U)) × ∂ b ≋ f)
acyclic {n = zero} X As _ f m cyc f∅ = (λ _ → ε) , (λ U → ε-closed X , λ ()) , λ { [] → sym f∅ }
acyclic {n = suc n} X As (decomp , dist-t , dist-f) f m cyc f∅ = b , b-in , b-∂
  where
  A₀ = As zero
  Rest : Fin n → Subgroup _
  Rest i = As (suc i)
  X′ = X ∩ A₀
  Res : Fin n → Subgroup _
  Res i = A₀ ∩ Rest i

  ft fc : Chain n
  ft W = f (true ∷ W)
  fc W = f (false ∷ W)

  ft-in : ∀ U → In X′ Res U (ft U)
  ft-in U = (proj₁ (m (true ∷ U)) , proj₂ (m (true ∷ U)) zero P.refl) ,
            λ i e → proj₂ (m (true ∷ U)) zero P.refl , proj₂ (m (true ∷ U)) (suc i) e
  fc-in : ∀ U → In X Rest U (fc U)
  fc-in U = proj₁ (m (false ∷ U)) , λ i e → proj₂ (m (false ∷ U)) (suc i) e

  ft-cycle : Cycle ft
  ft-cycle V = inv-ε (cyc (true ∷ V))
  false-eq : ∀ V → ft V ∙ ∂ fc V ≈ ε
  false-eq V = cyc (false ∷ V)

  -- Step 1: the value of ft at ∅ decomposes over A₀ ∩ A_{i+1}.
  bs : Fin n → A
  bs i = fc (single i) ⁻¹
  bs-in : ∀ i → member X (bs i) × member (Rest i) (bs i)
  bs-in i = ⁻¹-closed X (proj₁ (fc-in (single i))) , ⁻¹-closed (Rest i) (proj₂ (fc-in (single i)) i (lookup-single i))
  ft∅ : ft none ≈ Σ bs
  ft∅ = trans (solve (false-eq none)) (trans (⁻¹-cong (bottom fc)) (sym (Σ-inverse (λ i → fc (single i)))))
  D = decomp (ft none) bs (proj₁ (m (true ∷ none))) (proj₂ (m (true ∷ none)) zero P.refl) bs-in ft∅
  a : Fin n → A
  a = proj₁ D
  a-in : ∀ i → member X (a i) × member A₀ (a i) × member (Rest i) (a i)
  a-in = proj₁ (proj₂ D)
  ft≈Σa : ft none ≈ Σ a
  ft≈Σa = proj₂ (proj₂ D)

  s : Chain n
  s = singletons a
  s-in : ∀ U → In X′ Res U (s U)
  s-in U = singletons-member X′ a (λ i → proj₁ (a-in i) , proj₁ (proj₂ (a-in i))) U ,
           singletons-within Res a (λ i → proj₁ (proj₂ (a-in i)) , proj₂ (proj₂ (a-in i))) U

  -- Step 2: ft − ∂s is a cycle vanishing at ∅.
  t″ : Chain n
  t″ W = ft W ∙ ∂ s W ⁻¹
  t″-in : ∀ U → In X′ Res U (t″ U)
  t″-in U = ∙-closed X′ (proj₁ (ft-in U)) (⁻¹-closed X′ (closed X′ s (λ W → proj₁ (s-in W)) U)) ,
            λ i e → ∙-closed (Res i) (proj₂ (ft-in U) i e)
              (⁻¹-closed (Res i) (supported Res s (λ W → proj₂ (s-in W)) U i e))
  t″-cycle : Cycle t″
  t″-cycle V = begin
    ∂ t″ V                       ≈⟨ ∂-add ft (λ W → ∂ s W ⁻¹) V ⟩
    ∂ ft V ∙ ∂ (λ W → ∂ s W ⁻¹) V ≈⟨ ∙-cong (ft-cycle V) (∂-inverse (∂ s) V) ⟩
    ε ∙ ∂ (∂ s) V ⁻¹              ≈⟨ ∙-congˡ (⁻¹-cong (square-zero s V)) ⟩
    ε ∙ ε ⁻¹                      ≈⟨ trans (identityˡ _) ε⁻¹≈ε ⟩
    ε                             ∎
  t″∅ : t″ none ≈ ε
  t″∅ = begin
    ft none ∙ ∂ s none ⁻¹   ≈⟨ ∙-cong ft≈Σa (⁻¹-cong (hit a)) ⟩
    Σ a ∙ Σ a ⁻¹            ≈⟨ inverseʳ (Σ a) ⟩
    ε                       ∎

  IH-t = acyclic X′ Res dist-t t″ t″-in t″-cycle t″∅
  b″ = proj₁ IH-t
  b″-in = proj₁ (proj₂ IH-t)
  b″-∂ = proj₂ (proj₂ IH-t)

  bt₀ bt : Chain n
  bt₀ W = b″ W ∙ s W
  bt = clear bt₀
  bt₀-in : ∀ U → In X′ Res U (bt₀ U)
  bt₀-in U = ∙-closed X′ (proj₁ (b″-in U)) (proj₁ (s-in U)) ,
             λ i e → ∙-closed (Res i) (proj₂ (b″-in U) i e) (proj₂ (s-in U) i e)
  bt-in : ∀ U → In X′ Res U (bt U)
  bt-in = clear-in {X = X′} {As = Res} bt₀ bt₀-in
  bt-∂ : ∂ bt ≋ ft
  bt-∂ V = begin
    ∂ bt V                  ≈⟨ ∂-clear bt₀ V ⟩
    ∂ bt₀ V                 ≈⟨ ∂-add b″ s V ⟩
    ∂ b″ V ∙ ∂ s V          ≈⟨ ∙-congʳ (b″-∂ V) ⟩
    (ft V ∙ ∂ s V ⁻¹) ∙ ∂ s V ≈⟨ sub-cancel (ft V) (∂ s V) ⟩
    ft V                    ∎

  -- Step 3: fc + bt is a cycle of (X; A_{i+1}) vanishing at ∅.
  g₀ : Chain n
  g₀ W = fc W ∙ bt W
  g₀-in : ∀ U → In X Rest U (g₀ U)
  g₀-in U = ∙-closed X (proj₁ (fc-in U)) (proj₁ (proj₁ (bt-in U))) ,
            λ i e → ∙-closed (Rest i) (proj₂ (fc-in U) i e) (proj₂ (proj₂ (bt-in U) i e))
  g₀-cycle : Cycle g₀
  g₀-cycle V = trans (∂-add fc bt V) (trans (∙-congˡ (bt-∂ V)) (trans (comm _ _) (false-eq V)))
  g₀∅ : g₀ none ≈ ε
  g₀∅ = trans (∙-cong f∅ (if-true″ (isNone-none n))) (identityˡ ε)
    where
    if-true″ : ∀ {b} {x y : A} → b P.≡ true → (if b then x else y) ≈ x
    if-true″ P.refl = refl

  IH-f = acyclic X Rest dist-f g₀ g₀-in g₀-cycle g₀∅
  g = proj₁ IH-f
  g-in = proj₁ (proj₂ IH-f)
  g-∂ = proj₂ (proj₂ IH-f)

  -- Step 4: assemble.
  b : Chain (suc n)
  b (true ∷ W) = bt W ⁻¹
  b (false ∷ W) = g W

  b-in : ∀ U → In X As U (b U)
  b-in (true ∷ W) = ⁻¹-closed X (proj₁ (proj₁ (bt-in W))) , within
    where
    within : Within As (true ∷ W) (bt W ⁻¹)
    within zero _ = ⁻¹-closed A₀ (proj₂ (proj₁ (bt-in W)))
    within (suc i) e = ⁻¹-closed (Rest i) (proj₂ (proj₂ (bt-in W) i e))
  b-in (false ∷ W) = proj₁ (g-in W) , within
    where
    within : Within As (false ∷ W) (g W)
    within zero ()
    within (suc i) e = proj₂ (g-in W) i e

  b-∂ : ∂ b ≋ f
  b-∂ (false ∷ V) = begin
    bt V ⁻¹ ∙ ∂ g V          ≈⟨ ∙-congˡ (g-∂ V) ⟩
    bt V ⁻¹ ∙ (fc V ∙ bt V)  ≈⟨ cancel-right (bt V) (fc V) ⟩
    fc V                     ∎
  b-∂ (true ∷ V) = begin
    ∂ (λ W → bt W ⁻¹) V ⁻¹   ≈⟨ ⁻¹-cong (∂-inverse bt V) ⟩
    ∂ bt V ⁻¹ ⁻¹             ≈⟨ ⁻¹-involutive _ ⟩
    ∂ bt V                   ≈⟨ bt-∂ V ⟩
    ft V                     ∎
