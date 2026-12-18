{-# OPTIONS --safe --without-K #-}
-- Harder–Narasimhan games on a bounded strict order: constructive finite layer.
--
-- Setting (Chen–Jeannin, *Harder–Narasimhan Games*): a strict order `<` on X with bottom ⊥ and top ⊤,
-- and a payoff μ a b ∈ S for a < b, S totally ordered. Player A chooses a left endpoint x < ⊤ and
-- wants a small payoff; player B then chooses u > x. Player B chooses a right endpoint y > ⊥ and wants a
-- large payoff; A then chooses u < y.
--
-- Extrema are replaced by witnessed guarantees (no suprema or infima):
--   AU s  : A has a move x with μ x u ≤ s for every reply u        (A's value ≤ s)
--   AL s  : for every x, B has a reply u with s ≤ μ x u             (A's value ≥ s)
--   BL s  : B has a move y with s ≤ μ u y for every reply u        (B's value ≥ s)
--   BU s  : for every y, A has a reply u with μ u y ≤ s             (B's value ≤ s)
-- Results:
--   `AU-AL`, `BL-BU`      guarantees are ordered;
--   `Certificate`         response functions α, β with μ(α y, y) ≤ v ≤ μ(x, β x) give BU v and AL v;
--   `guarantee`           first-mover: under well-foundedness of >, witnessed maxima and the weak
--                         slope-like condition at ⊤, for every y < ⊤ there is x with μ(x,u) ≤ μ(y,⊤) for all u > x
--                         (Chen–Jeannin, `A_top_eq_min_top`; the sequence argument is replaced by well-founded recursion);
--   `first-mover`         AU m and BL m for m = min_x μ(x,⊤): A's and B's values both equal m;
--   `Perturbation`        ε-closeness of payoffs moves each guarantee by ε, hence each value by ε
--                         and the equilibrium gap by 2ε.
-- Source: Chen & Jeannin, *Harder–Narasimhan Games*, `PayoffFunction/{Defs,GameValue,NashEquilibrium}.lean`
-- (constructive counterpart: witnessed extrema and well-founded recursion replace complete lattices and sequences).
module HN.Game where

open import Level using (Level; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (TotalOrder)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

module Payoff {c ℓ₁ ℓ₂} (S : TotalOrder c ℓ₁ ℓ₂) {X : Set} (_<_ : Rel X Level.zero) (⊤ ⊥ : X) (μ : X → X → TotalOrder.Carrier S) where
  open TotalOrder S renaming (Carrier to V)

  AU AL BL BU : V → Set ℓ₂
  AU s = Σ X λ x → x < ⊤ × (∀ u → x < u → μ x u ≤ s)
  AL s = ∀ x → x < ⊤ → Σ X λ u → x < u × s ≤ μ x u
  BL s = Σ X λ y → ⊥ < y × (∀ u → u < y → s ≤ μ u y)
  BU s = ∀ y → ⊥ < y → Σ X λ u → u < y × μ u y ≤ s

  -- A's guaranteed ceiling is at least B's guaranteed floor answer
  AU-AL : ∀ {s t} → AU s → AL t → t ≤ s
  AU-AL (x , x<⊤ , all) al with al x x<⊤
  ... | u , x<u , t≤ = trans t≤ (all u x<u)

  BL-BU : ∀ {s t} → BL s → BU t → s ≤ t
  BL-BU (y , ⊥<y , all) bu with bu y ⊥<y
  ... | u , u<y , ≤t = trans (all u u<y) ≤t

  -- Equilibrium certificate: response functions
  record Certificate (v : V) : Set ℓ₂ where
    field
      α : ∀ y → ⊥ < y → X
      α<  : ∀ y (p : ⊥ < y) → α y p < y
      α≤v : ∀ y (p : ⊥ < y) → μ (α y p) y ≤ v
      β : ∀ x → x < ⊤ → X
      <β  : ∀ x (p : x < ⊤) → x < β x p
      v≤β : ∀ x (p : x < ⊤) → v ≤ μ x (β x p)

  certificate-BU : ∀ {v} → Certificate v → BU v
  certificate-BU cert y p = α y p , α< y p , α≤v y p
    where open Certificate cert

  certificate-AL : ∀ {v} → Certificate v → AL v
  certificate-AL cert x p = β x p , <β x p , v≤β x p
    where open Certificate cert

  -- With a certificate for v, every A-guarantee is ≥ v and every B-guarantee is ≤ v.
  certificate-bounds : ∀ {v} → Certificate v → (∀ {s} → AU s → v ≤ s) × (∀ {s} → BL s → s ≤ v)
  certificate-bounds cert = (λ au → AU-AL au (certificate-AL cert)) , (λ bl → BL-BU bl (certificate-BU cert))

  ------------------------------------------------------------------
  -- First-mover inequality

  record FirstMover : Set ℓ₂ where
    field
      wf : WellFounded (λ a b → b < a)
      <-trans : ∀ {a b d} → a < b → b < d → a < d
      ⊥<⊤ : ⊥ < ⊤
      top : ∀ x → x < ⊤ ⊎ x ≡ ⊤
      -- witnessed maximum of μ x · over the replies u > x
      maxAt : ∀ x → x < ⊤ → Σ X λ u → x < u × (∀ v → x < v → μ x v ≤ μ x u)
      -- weak slope-like condition at ⊤: for y < z < ⊤, μ y z ≤ μ y ⊤ or μ z ⊤ ≤ μ y ⊤
      slope : ∀ y z → y < z → z < ⊤ → μ y z ≤ μ y ⊤ ⊎ μ z ⊤ ≤ μ y ⊤
      -- witnessed minimum of x ↦ μ x ⊤
      minTop : Σ X λ x → x < ⊤ × (∀ y → y < ⊤ → μ x ⊤ ≤ μ y ⊤)

  module _ (fm : FirstMover) where
    open FirstMover fm

    guarantee : ∀ y → y < ⊤ → Σ X λ x → x < ⊤ × (∀ v → x < v → μ x v ≤ μ y ⊤)
    guarantee y = go y (wf y)
      where
      go : ∀ y → Acc (λ a b → b < a) y → y < ⊤ → Σ X λ x → x < ⊤ × (∀ v → x < v → μ x v ≤ μ y ⊤)
      go y (acc rs) y<⊤ with maxAt y y<⊤
      ... | u , y<u , mx with top u
      ...   | inj₂ PE.refl = y , y<⊤ , λ v y<v → mx v y<v
      ...   | inj₁ u<⊤ with slope y u y<u u<⊤
      ...     | inj₁ le = y , y<⊤ , λ v y<v → trans (mx v y<v) le
      ...     | inj₂ le with go u (rs y<u) u<⊤
      ...       | x , x<⊤ , good = x , x<⊤ , λ v x<v → trans (good v x<v) le

    first-mover : Σ V λ m → AU m × BL m
    first-mover with minTop
    ... | x₀ , x₀<⊤ , min with guarantee x₀ x₀<⊤
    ...   | x , x<⊤ , good = μ x₀ ⊤ , (x , x<⊤ , good) , (⊤ , ⊥<⊤ , λ u u<⊤ → min u u<⊤)

------------------------------------------------------------------------
-- ε-perturbation stability (integer payoffs)

open import Data.Integer.Base using (ℤ; _+_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties as ℤP using (≤-trans; ≤-reflexive; ≤-totalOrder; +-mono-≤)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

module Perturbation {X : Set} (_<_ : Rel X Level.zero) (⊤ ⊥ : X) where
  module P (μ : X → X → ℤ) = Payoff ≤-totalOrder _<_ ⊤ ⊥ μ

  -- μ ≤ ν + ε on strict pairs
  Below : (μ ν : X → X → ℤ) → ℤ → Set
  Below μ ν ε = ∀ a b → a < b → μ a b ≤ᶻ ν a b + ε

  private
    r₁ : ∀ a e → a ≤ᶻ (a + e) - e
    r₁ a e = ≤-reflexive (cancel a e)
      where cancel : ∀ a e → a ≡ (a + e) - e
            cancel = solve-∀
    sub-mono : ∀ {a b} e → a ≤ᶻ b → a - e ≤ᶻ b - e
    sub-mono {a} {b} e le = ≤-trans (≤-reflexive (shift a e)) (≤-trans (+-mono-≤ le (ℤP.≤-refl {Data.Integer.Base.- e})) (≤-reflexive (PE.sym (shift b e))))
      where shift : ∀ a e → a - e ≡ a + Data.Integer.Base.- e
            shift a e = PE.refl

  module Shift (μ ν : X → X → ℤ) (ε : ℤ) (bl : Below μ ν ε) (bu : Below ν μ ε) where
    module M = P μ
    module N = P ν
    AU-shift : ∀ {s} → M.AU s → N.AU (s + ε)
    AU-shift (x , x<⊤ , all) = x , x<⊤ , λ u x<u → ≤-trans (bu x u x<u) (+-mono-≤ (all u x<u) (ℤP.≤-refl {ε}))
    BU-shift : ∀ {s} → M.BU s → N.BU (s + ε)
    BU-shift bu′ y ⊥<y with bu′ y ⊥<y
    ... | u , u<y , le = u , u<y , ≤-trans (bu u y u<y) (+-mono-≤ le (ℤP.≤-refl {ε}))
    -- μ-lower guarantees give ν-lower guarantees up to ε: s ≤ μ ≤ ν + ε
    AL-shift : ∀ {s} → M.AL s → N.AL (s - ε)
    AL-shift al x x<⊤ with al x x<⊤
    ... | u , x<u , le = u , x<u , lower (≤-trans le (bl x u x<u))
      where lower : ∀ {a b} → a ≤ᶻ b + ε → a - ε ≤ᶻ b
            lower {a} {b} h = ≤-trans (sub-mono ε h) (≤-reflexive (cancel b ε))
              where cancel : ∀ b e → (b + e) - e ≡ b
                    cancel = solve-∀
    BL-shift : ∀ {s} → M.BL s → N.BL (s - ε)
    BL-shift (y , ⊥<y , all) = y , ⊥<y , λ u u<y → lower (≤-trans (all u u<y) (bl u y u<y))
      where lower : ∀ {a b} → a ≤ᶻ b + ε → a - ε ≤ᶻ b
            lower {a} {b} h = ≤-trans (sub-mono ε h) (≤-reflexive (cancel b ε))
              where cancel : ∀ b e → (b + e) - e ≡ b
                    cancel = solve-∀

  -- Values: A-value v means AU v and AL v; B-value v means BL v and BU v.
  module Values (μ ν : X → X → ℤ) (ε : ℤ) (b₁ : Below μ ν ε) (b₂ : Below ν μ ε) where
    module M = P μ
    module N = P ν
    module S₁ = Shift μ ν ε b₁ b₂
    module S₂ = Shift ν μ ε b₂ b₁

    -- |A-value μ − A-value ν| ≤ ε, as two inequalities
    A-gap : ∀ {vA wA} → M.AU vA → M.AL vA → N.AU wA → N.AL wA → (wA ≤ᶻ vA + ε) × (vA ≤ᶻ wA + ε)
    A-gap au al au′ al′ = N.AU-AL (S₁.AU-shift au) al′ , M.AU-AL (S₂.AU-shift au′) al

    B-gap : ∀ {vB wB} → M.BL vB → M.BU vB → N.BL wB → N.BU wB → (wB ≤ᶻ vB + ε) × (vB ≤ᶻ wB + ε)
    B-gap bl bu bl′ bu′ = N.BL-BU bl′ (S₁.BU-shift bu) , M.BL-BU bl (S₂.BU-shift bu′)

    -- equilibrium gap (vA − vB) moves by at most 2ε
    gap-up : ∀ {vA vB wA wB} → vA ≤ᶻ wA + ε → wB ≤ᶻ vB + ε → vA - vB ≤ᶻ (wA - wB) + (ε + ε)
    gap-up {vA} {vB} {wA} {wB} h₁ h₂ = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (arith vA vB wA wB ε)
      (≤-trans (≤-reflexive (PE.sym (ℤP.+-identityʳ 0ℤ))) (+-mono-≤ (ℤP.i≤j⇒0≤j-i h₁) (ℤP.i≤j⇒0≤j-i h₂))))
      where arith : ∀ vA vB wA wB e → ((wA + e) - vA) + ((vB + e) - wB) ≡ ((wA - wB) + (e + e)) - (vA - vB)
            arith = solve-∀

    equilibrium-gap : ∀ {vA vB wA wB} →
      M.AU vA → M.AL vA → N.AU wA → N.AL wA → M.BL vB → M.BU vB → N.BL wB → N.BU wB →
      (vA - vB ≤ᶻ (wA - wB) + (ε + ε)) × (wA - wB ≤ᶻ (vA - vB) + (ε + ε))
    equilibrium-gap {vA} {vB} {wA} {wB} au al au′ al′ bl bu bl′ bu′ =
      gap-up {vA} {vB} {wA} {wB} (proj₂ (A-gap au al au′ al′)) (proj₁ (B-gap bl bu bl′ bu′))
      , gap-up {wA} {wB} {vA} {vB} (proj₁ (A-gap au al au′ al′)) (proj₂ (B-gap bl bu bl′ bu′))
