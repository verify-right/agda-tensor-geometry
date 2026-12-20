{-# OPTIONS --safe --without-K #-}
-- The coefficient identity of the triangle restriction in Eto, Lemma A.5
-- ("Triangle bound"), T. Eto, *The Integers We Thought We Knew*, v1, §A.1,
-- p. 44, https://hexagonmath.org/pdf/2612.04265v1#page=44 .
--
-- Three wires join the corners a, b, c of a triangle. The tensor
-- M = EPR(a, c) ⊗ EPR(a, b) ⊗ EPR(b, c) has local letters (i, j) at a,
-- (j′, k) at b and (i′, k′) at c, and coefficient [i = i′][j = j′][k = k′].
-- Three local filters delete letters: a keeps j − i ∈ B, b keeps k − j ∈ B,
-- c keeps k′ − i′ ∈ 2B (`Arithmetic.TriangleSupport.Step`, `HalfGap`). The
-- restricted coefficient `Coeff B x y z` is the wire coefficient times the
-- three filters, read as a type: it is inhabited exactly where the 0/1
-- coefficient is 1.
--
-- Results.
-- * `coeff⇔survivor`: for progression-free B, `Coeff B x y z` holds iff
--   (x, y, z) = `wires i u` = ((i, i+u), (i+u, i+u+u), (i, i+u+u)) for some
--   i and u ∈ B. So the restricted tensor is Σ_{i, u ∈ B} e_x ⊗ e_y ⊗ e_z.
--   The direction ⇐ needs no assumption on B (`survivor⇒coeff`).
-- * `wire-a-injective`, `wire-b-injective`, `wire-c-injective`: each local
--   letter of `wires i u` determines (i, u). These hold for every i, u, so
--   the restricted tensor has injective local coordinates and is a unit
--   tensor of size equal to the number of pairs (i, u).
-- * `wires-bounded`: if i < m and B ⊆ {0, …, m − 1} (`Bounded B m`), every
--   label of `wires i u` is below m + m + m, so the letters fit in [n] for
--   3m ≤ n, as in the paper's choice m = ⌊n/3⌋.
--
-- Not formalized: Behrend's bound on |B|, the count m|B| as a size of a
-- finite tensor, and the limit log(m|B|)/log n → 2.
module Arithmetic.TriangleWireMap where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; _+_; _<_)
open import Data.Nat.Properties using (+-assoc; +-cancelˡ-≡; +-cancelʳ-≡; +-mono-<)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Arithmetic.TriangleSupport
  using (ProgressionFree; Step; HalfGap; survives⇒progression; survivor; halve)

private variable
  ℓ : Level
  B : ℕ → Set ℓ

Letter : Set
Letter = ℕ × ℕ

------------------------------------------------------------------------
-- The restricted coefficient

-- [i = i′][j = j′][k = k′]: the three identity wires.
Wire : Letter → Letter → Letter → Set
Wire (i , j) (j′ , k) (i′ , k′) = i ≡ i′ × j ≡ j′ × k ≡ k′

-- The three local filters at a, b and c.
Filters : (ℕ → Set ℓ) → Letter → Letter → Letter → Set ℓ
Filters B (i , j) (j′ , k) (i′ , k′) = Step B i j × Step B j′ k × HalfGap B i′ k′

Coeff : (ℕ → Set ℓ) → Letter → Letter → Letter → Set ℓ
Coeff B x y z = Wire x y z × Filters B x y z

-- The letters of the surviving triple (i, i + u, i + 2u).
wires : ℕ → ℕ → Letter × Letter × Letter
wires i u = (i , i + u) , (i + u , i + u + u) , (i , i + u + u)

Survivor : (ℕ → Set ℓ) → Letter → Letter → Letter → Set ℓ
Survivor B x y z = Σ ℕ λ i → Σ ℕ λ u → B u × wires i u ≡ (x , y , z)

------------------------------------------------------------------------
-- Coefficient identity

survivor⇒coeff : ∀ {x y z} → Survivor B x y z → Coeff B x y z
survivor⇒coeff (i , u , u∈ , refl) = (refl , refl , refl) , survivor i u∈

coeff⇒survivor : ∀ {x y z} → ProgressionFree B → Coeff B x y z → Survivor B x y z
coeff⇒survivor {x = i , j} {y = .j , k} {z = .i , .k} pf ((refl , refl , refl) , s)
  with u , u∈ , refl , refl ← survives⇒progression pf s
  = i , u , u∈ , refl

coeff⇔survivor : ∀ {x y z} → ProgressionFree B → Coeff B x y z ⇔ Survivor B x y z
coeff⇔survivor pf = mk⇔ (coeff⇒survivor pf) survivor⇒coeff

------------------------------------------------------------------------
-- Each local letter determines the triple

wire-a-injective : ∀ {i u i′ u′} → (i , i + u) ≡ (i′ , i′ + u′) → i ≡ i′ × u ≡ u′
wire-a-injective {i} {u} {i′} {u′} e =
  e₁ , +-cancelˡ-≡ i u u′ (trans (cong proj₂ e) (cong (_+ u′) (sym e₁)))
  where e₁ = cong proj₁ e

wire-b-injective : ∀ {i u i′ u′} →
  (i + u , i + u + u) ≡ (i′ + u′ , i′ + u′ + u′) → i ≡ i′ × u ≡ u′
wire-b-injective {i} {u} {i′} {u′} e =
  +-cancelʳ-≡ u i i′ (trans e₁ (cong (i′ +_) (sym u≡u′))) , u≡u′
  where
  e₁ = cong proj₁ e
  u≡u′ = +-cancelˡ-≡ (i + u) u u′ (trans (cong proj₂ e) (cong (_+ u′) (sym e₁)))

wire-c-injective : ∀ {i u i′ u′} →
  (i , i + u + u) ≡ (i′ , i′ + u′ + u′) → i ≡ i′ × u ≡ u′
wire-c-injective {i} {u} {i′} {u′} e =
  e₁ , halve (+-cancelˡ-≡ i (u + u) (u′ + u′)
    (trans (sym (+-assoc i u u))
      (trans (cong proj₂ e) (trans (cong (λ t → t + u′ + u′) (sym e₁)) (+-assoc i u′ u′)))))
  where e₁ = cong proj₁ e

------------------------------------------------------------------------
-- Range

-- B ⊆ {0, …, m − 1}.
Bounded : (ℕ → Set ℓ) → ℕ → Set ℓ
Bounded B m = ∀ {u} → B u → u < m

-- The largest label i + 2u is below 3m; the others are at most it.
wires-bounded : ∀ {m i u} → Bounded B m → i < m → B u → i + u + u < m + m + m
wires-bounded bd i<m u∈ = +-mono-< (+-mono-< i<m (bd u∈)) (bd u∈)
