{-# OPTIONS --safe --without-K #-}
-- Margins of tripartite tables as the boundary ∂₂ of the tripartite complex.
--
-- The 2-simplices are triples [x,y,z] ∈ X₁×X₂×X₃ (X₁ = Fin a, X₂ = Fin b, X₃ = Fin c);
-- the edges are the pairs [x,y], [x,z], [y,z].  The boundary of a simplex is
--
--   ∂₂[x,y,z] = [y,z] − [x,z] + [x,y].
--
-- A table T : X₁×X₂×X₃ → ℤ is a 2-chain, ∂₂T = Σ T(x,y,z) ∂₂[x,y,z] (`∂₂`), and
--
--   ∂₂T = (M₁T, −M₂T, M₃T),   Mᵢ T = sum of T over the i-th coordinate   (`boundary-margins`).
--
-- Hence T is a 2-cycle iff all three margins vanish (`cycle⇔margins`).
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology, Thm 2.0.
open import Data.Nat.Base as ℕ using (ℕ)
module Algebra.TripartiteMargins (a b c : ℕ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _*_)
open import Data.Integer.Properties using (+-identityˡ; neg-distrib-+; *-zeroˡ; +-identityʳ; *-identityˡ; neg-involutive)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- Finite sums and Kronecker deltas

Sum : (n : ℕ) → (Fin n → ℤ) → ℤ
Sum ℕ.zero f = + 0
Sum (ℕ.suc n) f = f zero + Sum n (λ i → f (suc i))

δ : ∀ {n} → Fin n → Fin n → ℤ
δ zero zero = + 1
δ zero (suc _) = + 0
δ (suc _) zero = + 0
δ (suc i) (suc j) = δ i j

Sum-cong : ∀ n {f g : Fin n → ℤ} → (∀ i → f i ≡ g i) → Sum n f ≡ Sum n g
Sum-cong ℕ.zero h = refl
Sum-cong (ℕ.suc n) h = cong₂ _+_ (h zero) (Sum-cong n (λ i → h (suc i)))

Sum-neg : ∀ n (f : Fin n → ℤ) → Sum n (λ i → - f i) ≡ - Sum n f
Sum-neg ℕ.zero f = refl
Sum-neg (ℕ.suc n) f = trans (cong (λ t → - f zero + t) (Sum-neg n (λ i → f (suc i)))) (sym (neg-distrib-+ (f zero) _))

Sum-zero : ∀ n → Sum n (λ _ → + 0) ≡ + 0
Sum-zero ℕ.zero = refl
Sum-zero (ℕ.suc n) = trans (+-identityˡ _) (Sum-zero n)

-- Σᵢ δᵢⱼ fᵢ = fⱼ.
collapse : ∀ {n} (f : Fin n → ℤ) (j : Fin n) → Sum n (λ i → δ i j * f i) ≡ f j
collapse {ℕ.suc n} f zero =
  trans (cong₂ _+_ (*-identityˡ (f zero)) (trans (Sum-cong n (λ i → *-zeroˡ (f (suc i)))) (Sum-zero n)))
        (+-identityʳ (f zero))
collapse {ℕ.suc n} f (suc j) =
  trans (cong₂ _+_ (*-zeroˡ (f zero)) (collapse (λ i → f (suc i)) j)) (+-identityˡ _)

Sum-mulʳ : ∀ n (f : Fin n → ℤ) k → Sum n (λ i → f i * k) ≡ Sum n f * k
Sum-mulʳ ℕ.zero f k = refl
Sum-mulʳ (ℕ.suc n) f k = trans (cong (λ t → f zero * k + t) (Sum-mulʳ n (λ i → f (suc i)) k)) (dist (f zero) _ k)
  where dist : ∀ u v w → u * w + v * w ≡ (u + v) * w
        dist = solve-∀

-- Σᵢ fᵢ δᵢⱼ = fⱼ.
collapse′ : ∀ {n} (f : Fin n → ℤ) (j : Fin n) → Sum n (λ i → f i * δ i j) ≡ f j
collapse′ f j = trans (Sum-cong _ (λ i → solve-∀ᵖ (f i) (δ i j))) (collapse f j)
  where
    solve-∀ᵖ : ∀ u v → u * v ≡ v * u
    solve-∀ᵖ = solve-∀

------------------------------------------------------------------------
-- Tables, edges, boundary

Table : Set
Table = Fin a → Fin b → Fin c → ℤ

data Edge : Set where
  e₁₂ : Fin a → Fin b → Edge
  e₁₃ : Fin a → Fin c → Edge
  e₂₃ : Fin b → Fin c → Edge

-- ∂₂[x,y,z] as a function on edges.
∂ₛ : Fin a → Fin b → Fin c → Edge → ℤ
∂ₛ x y z (e₂₃ y′ z′) = δ y y′ * δ z z′
∂ₛ x y z (e₁₃ x′ z′) = - (δ x x′ * δ z z′)
∂ₛ x y z (e₁₂ x′ y′) = δ x x′ * δ y y′

-- Linear extension to tables.
∂₂ : Table → Edge → ℤ
∂₂ T e = Sum a (λ x → Sum b (λ y → Sum c (λ z → T x y z * ∂ₛ x y z e)))

-- Margins.
M₁ : Table → Fin b → Fin c → ℤ
M₁ T y z = Sum a (λ x → T x y z)
M₂ : Table → Fin a → Fin c → ℤ
M₂ T x z = Sum b (λ y → T x y z)
M₃ : Table → Fin a → Fin b → ℤ
M₃ T x y = Sum c (λ z → T x y z)

private
  reassoc : ∀ u p q → u * (p * q) ≡ (u * p) * q
  reassoc = solve-∀
  negassoc : ∀ u p q → u * - (p * q) ≡ - ((u * p) * q)
  negassoc = solve-∀

boundary-yz : ∀ T y′ z′ → ∂₂ T (e₂₃ y′ z′) ≡ M₁ T y′ z′
boundary-yz T y′ z′ = Sum-cong a λ x →
  trans (Sum-cong b λ y → trans (Sum-cong c λ z → reassoc (T x y z) (δ y y′) (δ z z′))
                               (collapse′ (λ z → T x y z * δ y y′) z′))
        (collapse′ (λ y → T x y z′) y′)

boundary-xz : ∀ T x′ z′ → ∂₂ T (e₁₃ x′ z′) ≡ - M₂ T x′ z′
boundary-xz T x′ z′ = trans
  (Sum-cong a λ x → trans
    (Sum-cong b λ y → trans (Sum-cong c λ z → negassoc (T x y z) (δ x x′) (δ z z′))
      (trans (Sum-neg c _) (cong -_ (collapse′ (λ z → T x y z * δ x x′) z′))))
    (trans (Sum-neg b _) (cong -_ (Sum-mulʳ b (λ y → T x y z′) (δ x x′)))))
  (trans (Sum-neg a _) (cong -_ (collapse′ (λ x → M₂ T x z′) x′)))

boundary-xy : ∀ T x′ y′ → ∂₂ T (e₁₂ x′ y′) ≡ M₃ T x′ y′
boundary-xy T x′ y′ = trans
  (Sum-cong a λ x → trans
    (Sum-cong b λ y → Sum-mulʳ c (λ z → T x y z) (δ x x′ * δ y y′))
    (trans (Sum-cong b λ y → reassoc (M₃ T x y) (δ x x′) (δ y y′))
      (trans (collapse′ (λ y → M₃ T x y * δ x x′) y′) refl)))
  (collapse′ (λ x → M₃ T x y′) x′)

-- ∂₂T = (M₁T, −M₂T, M₃T).
boundary-margins : ∀ T → (∀ y z → ∂₂ T (e₂₃ y z) ≡ M₁ T y z)
                       × (∀ x z → ∂₂ T (e₁₃ x z) ≡ - M₂ T x z)
                       × (∀ x y → ∂₂ T (e₁₂ x y) ≡ M₃ T x y)
boundary-margins T = boundary-yz T , boundary-xz T , boundary-xy T

-- T is a 2-cycle iff its three margins vanish.
cycle⇒margins : ∀ T → (∀ e → ∂₂ T e ≡ + 0)
  → (∀ y z → M₁ T y z ≡ + 0) × (∀ x z → M₂ T x z ≡ + 0) × (∀ x y → M₃ T x y ≡ + 0)
cycle⇒margins T cyc =
  (λ y z → trans (sym (boundary-yz T y z)) (cyc (e₂₃ y z))) ,
  (λ x z → neg-inj (trans (sym (boundary-xz T x z)) (trans (cyc (e₁₃ x z)) refl))) ,
  (λ x y → trans (sym (boundary-xy T x y)) (cyc (e₁₂ x y)))
  where
    neg-inj : ∀ {m} → - m ≡ + 0 → m ≡ + 0
    neg-inj {m} h = trans (sym (neg-involutive m)) (trans (cong -_ h) refl)

margins⇒cycle : ∀ T
  → (∀ y z → M₁ T y z ≡ + 0) × (∀ x z → M₂ T x z ≡ + 0) × (∀ x y → M₃ T x y ≡ + 0)
  → ∀ e → ∂₂ T e ≡ + 0
margins⇒cycle T (m₁ , m₂ , m₃) (e₂₃ y z) = trans (boundary-yz T y z) (m₁ y z)
margins⇒cycle T (m₁ , m₂ , m₃) (e₁₃ x z) = trans (boundary-xz T x z) (cong -_ (m₂ x z))
margins⇒cycle T (m₁ , m₂ , m₃) (e₁₂ x y) = trans (boundary-xy T x y) (m₃ x y)
