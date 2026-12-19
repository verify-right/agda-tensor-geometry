{-# OPTIONS --safe --without-K #-}
-- Pairing of tensor products of weighted joint-grade tables.
--
-- Cornut, "Mazur's Inequality and Laffaille's Theorem", formula (5.2). This module proves the numerical identity
-- for arbitrary finite tables; it does not identify the joint grades of tensor-product filtrations of actual lattices.
--
-- Data: tables m : p × q and n : p′ × q′ over ℕ, row grades h, h′ and column grades g, g′ over ℤ. The tensor table has
-- rows (i,k), columns (j,l), entry mᵢⱼ·nₖₗ, row grade hᵢ + h′ₖ and column grade gⱼ + g′ₗ. Put
--     total m = Σ mᵢⱼ,   deg_m h = Σ mᵢⱼ hᵢ,   deg_m g = Σ mᵢⱼ gⱼ,   pair m h g = Σ mᵢⱼ hᵢ gⱼ.
-- Then
--     pair (m⊗n) (h⊞h′) (g⊞g′) = total n · pair m h g + total m · pair n h′ g′
--                               + deg_m h · deg_n g′ + deg_m g · deg_n h′         (`tensor-pair`).
-- Only distributivity of finite sums is used: the sum of a product of terms depending on independent index pairs
-- is the product of the sums (`sum4-prod`).
-- Consequences: `tensor-total`, `tensor-deg`, `tensor-D2` (squared distance).
module Lattice.TensorPairing where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ

------------------------------------------------------------------------
-- Double sums of ℤ-valued tables and their four-fold products

sum2 : ℕ → ℕ → (ℕ → ℕ → ℤ) → ℤ
sum2 p q f = sumZ p (λ i → sumZ q (f i))

sum4 : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℤ) → ℤ
sum4 p q p′ q′ F = sumZ p (λ i → sumZ q (λ j → sumZ p′ (λ k → sumZ q′ (F i j k))))

private
  sumZ-scaleʳ : ∀ n f c → sumZ n (λ i → f i * c) ≡ sumZ n f * c
  sumZ-scaleʳ n f c = PE.trans (sumZ-cong n (λ i _ → comm (f i) c)) (PE.trans (sumZ-scale n c f) (comm c (sumZ n f)))
    where comm : ∀ a b → a * b ≡ b * a
          comm = solve-∀

-- The sum of a product of independent double sums.
sum4-prod : ∀ p q p′ q′ (A B : ℕ → ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k l → A i j * B k l) ≡ sum2 p q A * sum2 p′ q′ B
sum4-prod p q p′ q′ A B =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → inner i j)
    (PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-scale′ (A i j))
      (PE.trans (sumZ-cong p λ i _ → sumZ-scaleʳ q (A i) (sum2 p′ q′ B))
        (sumZ-scaleʳ p (λ i → sumZ q (A i)) (sum2 p′ q′ B))))
  where
  inner : ∀ i j → sumZ p′ (λ k → sumZ q′ (λ l → A i j * B k l)) ≡ A i j * sum2 p′ q′ B
  inner i j = PE.trans (sumZ-cong p′ λ k _ → sumZ-scale q′ (A i j) (B k)) (sumZ-scale p′ (A i j) (λ k → sumZ q′ (B k)))
  sumZ-scale′ : ∀ a → a * sum2 p′ q′ B ≡ a * sum2 p′ q′ B
  sumZ-scale′ a = PE.refl

sum4-add : ∀ p q p′ q′ (F G : ℕ → ℕ → ℕ → ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k l → F i j k l + G i j k l) ≡ sum4 p q p′ q′ F + sum4 p q p′ q′ G
sum4-add p q p′ q′ F G =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ (λ k _ → sumZ-add q′ (F i j k) (G i j k)) )
  (PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-add p′ (λ k → sumZ q′ (F i j k)) (λ k → sumZ q′ (G i j k)))
  (PE.trans (sumZ-cong p λ i _ → sumZ-add q (λ j → sumZ p′ (λ k → sumZ q′ (F i j k))) (λ j → sumZ p′ (λ k → sumZ q′ (G i j k))))
    (sumZ-add p _ _)))

sum4-scale : ∀ p q p′ q′ k (F : ℕ → ℕ → ℕ → ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k′ l → k * F i j k′ l) ≡ k * sum4 p q p′ q′ F
sum4-scale p q p′ q′ k F =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ (λ k′ _ → sumZ-scale q′ k (F i j k′)))
  (PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-scale p′ k (λ k′ → sumZ q′ (F i j k′)))
  (PE.trans (sumZ-cong p λ i _ → sumZ-scale q k (λ j → sumZ p′ (λ k′ → sumZ q′ (F i j k′))))
    (sumZ-scale p k _)))

------------------------------------------------------------------------
-- Numerical invariants of a table

total : ∀ p q → (ℕ → ℕ → ℕ) → ℤ
total p q m = sum2 p q (λ i j → + m i j)

deg : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → ℤ
deg p q m h = sum2 p q (λ i j → + m i j * h i)

-- the same, weighting by the column grade
degᶜ : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → ℤ
degᶜ p q m g = sum2 p q (λ i j → + m i j * g j)

pair : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) → ℤ
pair p q m h g = sum2 p q (λ i j → + m i j * h i * g j)

-- The tensor pairing: rows (i,k), columns (j,l), entry mᵢⱼ nₖₗ, grades hᵢ + h′ₖ and gⱼ + g′ₗ.
tpair : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ g g′ : ℕ → ℤ) → ℤ
tpair p q p′ q′ m n h h′ g g′ =
  sum4 p q p′ q′ (λ i j k l → + (m i j) * + (n k l) * (h i + h′ k) * (g j + g′ l))

tensor-pair : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ g g′ : ℕ → ℤ) →
  tpair p q p′ q′ m n h h′ g g′
  ≡ total p′ q′ n * pair p q m h g + total p q m * pair p′ q′ n h′ g′
    + deg p q m h * degᶜ p′ q′ n g′ + degᶜ p q m g * deg p′ q′ n h′
tensor-pair p q p′ q′ m n h h′ g g′ =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ → expand (+ m i j) (+ n k l) (h i) (h′ k) (g j) (g′ l))
  (PE.trans (sum4-add p q p′ q′ _ _)
    (PE.cong₂ _+_ (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_ (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_ prod₁ prod₄)) prod₂)) prod₃))
  where
  comm′ : ∀ a b → a * b ≡ b * a
  comm′ = solve-∀
  expand : ∀ a b x x′ y y′ → a * b * (x + x′) * (y + y′)
    ≡ (a * x * y) * b + a * (b * x′ * y′) + (a * x) * (b * y′) + (a * y) * (b * x′)
  expand = solve-∀
  prod₁ = PE.trans (sum4-prod p q p′ q′ (λ i j → + m i j * h i * g j) (λ k l → + n k l)) (comm′ (pair p q m h g) (total p′ q′ n))
  prod₂ = sum4-prod p q p′ q′ (λ i j → + m i j * h i) (λ k l → + n k l * g′ l)
  prod₃ = sum4-prod p q p′ q′ (λ i j → + m i j * g j) (λ k l → + n k l * h′ k)
  prod₄ = sum4-prod p q p′ q′ (λ i j → + m i j) (λ k l → + n k l * h′ k * g′ l)

------------------------------------------------------------------------
-- Consequences

-- Total mass of the tensor table.
tensor-total : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) →
  sum4 p q p′ q′ (λ i j k l → + (m i j) * + (n k l)) ≡ total p q m * total p′ q′ n
tensor-total p q p′ q′ m n = sum4-prod p q p′ q′ (λ i j → + m i j) (λ k l → + n k l)

-- Degree of the tensor table: the row grade hᵢ + h′ₖ.
tensor-deg : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ : ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k l → + (m i j) * + (n k l) * (h i + h′ k))
  ≡ total p′ q′ n * deg p q m h + total p q m * deg p′ q′ n h′
tensor-deg p q p′ q′ m n h h′ =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ → expand (+ m i j) (+ n k l) (h i) (h′ k))
    (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_
      (PE.trans (sum4-prod p q p′ q′ (λ i j → + m i j * h i) (λ k l → + n k l)) (comm′ (deg p q m h) (total p′ q′ n)))
      (sum4-prod p q p′ q′ (λ i j → + m i j) (λ k l → + n k l * h′ k))))
  where
  comm′ : ∀ a b → a * b ≡ b * a
  comm′ = solve-∀
  expand : ∀ a b x x′ → a * b * (x + x′) ≡ (a * x) * b + a * (b * x′)
  expand = solve-∀

-- Squared norm of the row grade: Σ mᵢⱼ hᵢ².
norm² : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → ℤ
norm² p q m h = sum2 p q (λ i j → + m i j * (h i * h i))

tensor-norm² : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ : ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k l → + (m i j) * + (n k l) * ((h i + h′ k) * (h i + h′ k)))
  ≡ total p′ q′ n * norm² p q m h + total p q m * norm² p′ q′ n h′ + (+ 2) * (deg p q m h * deg p′ q′ n h′)
tensor-norm² p q p′ q′ m n h h′ =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ → expand (+ m i j) (+ n k l) (h i) (h′ k))
    (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_
      (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_
        (PE.trans (sum4-prod p q p′ q′ (λ i j → + m i j * (h i * h i)) (λ k l → + n k l)) (comm′ (norm² p q m h) (total p′ q′ n)))
        (sum4-prod p q p′ q′ (λ i j → + m i j) (λ k l → + n k l * (h′ k * h′ k)))))
      (PE.trans (sum4-scale p q p′ q′ (+ 2) _) (PE.cong (λ t → (+ 2) * t) (sum4-prod p q p′ q′ (λ i j → + m i j * h i) (λ k l → + n k l * h′ k))))))
  where
  comm′ : ∀ a b → a * b ≡ b * a
  comm′ = solve-∀
  expand : ∀ a b x x′ → a * b * ((x + x′) * (x + x′))
    ≡ (a * (x * x)) * b + a * (b * (x′ * x′)) + (+ 2) * ((a * x) * (b * x′))
  expand = solve-∀

-- Squared distance of the tensor flags.
D2 : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) → ℤ
D2 p q m h g = sum2 p q (λ i j → + m i j * ((h i - g j) * (h i - g j)))

-- Σ mᵢⱼ (hᵢ − gⱼ) = deg h − deg g
Δ : ∀ p q → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) → ℤ
Δ p q m h g = sum2 p q (λ i j → + m i j * (h i - g j))

Δ-split : ∀ p q m h g → Δ p q m h g ≡ deg p q m h - degᶜ p q m g
Δ-split p q m h g =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → r (+ m i j) (h i) (g j))
    (PE.trans (sumZ-cong p λ i _ → sumZ-sub q (λ j → + m i j * h i) (λ j → + m i j * g j))
      (sumZ-sub p (λ i → sumZ q (λ j → + m i j * h i)) (λ i → sumZ q (λ j → + m i j * g j))))
  where r : ∀ a x y → a * (x - y) ≡ a * x - a * y
        r = solve-∀

tensor-D2 : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ g g′ : ℕ → ℤ) →
  sum4 p q p′ q′ (λ i j k l → + (m i j) * + (n k l) * (((h i + h′ k) - (g j + g′ l)) * ((h i + h′ k) - (g j + g′ l))))
  ≡ total p′ q′ n * D2 p q m h g + total p q m * D2 p′ q′ n h′ g′ + (+ 2) * (Δ p q m h g * Δ p′ q′ n h′ g′)
tensor-D2 p q p′ q′ m n h h′ g g′ =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ → expand (+ m i j) (+ n k l) (h i) (h′ k) (g j) (g′ l))
    (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_
      (PE.trans (sum4-add p q p′ q′ _ _) (PE.cong₂ _+_
        (PE.trans (sum4-prod p q p′ q′ (λ i j → + m i j * ((h i - g j) * (h i - g j))) (λ k l → + n k l)) (comm′ (D2 p q m h g) (total p′ q′ n)))
        (sum4-prod p q p′ q′ (λ i j → + m i j) (λ k l → + n k l * ((h′ k - g′ l) * (h′ k - g′ l))))))
      (PE.trans (sum4-scale p q p′ q′ (+ 2) _) (PE.cong (λ t → (+ 2) * t) (sum4-prod p q p′ q′ (λ i j → + m i j * (h i - g j)) (λ k l → + n k l * (h′ k - g′ l)))))))
  where
  comm′ : ∀ a b → a * b ≡ b * a
  comm′ = solve-∀
  expand : ∀ a b x x′ y y′ → a * b * (((x + x′) - (y + y′)) * ((x + x′) - (y + y′)))
    ≡ (a * ((x - y) * (x - y))) * b + a * (b * ((x′ - y′) * (x′ - y′))) + (+ 2) * ((a * (x - y)) * (b * (x′ - y′)))
  expand = solve-∀

-- The right side is symmetric in the two factors, so exchanging the factors preserves the pairing
-- (the two sides are indexed by (i,k) and (k,i) respectively).
tensor-pair-sym : ∀ p q p′ q′ (m n : ℕ → ℕ → ℕ) (h h′ g g′ : ℕ → ℤ) →
  tpair p q p′ q′ m n h h′ g g′ ≡ tpair p′ q′ p q n m h′ h g′ g
tensor-pair-sym p q p′ q′ m n h h′ g g′ = PE.trans (tensor-pair p q p′ q′ m n h h′ g g′)
  (PE.trans (r (total p′ q′ n) (pair p q m h g) (total p q m) (pair p′ q′ n h′ g′) (deg p q m h) (degᶜ p′ q′ n g′) (degᶜ p q m g) (deg p′ q′ n h′))
    (PE.sym (tensor-pair p′ q′ p q n m h′ h g′ g)))
  where
  r : ∀ tn pm tm pn dh dg′ dg dh′ → tn * pm + tm * pn + dh * dg′ + dg * dh′ ≡ tm * pn + tn * pm + dh′ * dg + dg′ * dh
  r = solve-∀

------------------------------------------------------------------------
-- Grade shifts and scaling

private
  sum2-add : ∀ p q f f′ → sum2 p q (λ i j → f i j + f′ i j) ≡ sum2 p q f + sum2 p q f′
  sum2-add p q f f′ = PE.trans (sumZ-cong p λ i _ → sumZ-add q (f i) (f′ i)) (sumZ-add p (λ i → sumZ q (f i)) (λ i → sumZ q (f′ i)))

  sum2-scale : ∀ p q k f → sum2 p q (λ i j → k * f i j) ≡ k * sum2 p q f
  sum2-scale p q k f = PE.trans (sumZ-cong p λ i _ → sumZ-scale q k (f i)) (sumZ-scale p k (λ i → sumZ q (f i)))

-- Shifting row grades by a and column grades by b.
pair-shift : ∀ p q (m : ℕ → ℕ → ℕ) (h g : ℕ → ℤ) a b →
  pair p q m (λ i → h i + a) (λ j → g j + b) ≡ pair p q m h g + b * deg p q m h + a * degᶜ p q m g + a * b * total p q m
pair-shift p q m h g a b =
  PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → expand (+ m i j) (h i) (g j) a b)
    (PE.trans (sum2-add p q (λ i j → t₁ i j + t₂ i j + t₃ i j) t₄)
      (PE.cong₂ _+_
        (PE.trans (sum2-add p q (λ i j → t₁ i j + t₂ i j) t₃)
          (PE.cong₂ _+_
            (PE.trans (sum2-add p q t₁ t₂) (PE.cong (λ z → sum2 p q t₁ + z) (sum2-scale p q b (λ i j → + m i j * h i))))
            (sum2-scale p q a (λ i j → + m i j * g j))))
        (sum2-scale p q (a * b) (λ i j → + m i j))))
  where
  t₁ t₂ t₃ t₄ : ℕ → ℕ → ℤ
  t₁ i j = + m i j * h i * g j
  t₂ i j = b * (+ m i j * h i)
  t₃ i j = a * (+ m i j * g j)
  t₄ i j = a * b * + m i j
  expand : ∀ w x y a b → w * (x + a) * (y + b) ≡ w * x * y + b * (w * x) + a * (w * y) + a * b * w
  expand = solve-∀

-- Scaling the grades by constants.
pair-scale : ∀ p q (m : ℕ → ℕ → ℕ) (h g : ℕ → ℤ) a b →
  pair p q m (λ i → a * h i) (λ j → b * g j) ≡ a * b * pair p q m h g
pair-scale p q m h g a b = PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → expand (+ m i j) (h i) (g j) a b)
  (sum2-scale p q (a * b) (λ i j → + m i j * h i * g j))
  where
  expand : ∀ w x y a b → w * (a * x) * (b * y) ≡ a * b * (w * x * y)
  expand = solve-∀
