{-# OPTIONS --safe --without-K #-}
-- The Vandermonde matrix at unit-separated nodes is invertible, with explicit inverse.
-- Nodes a₀, …, a_{d−1} with a_j − a_i a unit for i < j. V i k = aᵢᵏ maps coefficient vectors (degree < d) to values.
--   * V·N = I where column j of N holds the coefficients of the interpolant of the j-th unit vector
--     (`Polynomial.UnitNodeInterpolation.interp`);
--   * N·V = I follows: V·(N·V) = (V·N)·V = V, and V is injective on vectors (`Polynomial.UnitNodeVanishing.zero-of-values`).
-- Together with `Arithmetic.TensorInterpolation.act-iso` this makes the multivariate evaluation (grid interpolation) at a
-- product of unit-separated node sets an invertible tensor map. Multiplicity one; the Hermite case uses Hasse jets.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.VandermondeInverse {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; semiring; commutativeSemiring; zeroˡ; zeroʳ)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; *-assoc to *ᴿ-assoc; *-comm to *ᴿ-comm; +-identityʳ to +ᴿ-identityʳ;
            *-identityˡ to *ᴿ-identityˡ; *-identityʳ to *ᴿ-identityʳ; +-identityˡ to +ᴿ-identityˡ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base as List using (List; []; _∷_; length; tabulate; lookup)
open import Polynomial.ListRing R using (Poly; coeff; eval; eval-+; eval-*; eval-cong; _+ₚ_; _≈ₚ_; at; coeffs; ≈-refl)
open import Polynomial.UnitNodeVanishing R using (Sep; Lt; coeff-length; zero-of-values)
open import Polynomial.UnitNodeInterpolation R using (interp; Fits)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Polynomial.IntegerSolver R as S
open S using (_:+_; _:*_; :-_; _:=_)
import Relation.Binary.PropositionalEquality as ≡
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (_<?_)
import Data.Nat.Properties as NP
import Data.Fin.Properties as FP
open import Data.Fin.Base using (fromℕ<)
open import Relation.Nullary using (Dec; yes; no)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Tensor.Finite commutativeSemiring using (Tensor; _≈ᵗ_; act)
open import Arithmetic.TensorInterpolation commutativeSemiring using (uniform; act-iso; act-iso′)
open import Matrix.Base semiring using (Matrix; _·_; I; sum; sum-cong-≋; _≋_; *-distribˡ-sum; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

-- xᵏ.
pw : Carrier → ℕ → Carrier
pw x zero    = 1#
pw x (suc k) = x * pw x k

-- Σ_{k<d} c_k xᵏ is the value of the polynomial with coefficient vector c.
eval-tabulate : ∀ {d} (c : Fin d → Carrier) x → eval (tabulate c) x ≈ sum (λ k → c k * pw x (toℕ k))
eval-tabulate {zero} c x = refl
eval-tabulate {suc d} c x = begin
  c zero + x * eval (tabulate (λ k → c (suc k))) x
    ≈⟨ +ᴿ-cong refl (*ᴿ-cong refl (eval-tabulate (λ k → c (suc k)) x)) ⟩
  c zero + x * sum (λ k → c (suc k) * pw x (toℕ k))
    ≈⟨ +ᴿ-cong refl ((*-distribˡ-sum {d} x (λ k → c (suc k) * pw x (toℕ k)))) ⟩
  c zero + sum (λ k → x * (c (suc k) * pw x (toℕ k)))
    ≈⟨ +ᴿ-cong (sym (*ᴿ-identityʳ (c zero))) (sum-cong-≋ {d} (λ k → swap x (c (suc k)) (pw x (toℕ k)))) ⟩
  c zero * 1# + sum (λ k → c (suc k) * (x * pw x (toℕ k))) ∎
  where swap : ∀ x y z → x * (y * z) ≈ y * (x * z)
        swap x y z = trans (sym (*ᴿ-assoc x y z)) (trans (*ᴿ-cong (*ᴿ-comm x y) refl) (*ᴿ-assoc y x z))

coeff-tabulate : ∀ {d} (c : Fin d → Carrier) k → coeff (tabulate c) (toℕ k) ≈ c k
coeff-tabulate c zero = refl
coeff-tabulate c (suc k) = coeff-tabulate (λ j → c (suc j)) k

Lt-tabulate : ∀ {d} (c : Fin d → Carrier) → Lt d (tabulate c)
Lt-tabulate {d} c i d≤i = coeff-length (tabulate c) i (≡.subst (_≤ i) (≡.sym (LP.length-tabulate c)) d≤i)

sub-zero : ∀ {a b} → a + (- b) ≈ 0# → a ≈ b
sub-zero {a} {b} e = trans (S.solve 2 (λ a b → a := (a :+ :- b) :+ b) refl a b) (trans (+ᴿ-cong e refl) (+ᴿ-identityˡ b))

-- Evaluation of a difference of coefficient vectors.
eval-tabulate-sub : ∀ {d} (x y : Fin d → Carrier) a →
  eval (tabulate (λ k → x k + (- y k))) a ≈ eval (tabulate x) a + (- eval (tabulate y) a)
eval-tabulate-sub {zero} x y a = sym (CommutativeRing.-‿inverseʳ R 0#)
eval-tabulate-sub {suc d} x y a = trans (+ᴿ-cong refl (*ᴿ-cong refl (eval-tabulate-sub (λ k → x (suc k)) (λ k → y (suc k)) a)))
  (S.solve 5 (λ x₀ y₀ a ex ey → (x₀ :+ :- y₀) :+ a :* (ex :+ :- ey) := (x₀ :+ a :* ex) :+ :- (y₀ :+ a :* ey)) refl (x zero) (y zero) a (eval (tabulate (λ k → x (suc k))) a) (eval (tabulate (λ k → y (suc k))) a))

-- A property of every node, given by index.
all-fin : ∀ {P : Carrier → Set ℓ} (as : List Carrier) → (∀ i → P (lookup as i)) → All P as
all-fin [] f = []
all-fin (a ∷ as) f = f zero ∷ all-fin as (λ i → f (suc i))

-- A polynomial with fewer than d coefficients is the list of its first d coefficients.
tabulate-coeff : ∀ d (P : Poly) → Lt d P → tabulate (λ (k : Fin d) → coeff P (toℕ k)) ≈ₚ P
tabulate-coeff d P lt = coeffs go
  where
  go : ∀ n → coeff (tabulate (λ (k : Fin d) → coeff P (toℕ k))) n ≈ coeff P n
  go n = pick (n <? d)
    where
    pick : Dec (n ℕ.< d) → coeff (tabulate (λ (k : Fin d) → coeff P (toℕ k))) n ≈ coeff P n
    pick (yes n<d) = ≡.subst (λ m → coeff (tabulate (λ (k : Fin d) → coeff P (toℕ k))) m ≈ coeff P m) (FP.toℕ-fromℕ< n<d) (coeff-tabulate (λ (k : Fin d) → coeff P (toℕ k)) (fromℕ< n<d))
    pick (no ¬n<d) = trans (Lt-tabulate (λ (k : Fin d) → coeff P (toℕ k)) n (NP.≮⇒≥ ¬n<d)) (sym (lt n (NP.≮⇒≥ ¬n<d)))

module _ (as : List Carrier) (sep : Sep as) where

  d = length as

  node : Fin d → Carrier
  node = lookup as

  -- V i k = aᵢᵏ.
  V : Matrix d d
  V i k = pw (node i) (toℕ k)

  -- (V c)ᵢ = value at aᵢ of the polynomial with coefficient vector c.
  V-eval : ∀ (c : Fin d → Carrier) i → sum (λ k → V i k * c k) ≈ eval (tabulate c) (node i)
  V-eval c i = trans (sum-cong-≋ {d} (λ k → *ᴿ-comm (V i k) (c k))) (sym (eval-tabulate c (node i)))

  -- V is injective on coefficient vectors.
  V-inj : ∀ (x y : Fin d → Carrier) → (∀ i → sum (λ k → V i k * x k) ≈ sum (λ k → V i k * y k)) → ∀ k → x k ≈ y k
  V-inj x y same k = sub-zero (trans (sym (coeff-tabulate z k)) (trans (at zero≈ (toℕ k)) refl))
    where
    z = λ k → x k + (- y k)
    vanish : ∀ i → eval (tabulate z) (node i) ≈ 0#
    vanish i = trans (eval-tabulate-sub x y (node i))
      (trans (+ᴿ-cong (trans (sym (V-eval x i)) (trans (same i) (V-eval y i))) refl) (CommutativeRing.-‿inverseʳ R _))
    zero≈ : tabulate z ≈ₚ []
    zero≈ = zero-of-values as sep (tabulate z) (Lt-tabulate z) (all-fin as vanish)

  -- Solving V c = f by interpolation.
  data-of : (Fin d → Carrier) → List (Carrier × Carrier)
  data-of f = tabulate (λ i → node i , f i)

  nodes-data : ∀ f → List.map proj₁ (data-of f) ≡.≡ as
  nodes-data f = ≡.trans (LP.map-tabulate (λ i → node i , f i) proj₁) (LP.tabulate-lookup as)

  solve : ∀ (f : Fin d → Carrier) → Σ (Fin d → Carrier) (λ c → ∀ i → sum (λ k → V i k * c k) ≈ f i)
  solve f = out (interp (data-of f) (≡.subst Sep (≡.sym (nodes-data f)) sep))
    where
    out : Σ Poly (λ P → Lt (length (data-of f)) P × Fits P (data-of f)) → Σ (Fin d → Carrier) (λ c → ∀ i → sum (λ k → V i k * c k) ≈ f i)
    out (P , lt , fit) = (λ k → coeff P (toℕ k)) , λ i →
      trans (V-eval (λ k → coeff P (toℕ k)) i) (trans (eval-cong (node i) (tabulate-coeff d P lt′)) (AllP.tabulate⁻ fit i))
      where lt′ : Lt d P
            lt′ = ≡.subst (λ n → Lt n P) (LP.length-tabulate (λ i → node i , f i)) lt

  -- The inverse: column j holds the coefficients of the interpolant of the j-th unit vector.
  N : Matrix d d
  N k j = proj₁ (solve (λ i → I i j)) k

  VN : V · N ≋ I
  VN i j = proj₂ (solve (λ i′ → I i′ j)) i

  NV : N · V ≋ I
  NV k l = V-inj (λ k′ → (N · V) k′ l) (λ k′ → I k′ l) same k
    where
    V·NV : V · (N · V) ≋ V
    V·NV = λ i j → trans (sym (·-assoc V N V i j)) (trans (·-cong {A = V · N} {A′ = I} {B = V} {B′ = V} VN (λ _ _ → refl) i j) (·-identityˡ V i j))
    same : ∀ i → sum (λ k′ → V i k′ * (N · V) k′ l) ≈ sum (λ k′ → V i k′ * I k′ l)
    same i = trans (V·NV i l) (sym (·-identityʳ V i l))

  -- Grid interpolation: on n variables, evaluation at the grid aⁿ is inverted by the coefficient map.
  grid-iso : ∀ n (T : Tensor (List.replicate n d)) → act (uniform V n) (act (uniform N n) T) ≈ᵗ T
  grid-iso = act-iso V N VN NV

  grid-iso′ : ∀ n (T : Tensor (List.replicate n d)) → act (uniform N n) (act (uniform V n) T) ≈ᵗ T
  grid-iso′ = act-iso′ V N VN NV
