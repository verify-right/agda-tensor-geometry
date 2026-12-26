{-# OPTIONS --safe --without-K #-}
-- Tensor powers of the determinant tensor, Δ_a^{⊗k}, on words of length k·a.
--
-- Read the positions 1..k·a in consecutive blocks of a letters, the column-read tableau of shape
-- a^k (k columns of height a). The coefficient of Δ_a^{⊗k} at a word w = u₁ ++ … ++ u_k is
-- ε(u₁)⋯ε(u_k) (`Δpow`). This is the Specht vector v_t of the column-read tableau t, written in
-- the column-antisymmetrized form Σ_{σ ∈ C_t} sgn(σ) σ·w_t (C_t = column group).
-- Results:
--   * `box-++`:     Σ over words of length a + n = Σ over u of length a, Σ over v of length n, F(u ++ v);
--   * `norm-Δpow`:  ‖Δ_a^{⊗k}‖² = (a!)^k;
--   * `covariance-Δpow`: g^{⊗ka} Δ_a^{⊗k} = det(g)^k · Δ_a^{⊗k} for every a×a integer matrix g
--     (action `act-power` of `Tensor.DeterminantTensor`).
-- Not formalized: Specht vectors of arbitrary tableaux and their equivariance σ·v_t = v_{σt}; see the
-- note at the end of the module.
module Tensor.DeterminantTensorPower where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _!)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; take; drop; splitAt)
open import Data.Vec.Properties using (map-++)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-scale; term; det)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Matrix.Base R.semiring using (Matrix)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Tensor.WordBasis using (Word; inner)
open import Tensor.DeterminantTensor using (Δ; act-power; norm-Δ; covariance)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

powZ : ℤ → ℕ → ℤ
powZ x zero = + 1
powZ x (suc k) = x ⊗ powZ x k

------------------------------------------------------------------------
-- Blocks of words

box-++ : ∀ {m} a {n} (F : Vec (Fin m) (a + n) → ℤ) →
  box {d = a + n} F ≡ box {d = a} (λ u → box {d = n} (λ v → F (u ++ v)))
box-++ zero F = refl
box-++ {m} (suc a) F = sum-cong-≋ {m} (λ x → box-++ a (λ v → F (x ∷ v)))

take-++ : ∀ {m} a {n} (u : Vec (Fin m) a) (v : Vec (Fin m) n) → take a (u ++ v) ≡ u
take-++ zero [] v = refl
take-++ (suc a) (x ∷ u) v = cong (x ∷_) (take-++ a u v)

drop-++ : ∀ {m} a {n} (u : Vec (Fin m) a) (v : Vec (Fin m) n) → drop a (u ++ v) ≡ v
drop-++ zero [] v = refl
drop-++ (suc a) (x ∷ u) v = drop-++ a u v

term-++ : ∀ {m n₁ n₂} (rs : Vec (Fin m → ℤ) n₁) (rs′ : Vec (Fin m → ℤ) n₂) (x : Vec (Fin m) n₁) (y : Vec (Fin m) n₂) →
  term (rs ++ rs′) (x ++ y) ≡ term rs x ⊗ term rs′ y
term-++ [] rs′ [] y = sym (Z.*-identityˡ _)
term-++ (r ∷ rs) rs′ (a ∷ x) y = trans (cong (r a ⊗_) (term-++ rs rs′ x y)) (sym (Z.*-assoc (r a) _ _))

------------------------------------------------------------------------
-- Δ_a^{⊗k}

Δpow : ∀ a k → Word a (k * a) → ℤ
Δpow a zero w = + 1
Δpow a (suc k) w = ε (take a w) ⊗ Δpow a k (drop a w)

Δpow-++ : ∀ a k (u : Word a a) (v : Word a (k * a)) → Δpow a (suc k) (u ++ v) ≡ ε u ⊗ Δpow a k v
Δpow-++ a k u v = cong₂ _⊗_ (cong ε (take-++ a u v)) (cong (Δpow a k) (drop-++ a u v))

-- every word of length a + n is u ++ v
split : ∀ {m} a {n} (w : Vec (Fin m) (a + n)) → w ≡ take a w ++ drop a w
split a w = proj₂ (proj₂ (splitAt a w))

norm-Δpow : ∀ a k → inner (Δpow a k) (Δpow a k) ≡ powZ (+ (a !)) k
norm-Δpow a zero = refl
norm-Δpow a (suc k) =
  trans (box-++ a (λ w → Δpow a (suc k) w ⊗ Δpow a (suc k) w))
  (trans (box-cong {d = a} (λ u → box-cong {d = k * a} (λ v → step u v)))
  (trans (box-cong {d = a} (λ u → box-scale {d = k * a} (ε u ⊗ ε u) (λ v → Δpow a k v ⊗ Δpow a k v)))
  (trans (box-cong {d = a} (λ u → Z.*-comm (ε u ⊗ ε u) _))
  (trans (box-scale {d = a} (inner (Δpow a k) (Δpow a k)) (λ u → ε u ⊗ ε u))
  (trans (cong₂ _⊗_ (norm-Δpow a k) (norm-Δ a)) (Z.*-comm (powZ (+ (a !)) k) (+ (a !))))))))
  where
  step : ∀ u v → Δpow a (suc k) (u ++ v) ⊗ Δpow a (suc k) (u ++ v) ≡ (ε u ⊗ ε u) ⊗ (Δpow a k v ⊗ Δpow a k v)
  step u v = trans (cong₂ _⊗_ (Δpow-++ a k u v) (Δpow-++ a k u v))
    (solve 2 (λ e f → (e :* f) :* (e :* f) := (e :* e) :* (f :* f)) refl (ε u) (Δpow a k v))

------------------------------------------------------------------------
-- Covariance

private
  cov-++ : ∀ {a} (g : Matrix a a) k →
    (∀ w → act-power g (Δpow a k) w ≡ Δpow a k w ⊗ powZ (det g) k) →
    ∀ (u : Word a a) (v : Word a (k * a)) →
    act-power g (Δpow a (suc k)) (u ++ v) ≡ Δpow a (suc k) (u ++ v) ⊗ powZ (det g) (suc k)
  cov-++ {a} g k ih u v =
    trans (box-++ a (λ x → Δpow a (suc k) x ⊗ term (map g (u ++ v)) x))
    (trans (box-cong {d = a} (λ x → trans (box-cong {d = k * a} (λ y → pt x y))
        (box-scale {d = k * a} (c x) (λ y → Δpow a k y ⊗ term (map g v) y))))
    (trans (box-cong {d = a} (λ x → Z.*-comm (c x) (act-power g (Δpow a k) v)))
    (trans (box-scale {d = a} (act-power g (Δpow a k) v) c)
    (trans (cong₂ _⊗_ (ih v) (covariance g u))
      (trans (solve 4 (λ f dk e d → (f :* dk) :* (e :* d) := (e :* f) :* (d :* dk)) refl (Δpow a k v) (powZ (det g) k) (ε u) (det g))
        (cong (_⊗ powZ (det g) (suc k)) (sym (Δpow-++ a k u v))))))))
    where
    c : Word a a → ℤ
    c x = ε x ⊗ term (map g u) x
    pt : ∀ x y → Δpow a (suc k) (x ++ y) ⊗ term (map g (u ++ v)) (x ++ y) ≡ c x ⊗ (Δpow a k y ⊗ term (map g v) y)
    pt x y = trans (cong₂ _⊗_ (Δpow-++ a k x y) (trans (cong (λ rs → term rs (x ++ y)) (map-++ g u v)) (term-++ (map g u) (map g v) x y)))
      (solve 4 (λ e f t s → (e :* f) :* (t :* s) := (e :* t) :* (f :* s)) refl (ε x) (Δpow a k y) (term (map g u) x) (term (map g v) y))

covariance-Δpow : ∀ {a} (g : Matrix a a) k (w : Word a (k * a)) →
  act-power g (Δpow a k) w ≡ Δpow a k w ⊗ powZ (det g) k
covariance-Δpow g zero [] = refl
covariance-Δpow {a} g (suc k) w =
  subst (λ x → act-power g (Δpow a (suc k)) x ≡ Δpow a (suc k) x ⊗ powZ (det g) (suc k)) (sym (split a w))
    (cov-++ g k (covariance-Δpow g k) (take a w) (drop a w))

-- Not formalized: Specht vectors v_t for arbitrary tableaux t. For a tableau given by a permutation τ
-- of the positions (column c, row r ↦ position τ(c·a + r)), v_τ(w) = Δ_a^{⊗k}(τ·w); equivariance
-- σ·v_τ = v_{σ∘τ} is then definitional, but ‖v_τ‖² = (a!)^k needs invariance of the word sum `box`
-- under the permutation action on words, which is not available.
