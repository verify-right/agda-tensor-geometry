{-# OPTIONS --safe --without-K #-}
-- Order-2 tensor transport of the diagonal restriction criterion.
--
-- The diagonal tensor Δ(p^b) of shape [n, n] has entries p^(b i) at (i, i) and 0 elsewhere. A restriction
-- `Tensor.Restriction.Restricts Δ(p^b) Δ(p^a)` acts by one matrix per leg, (L, B), and unfolds to
--     Σ_j L(i,j) · p^(b j) · B(i′,j)     (`act2`),
-- the matrix product L · diag(p^b) · Bᵀ of `Arithmetic.DiagonalNecessity.T`. Hence restriction of order-2
-- diagonal tensors is equivalent to the matrix equations of `Arithmetic.DiagonalCriterion`:
--   Δ(p^b) ⟶ Δ(p^a)   iff   cum a k ≤ cum b k for all k  (lists of exponents).
-- Tensors of order ≥ 3 are not treated here.
module Arithmetic.DiagonalRestriction where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (yes; no)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
open import Arithmetic.DiagonalNecessity using (pw; T; sum-single)
open import Arithmetic.WeightedKernel using (when≡; when-same; when-diff)

-- Δ(p^b) of shape [n, n].
Δ : ∀ {n} → ℕ → (Fin n → ℕ) → Tensor (n ∷ n ∷ [])
Δ p b (i , j , tt) = when≡ i j (pw p (b i))

-- Unfolding `act` on a diagonal tensor.
act2 : ∀ {m n} p (b : Fin n → ℕ) (L : Matrix m n) (B : Matrix m n) (i i′ : Fin m) →
  act (L ∷ B ∷ []) (Δ p b) (i , i′ , tt) ≡ T p b L (λ j k → B k j) i i′
act2 {m} {n} p b L B i i′ = sum-cong-≋ {n} (λ j →
  trans (cong (λ z → L i j ℤ.* z) (inner j)) (reorder (L i j) (B i′ j) (pw p (b j))))
  where
  reorder : ∀ x y z → x ℤ.* (y ℤ.* z) ≡ x ℤ.* (z ℤ.* y)
  reorder = solve-∀
  inner : ∀ j → sum (λ k → B i′ k ℤ.* when≡ j k (pw p (b j))) ≡ B i′ j ℤ.* pw p (b j)
  inner j = trans (sum-single j (λ k → B i′ k ℤ.* when≡ j k (pw p (b j)))
                     (λ k ne → trans (cong (λ z → B i′ k ℤ.* z) (when-diff j k (pw p (b j)) (λ e → ne (sym e)))) (ZP.*-zeroʳ (B i′ k))))
                  (cong (λ z → B i′ j ℤ.* z) (when-same j (pw p (b j))))

-- Restriction ⇒ the matrix equations.
restricts⇒equations : ∀ {m n} p (a : Fin m → ℕ) (b : Fin n → ℕ) → Restricts (Δ p b) (Δ p a) →
  Σ (Matrix m n) λ L → Σ (Matrix n m) λ R →
    (∀ i → T p b L R i i ≡ pw p (a i)) × (∀ i i′ → i ≢ i′ → T p b L R i i′ ≡ ℤ.+ 0)
restricts⇒equations p a b (restricts (L ∷ B ∷ []) wit) = L , (λ j k → B k j) , dg , od
  where
  dg : ∀ i → T p b L (λ j k → B k j) i i ≡ pw p (a i)
  dg i = trans (sym (act2 p b L B i i)) (trans (wit (i , i , tt)) (when-same i (pw p (a i))))
  od : ∀ i i′ → i ≢ i′ → T p b L (λ j k → B k j) i i′ ≡ ℤ.+ 0
  od i i′ ne = trans (sym (act2 p b L B i i′)) (trans (wit (i , i′ , tt)) (when-diff i i′ (pw p (a i)) ne))

-- The matrix equations ⇒ restriction.
equations⇒restricts : ∀ {m n} p (a : Fin m → ℕ) (b : Fin n → ℕ) (L : Matrix m n) (R : Matrix n m) →
  (∀ i → T p b L R i i ≡ pw p (a i)) → (∀ i i′ → i ≢ i′ → T p b L R i i′ ≡ ℤ.+ 0) → Restricts (Δ p b) (Δ p a)
equations⇒restricts p a b L R dg od = restricts (L ∷ (λ k j → R j k) ∷ []) wit
  where
  wit : act (L ∷ (λ k j → R j k) ∷ []) (Δ p b) ≈ᵗ Δ p a
  wit (i , i′ , tt) = trans (act2 p b L (λ k j → R j k) i i′) (go i i′ (i ≟ i′))
    where
    go : ∀ i i′ → (d : Relation.Nullary.Dec (i ≡ i′)) → T p b L R i i′ ≡ when≡ i i′ (pw p (a i))
    go i .i (yes refl) = trans (dg i) (sym (when-same i (pw p (a i))))
    go i i′ (no ne) = trans (od i i′ ne) (sym (when-diff i i′ (pw p (a i)) ne))

------------------------------------------------------------------------
-- The criterion for order-2 diagonal tensors with exponent lists.
open import Data.List.Base using (length; lookup)
open import Arithmetic.Profile using (cum)
import Arithmetic.DiagonalCriterion as DC

-- cumulative domination ⇒ restriction.
dominates⇒restricts : ∀ (p′ : ℕ) (as S : List ℕ) → (∀ k → cum as k ℕ.≤ cum S k) →
  Restricts (Δ (suc (suc p′)) (lookup S)) (Δ (suc (suc p′)) (lookup as))
dominates⇒restricts p′ as S dom = equations⇒restricts (suc (suc p′)) (lookup as) (lookup S) L R D.diagonal D.off-diagonal
  where module D = DC.Sufficient p′ as S dom
        L = D.L
        R = D.R

-- restriction ⇒ cumulative domination.
restricts⇒dominates : ∀ (p′ : ℕ) (as S : List ℕ) →
  Restricts (Δ (suc (suc p′)) (lookup S)) (Δ (suc (suc p′)) (lookup as)) → ∀ k → cum as k ℕ.≤ cum S k
restricts⇒dominates p′ as S r with restricts⇒equations (suc (suc p′)) (lookup as) (lookup S) r
... | L , R , dg , od = DC.necessary p′ as S L R dg od

-- Copy cost: restriction from r copies of the source.
open import Arithmetic.Matching using (rep)
open import Arithmetic.Domination using (_⊴[_]_)

copy-cost : ∀ (p′ r : ℕ) (as S : List ℕ) → as ⊴[ r ] S →
  Restricts (Δ (suc (suc p′)) (lookup (rep r S))) (Δ (suc (suc p′)) (lookup as))
copy-cost p′ r as S h = dominates⇒restricts p′ as (rep r S) (DC.dominates⇒copies r as S h)
