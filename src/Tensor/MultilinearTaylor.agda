{-# OPTIONS --safe --without-K #-}
-- Taylor expansion of a multilinear form over a commutative semiring.
--
-- A tensor T with legs ds is a multilinear form: `evalT T (x₁,…,x_d)` contracts one leg at a time.
-- For vectors a, h (one per leg) the expansion into subsets S of legs is
--   T(a + h) = Σ_{S ⊆ [d]} T(a on S̄, h on S)                                   (`taylor`)
-- where the sum runs over `Mask ds` (`sumMask`, a nested sum over Bool per leg).
-- Each term is a partial contraction: `pc S a T` is the tensor on the legs in S obtained by
-- contracting the legs outside S with a, and  T(mix S a h) = (pc S a T)(h|S)    (`eval-mix`).
-- Hence `taylor-pc : T(a + h) = Σ_S (pc S a T)(h|S)`.
-- This is the multilinear analogue of the binomial theorem Π(x_i + y_i) = Σ_S Π_{S̄} x · Π_S y.
-- No statement is made about the rank of the terms.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.MultilinearTaylor {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Level using (Lift; lift)
open import Tensor.Finite R
open import Tensor.PartitionMask
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Points, contraction, evaluation

Vecs : Shape → Set c
Vecs []       = Lift c ⊤
Vecs (d ∷ ds) = (Fin d → Carrier) × Vecs ds

addV : ∀ {ds} → Vecs ds → Vecs ds → Vecs ds
addV {[]}     _        _        = lift tt
addV {d ∷ ds} (a , as) (h , hs) = (λ i → a i + h i) , addV as hs

contract : ∀ {d ds} → (Fin d → Carrier) → Tensor (d ∷ ds) → Tensor ds
contract {d} x T is = sum {d} (λ i → x i * T (i , is))

slice : ∀ {d ds} → Fin d → Tensor (d ∷ ds) → Tensor ds
slice i T is = T (i , is)

evalT : ∀ {ds} → Tensor ds → Vecs ds → Carrier
evalT {[]}     T _        = T tt
evalT {d ∷ ds} T (x , xs) = evalT {ds} (contract x T) xs

infixl 6 _⊞_
_⊞_ : ∀ {ds} → Tensor ds → Tensor ds → Tensor ds
(S ⊞ T) i = S i + T i

contract-cong : ∀ {d ds} (x : Fin d → Carrier) {S T : Tensor (d ∷ ds)} → S ≈ᵗ T → contract x S ≈ᵗ contract x T
contract-cong {d} x e is = sum-cong-≋ {d} (λ i → *-cong refl (e (i , is)))

contract-⊞ : ∀ {d ds} (x : Fin d → Carrier) (S T : Tensor (d ∷ ds)) → contract x (S ⊞ T) ≈ᵗ contract x S ⊞ contract x T
contract-⊞ {d} x S T is =
  trans (sum-cong-≋ {d} (λ i → distribˡ (x i) (S (i , is)) (T (i , is))))
        (∑-distrib-+ (λ i → x i * S (i , is)) (λ i → x i * T (i , is)))

contract-addV : ∀ {d ds} (x y : Fin d → Carrier) (T : Tensor (d ∷ ds)) →
  contract (λ i → x i + y i) T ≈ᵗ contract x T ⊞ contract y T
contract-addV {d} x y T is =
  trans (sum-cong-≋ {d} (λ i → distribʳ (T (i , is)) (x i) (y i)))
        (∑-distrib-+ (λ i → x i * T (i , is)) (λ i → y i * T (i , is)))

evalT-cong : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → ∀ xs → evalT S xs ≈ evalT T xs
evalT-cong {[]}     e _        = e tt
evalT-cong {d ∷ ds} e (x , xs) = evalT-cong {ds} (contract-cong x e) xs

evalT-⊞ : ∀ {ds} (S T : Tensor ds) xs → evalT (S ⊞ T) xs ≈ evalT S xs + evalT T xs
evalT-⊞ {[]}     S T _        = refl
evalT-⊞ {d ∷ ds} S T (x , xs) = trans (evalT-cong {ds} (contract-⊞ x S T) xs) (evalT-⊞ {ds} (contract x S) (contract x T) xs)

------------------------------------------------------------------------
-- Sum over subsets of legs and the mixed point

sumMask : ∀ ds → (Mask ds → Carrier) → Carrier
sumMask []       f = f tt
sumMask (d ∷ ds) f = sumMask ds (λ m → f (true , m)) + sumMask ds (λ m → f (false , m))

-- h on the legs of S, a on the others.
mix : ∀ {ds} → Mask ds → Vecs ds → Vecs ds → Vecs ds
mix {[]}     _           _        _        = lift tt
mix {d ∷ ds} (true  , m) (a , as) (h , hs) = h , mix m as hs
mix {d ∷ ds} (false , m) (a , as) (h , hs) = a , mix m as hs

taylor : ∀ {ds} (T : Tensor ds) (a h : Vecs ds) → evalT T (addV a h) ≈ sumMask ds (λ S → evalT T (mix S a h))
taylor {[]}     T a h = refl
taylor {d ∷ ds} T (x , as) (y , hs) = begin
  evalT (contract (λ i → x i + y i) T) (addV as hs)
    ≈⟨ evalT-cong {ds} (contract-addV x y T) (addV as hs) ⟩
  evalT (contract x T ⊞ contract y T) (addV as hs)
    ≈⟨ evalT-⊞ {ds} (contract x T) (contract y T) (addV as hs) ⟩
  evalT (contract x T) (addV as hs) + evalT (contract y T) (addV as hs)
    ≈⟨ +-cong (taylor {ds} (contract x T) as hs) (taylor {ds} (contract y T) as hs) ⟩
  sumMask ds (λ S → evalT (contract x T) (mix S as hs)) + sumMask ds (λ S → evalT (contract y T) (mix S as hs))
    ≈⟨ +-comm _ _ ⟩
  sumMask ds (λ S → evalT (contract y T) (mix S as hs)) + sumMask ds (λ S → evalT (contract x T) (mix S as hs))
    ∎

------------------------------------------------------------------------
-- Partial contraction

-- Legs of S, and the restriction of a point to them.
sel : ∀ ds → Mask ds → Shape
sel []       _           = []
sel (d ∷ ds) (true  , m) = d ∷ sel ds m
sel (d ∷ ds) (false , m) = sel ds m

restr : ∀ {ds} (S : Mask ds) → Vecs ds → Vecs (sel ds S)
restr {[]}     _           _        = lift tt
restr {d ∷ ds} (true  , m) (h , hs) = h , restr m hs
restr {d ∷ ds} (false , m) (h , hs) = restr m hs

-- Contract the legs outside S with a.
pc : ∀ {ds} (S : Mask ds) → Vecs ds → Tensor ds → Tensor (sel ds S)
pc {[]}     _           _        T = T
pc {d ∷ ds} (true  , m) (a , as) T (i , is) = pc m as (slice i T) is
pc {d ∷ ds} (false , m) (a , as) T = pc m as (contract a T)

pc-cong : ∀ {ds} (S : Mask ds) (a : Vecs ds) {T U : Tensor ds} → T ≈ᵗ U → pc S a T ≈ᵗ pc S a U
pc-cong {[]}     _           _        e = e
pc-cong {d ∷ ds} (true  , m) (a , as) e (i , is) = pc-cong m as (λ js → e (i , js)) is
pc-cong {d ∷ ds} (false , m) (a , as) e = pc-cong m as (contract-cong a e)

-- Exchange of two sums with a scalar.
private
  swap : ∀ {m n} (x : Fin m → Carrier) (c : Fin n → Carrier) (u : Fin n → Fin m → Carrier) →
    sum {m} (λ j → x j * sum {n} (λ i → c i * u i j)) ≈ sum {n} (λ i → c i * sum {m} (λ j → x j * u i j))
  swap {m} {n} x c u = begin
    sum {m} (λ j → x j * sum {n} (λ i → c i * u i j))  ≈⟨ sum-cong-≋ {m} (λ j → *-distribˡ-sum {n} (x j) (λ i → c i * u i j)) ⟩
    sum {m} (λ j → sum {n} (λ i → x j * (c i * u i j))) ≈⟨ ∑-comm {m} {n} (λ j i → x j * (c i * u i j)) ⟩
    sum {n} (λ i → sum {m} (λ j → x j * (c i * u i j))) ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {m} (λ j → trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm (x j) (c i)) refl) (*-assoc _ _ _)))) (sym (*-distribˡ-sum {m} (c i) (λ j → x j * u i j)))) ⟩
    sum {n} (λ i → c i * sum {m} (λ j → x j * u i j)) ∎

-- Partial contraction is linear.
pc-lin : ∀ {ds} (S : Mask ds) (a : Vecs ds) {n} (c : Fin n → Carrier) (U : Fin n → Tensor ds) →
  pc S a (λ js → sum {n} (λ i → c i * U i js)) ≈ᵗ λ is → sum {n} (λ i → c i * pc S a (U i) is)
pc-lin {[]}     _           _        c U _ = refl
pc-lin {d ∷ ds} (true  , m) (a , as) c U (i , is) = pc-lin m as c (λ k → slice i (U k)) is
pc-lin {d ∷ ds} (false , m) (a , as) {n} c U is = trans
  (pc-cong m as (λ js → swap a c (λ k j → U k (j , js))) is)
  (pc-lin m as c (λ k → contract a (U k)) is)

eval-mix : ∀ {ds} (T : Tensor ds) (S : Mask ds) (a h : Vecs ds) → evalT T (mix S a h) ≈ evalT (pc S a T) (restr S h)
eval-mix {[]}     T _           _        _        = refl
eval-mix {d ∷ ds} T (true  , m) (a , as) (h , hs) = trans
  (eval-mix {ds} (contract h T) m as hs)
  (evalT-cong {sel ds m} (λ is → pc-lin m as h (λ i → slice i T) is) (restr m hs))
eval-mix {d ∷ ds} T (false , m) (a , as) (h , hs) = eval-mix {ds} (contract a T) m as hs

-- The expansion with partial contractions as terms.
taylor-pc : ∀ {ds} (T : Tensor ds) (a h : Vecs ds) →
  evalT T (addV a h) ≈ sumMask ds (λ S → evalT (pc S a T) (restr S h))
taylor-pc {ds} T a h = trans (taylor T a h) (sumMask-cong ds (λ S → eval-mix T S a h))
  where
  sumMask-cong : ∀ ds {f g : Mask ds → Carrier} → (∀ S → f S ≈ g S) → sumMask ds f ≈ sumMask ds g
  sumMask-cong []       e = e tt
  sumMask-cong (d ∷ ds) e = +-cong (sumMask-cong ds (λ m → e (true , m))) (sumMask-cong ds (λ m → e (false , m)))
