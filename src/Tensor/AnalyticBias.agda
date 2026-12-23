{-# OPTIONS --safe --without-K #-}
-- Zero counts of multilinear maps over a finite field on Fin q.
--
-- A d-linear map F : K^{n₁} × … × K^{n_d} → K^w is a family F o : Tensor (n₁ ∷ … ∷ n_d) of
-- coefficient tables, one per output coordinate. `evalT` contracts one leg at a time with a
-- vector (the `Tensor.Finite.act` pattern for a 1×n matrix), so it is multilinear by construction.
-- `Zero F` is the number of points x with F(x) = 0 among the N points of K^{n₁} × … × K^{n_d}
-- (the bias is Zero/N; this is the counting form of the bias of Green–Tao and Gowers–Wolf).
-- Results: Zero ≥ 1 for d ≥ 1 (`zero-≥1`); Zero = N iff F = 0 (`zero-all`, `all-zero`);
-- the table of values `evalT` at unit vectors is the coefficient (`eval-unit`).
-- References: Gowers–Wolf, "Linear forms and higher-degree uniformity for functions on F_p^n",
-- doi:10.1007/s00039-011-0115-2 (analytic rank); Lovett, "The analytic rank of tensors and its
-- applications", doi:10.19086/da.8390, Section 2.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _*_; _≤_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec)
module Tensor.AnalyticBias {q : ℕ} {_+F_ _*F_ : Fin q → Fin q → Fin q} { -F_ : Fin q → Fin q} {0F 1F : Fin q}
  (isF : IsCommutativeRing _≡_ _+F_ _*F_ -F_ 0F 1F) where

open import Level using (0ℓ)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Properties using (_≟_; all?; *↔×)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Function.Bundles using (mk↔ₛ′)
open import Function.Properties.Inverse using (↔-trans)
open import Counting.Finite using (Finite; size; to; from; strictlyInverseˡ; strictlyInverseʳ; count; vectors)
open import Counting.CountExtremes using (count-positive; count-all; all-count)

private
  ring : CommutativeRing 0ℓ 0ℓ
  ring = record { Carrier = Fin q ; _≈_ = _≡_ ; _+_ = _+F_ ; _*_ = _*F_ ; -_ = -F_ ; 0# = 0F ; 1# = 1F ; isCommutativeRing = isF }

R = CommutativeRing.commutativeSemiring ring

open import Tensor.Finite R using (Tensor; _≈ᵗ_)
open import Tensor.Index using (Shape; Index)
open import Matrix.Base (CommutativeRing.semiring ring) using (sum; sum-cong-≋; sum-zero; delta-left; I)
open CommutativeRing ring using (zeroˡ; zeroʳ)

------------------------------------------------------------------------
-- Points and evaluation

Vecs : Shape → Set
Vecs []       = ⊤
Vecs (d ∷ ds) = Vec (Fin q) d × Vecs ds

-- Contract the first leg with x, then recurse; multilinear by construction.
evalT : ∀ {ds} → Tensor ds → Vecs ds → Fin q
evalT {[]}     T tt       = T tt
evalT {d ∷ ds} T (x , xs) = evalT {ds} (λ is → sum {d} (λ i → lookup x i *F T (i , is))) xs

evalT-cong : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → ∀ xs → evalT S xs ≡ evalT T xs
evalT-cong {[]}     e tt       = e tt
evalT-cong {d ∷ ds} e (x , xs) =
  evalT-cong {ds} (λ is → sum-cong-≋ {d} (λ i → cong (lookup x i *F_) (e (i , is)))) xs

-- The zero tensor evaluates to zero.
evalT-null : ∀ {ds} {T : Tensor ds} → (∀ i → T i ≡ 0F) → ∀ xs → evalT T xs ≡ 0F
evalT-null {[]}     z tt       = z tt
evalT-null {d ∷ ds} z (x , xs) = evalT-null {ds}
  (λ is → trans (sum-cong-≋ {d} (λ i → trans (cong (lookup x i *F_) (z (i , is))) (zeroʳ (lookup x i)))) (sum-zero d)) xs

zeros : ∀ ds → Vecs ds
zeros []       = tt
zeros (d ∷ ds) = tabulate (λ _ → 0F) , zeros ds

-- A multilinear map of at least one leg vanishes at the origin.
eval-origin : ∀ {d ds} (T : Tensor (d ∷ ds)) → evalT T (zeros (d ∷ ds)) ≡ 0F
eval-origin {d} {ds} T = evalT-null {ds}
  (λ is → trans (sum-cong-≋ {d} (λ i → trans (cong (_*F _) (lookup∘tabulate (λ _ → 0F) i)) (zeroˡ (T (i , is))))) (sum-zero d))
  (zeros ds)

-- Unit vectors select a coefficient.
units : ∀ {ds} → Index ds → Vecs ds
units {[]}     tt       = tt
units {d ∷ ds} (j , js) = tabulate (I j) , units js

eval-unit : ∀ {ds} (T : Tensor ds) (i : Index ds) → evalT T (units i) ≡ T i
eval-unit {[]}     T tt       = refl
eval-unit {d ∷ ds} T (j , js) = trans
  (evalT-cong {ds} (λ is → trans (sum-cong-≋ {d} (λ l → cong (_*F _) (lookup∘tabulate (I j) l))) (delta-left j (λ l → T (l , is)))) (units js))
  (eval-unit {ds} (λ is → T (j , is)) js)

------------------------------------------------------------------------
-- Counting zeros

finite-× : ∀ {A B : Set} → Finite A → Finite B → Finite (A × B)
finite-× A B = record
  { size = size A * size B
  ; enumerate = ↔-trans *↔× (mk↔ₛ′ (λ { (i , j) → to A i , to B j }) (λ { (a , b) → from A a , from B b })
      (λ { (a , b) → cong₂ _,_ (strictlyInverseˡ A a) (strictlyInverseˡ B b) })
      (λ { (i , j) → cong₂ _,_ (strictlyInverseʳ A i) (strictlyInverseʳ B j) })) }
  where open import Data.Nat.Base using (_*_)
        open import Relation.Binary.PropositionalEquality using (cong₂)

points : ∀ ds → Finite (Vecs ds)
points []       = record { size = 1 ; enumerate = mk↔ₛ′ (λ _ → tt) (λ _ → zero) (λ { tt → refl }) (λ { zero → refl ; (suc ()) }) }
points (d ∷ ds) = finite-× (vectors q d) (points ds)

-- Total number of points.
N : Shape → ℕ
N ds = size (points ds)

-- A multilinear map with w output coordinates.
Map : ℕ → Shape → Set
Map w ds = Fin w → Tensor ds

Vanishes : ∀ {w ds} → Map w ds → Vecs ds → Set
Vanishes F x = ∀ o → evalT (F o) x ≡ 0F

vanishes? : ∀ {w ds} (F : Map w ds) (x : Vecs ds) → Dec (Vanishes F x)
vanishes? F x = all? (λ o → evalT (F o) x ≟ 0F)

-- Number of points where F vanishes.
Zero : ∀ {w ds} → Map w ds → ℕ
Zero {ds = ds} F = count (points ds) (vanishes? F)

zero-≥1 : ∀ {w d ds} (F : Map w (d ∷ ds)) → 1 ≤ Zero F
zero-≥1 {d = d} {ds} F = count-positive (points (d ∷ ds)) (vanishes? F) (tabulate (λ _ → 0F) , zeros ds)
  (λ o → eval-origin (F o))

-- Zero is N when F is zero ...
zero-all : ∀ {w ds} (F : Map w ds) → (∀ o i → F o i ≡ 0F) → Zero F ≡ N ds
zero-all {ds = ds} F z = count-all (points ds) (vanishes? F) (λ x o → evalT-null (z o) x)

-- ... and only then.
all-zero : ∀ {w ds} (F : Map w ds) → Zero F ≡ N ds → ∀ o i → F o i ≡ 0F
all-zero {ds = ds} F e o i = trans (sym (eval-unit (F o) i)) (all-count (points ds) (vanishes? F) e (units i) o)
