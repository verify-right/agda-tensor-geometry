{-# OPTIONS --safe --without-K #-}
-- The margin matrix of a tripartite table and its Smith form.
--
-- Flatten the a×b×c tables to vectors of length N = a(bc) (`flat`) and the edges to indices of
-- E = bc + (ac + ab) (`enc`/`dec`). The margin matrix Bd : N × E has the entries ∂ₛ of
-- `Algebra.TripartiteMargins`, so that for a matrix V whose rows are flattened tables
--     (V · Bd) r (enc e) = ∂₂ (table of row r) e                            (`bridge`).
-- Hence V·Bd = 0 iff every row of V is a 2-cycle (`left-kernel⇔cycles`), and the weak kernel of
-- `Integer.WeakKernel` (from the Smith certificate U·Bd·V′ = D, `Integer.Smith`) generates all
-- cycles (`cycles-generated`); its rows are cycles (`kernel-rows-cycles`). The rows of the kernel
-- matrix K that are not zero are the rows of U at the zero rows of D; their number is
-- `nullity = N − (number of Smith pivots)`, an upper bound for the rank of Z₂ = ker ∂₂ over ℤ.
-- Not proved here: that these rows are linearly independent, i.e. that rank Z₂ = nullity.
-- Reference: Smith normal form, e.g. Newman, Integral Matrices, Ch. II; homology of the
--   tripartite complex: `Algebra.TripartiteMargins`.
open import Data.Nat.Base as ℕ using (ℕ)
module Algebra.TripartiteSmith (a b c : ℕ) where

open import Data.Fin.Base as F using (Fin; combine; remQuot; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; length; filter; allFin)

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ; ∃)
open import Data.Sum.Base using ([_,_]′; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (does)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (sum-combine)
open import Integer.Smith using (Result; smith; D)
open import Integer.WeakKernel using (integerWeakKernel)
open import Freyd.Kernel ZP.+-*-commutativeRing using (WeakKernel)
import Algebra.TripartiteMargins as TM
open TM a b c

N E : ℕ
N = a ℕ.* (b ℕ.* c)
E = (b ℕ.* c) ℕ.+ ((a ℕ.* c) ℕ.+ (a ℕ.* b))

------------------------------------------------------------------------
-- Flattening

flat : Fin a → Fin b → Fin c → Fin N
flat x y z = combine x (combine y z)

unflat : Fin N → Fin a × Fin b × Fin c
unflat s = g (remQuot (b ℕ.* c) s)
  where g : Fin a × Fin (b ℕ.* c) → Fin a × Fin b × Fin c
        g (x , yz) = x , remQuot c yz

unflat-flat : ∀ x y z → unflat (flat x y z) ≡ (x , y , z)
unflat-flat x y z = trans (cong g (FP.remQuot-combine {a} {b ℕ.* c} x (combine y z))) (cong (x ,_) (FP.remQuot-combine {b} {c} y z))
  where g : Fin a × Fin (b ℕ.* c) → Fin a × Fin b × Fin c
        g (x , yz) = x , remQuot c yz

enc : Edge → Fin E
enc (e₂₃ y z) = combine y z ↑ˡ _
enc (e₁₃ x z) = (b ℕ.* c) ↑ʳ (combine x z ↑ˡ _)
enc (e₁₂ x y) = (b ℕ.* c) ↑ʳ ((a ℕ.* c) ↑ʳ combine x y)

private
  p₂₃ : Fin b × Fin c → Edge
  p₂₃ (y , z) = e₂₃ y z
  p₁₃ : Fin a × Fin c → Edge
  p₁₃ (x , z) = e₁₃ x z
  p₁₂ : Fin a × Fin b → Edge
  p₁₂ (x , y) = e₁₂ x y

dec : Fin E → Edge
dec i = [ (λ j → p₂₃ (remQuot c j))
        , (λ k → [ (λ j → p₁₃ (remQuot c j)) , (λ j → p₁₂ (remQuot b j)) ]′ (splitAt (a ℕ.* c) k)) ]′
        (splitAt (b ℕ.* c) i)

dec-enc : ∀ e → dec (enc e) ≡ e
dec-enc (e₂₃ y z) rewrite FP.splitAt-↑ˡ (b ℕ.* c) (combine y z) ((a ℕ.* c) ℕ.+ (a ℕ.* b))
  = cong p₂₃ (FP.remQuot-combine {b} {c} y z)
dec-enc (e₁₃ x z) rewrite FP.splitAt-↑ʳ (b ℕ.* c) ((a ℕ.* c) ℕ.+ (a ℕ.* b)) (combine x z ↑ˡ (a ℕ.* b))
  | FP.splitAt-↑ˡ (a ℕ.* c) (combine x z) (a ℕ.* b) = cong p₁₃ (FP.remQuot-combine {a} {c} x z)
dec-enc (e₁₂ x y) rewrite FP.splitAt-↑ʳ (b ℕ.* c) ((a ℕ.* c) ℕ.+ (a ℕ.* b)) ((a ℕ.* c) ↑ʳ combine x y)
  | FP.splitAt-↑ʳ (a ℕ.* c) (a ℕ.* b) (combine x y) = cong p₁₂ (FP.remQuot-combine {a} {b} x y)

------------------------------------------------------------------------
-- The margin matrix

-- Bd s e′ = ∂ₛ[s] evaluated at the edge dec e′.
Bd : Matrix N E
Bd s e′ = let t = unflat s in ∂ₛ (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) (dec e′)

-- A table from a flattened vector.
tab : (Fin N → ℤ) → Table
tab v x y z = v (flat x y z)

Sum≡sum : ∀ n (f : Fin n → ℤ) → Sum n f ≡ sum f
Sum≡sum ℕ.zero f = refl
Sum≡sum (ℕ.suc n) f = cong (λ t → f F.zero ℤ.+ t) (Sum≡sum n (λ i → f (F.suc i)))

-- (v · Bd)(e′) = ∂₂ (tab v) (dec e′).
bridge-vec : ∀ (v : Fin N → ℤ) e′ → sum (λ s → v s ℤ.* Bd s e′) ≡ ∂₂ (tab v) (dec e′)
bridge-vec v e′ = trans (sum-combine a (λ s → v s ℤ.* Bd s e′))
  (trans (sum-cong-≋ {a} (λ x → trans (sum-combine b _) (sum-cong-≋ {b} (λ y → step x y))))
         (sym (trans (Sum≡sum a _) (sum-cong-≋ {a} (λ x → trans (Sum≡sum b _) (sum-cong-≋ {b} (λ y → Sum≡sum c _)))))))
  where
  step : ∀ x y → sum {c} (λ z → v (flat x y z) ℤ.* Bd (flat x y z) e′)
               ≡ sum {c} (λ z → v (flat x y z) ℤ.* ∂ₛ x y z (dec e′))
  step x y = sum-cong-≋ {c} (λ z → cong (v (flat x y z) ℤ.*_)
    (cong (λ t → ∂ₛ (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) (dec e′)) (unflat-flat x y z)))

Cycle : Table → Set
Cycle T = ∀ e → ∂₂ T e ≡ + 0

-- A matrix of flattened tables is killed by Bd iff all its rows are 2-cycles.
left-kernel⇒cycles : ∀ {p} (V : Matrix p N) → V · Bd ≋ (λ _ _ → + 0) → ∀ r → Cycle (tab (V r))
left-kernel⇒cycles V h r e = trans (cong (∂₂ (tab (V r))) (sym (dec-enc e)))
  (trans (sym (bridge-vec (V r) (enc e))) (h r (enc e)))

cycles⇒left-kernel : ∀ {p} (V : Matrix p N) → (∀ r → Cycle (tab (V r))) → V · Bd ≋ (λ _ _ → + 0)
cycles⇒left-kernel V h r e′ = trans (bridge-vec (V r) e′) (h r (dec e′))

------------------------------------------------------------------------
-- Smith form and the generated cycles

K : Matrix N N
K = proj₂ (WeakKernel.ker integerWeakKernel Bd)

-- Each row of the kernel matrix is a 2-cycle.
kernel-rows-cycles : ∀ r → Cycle (tab (K r))
kernel-rows-cycles = left-kernel⇒cycles K (WeakKernel.ker-zero integerWeakKernel Bd)

-- Every family of 2-cycles is an integer combination of the rows of K.
cycles-generated : ∀ {p} (V : Matrix p N) → (∀ r → Cycle (tab (V r))) → ∃ λ (L : Matrix p N) → L · K ≋ V
cycles-generated V h = WeakKernel.ker-fact integerWeakKernel Bd V (cycles⇒left-kernel V h)

-- Number of zero rows of the Smith diagonal D of Bd: N − (number of pivots).
nullity : ℕ
nullity = length (filter (λ i → FP.all? (λ j → ZP._≟_ (D (smith Bd) i j) (+ 0)) ) (allFin N))
