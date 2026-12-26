{-# OPTIONS --safe --without-K #-}

-- Aitken's counting formula for standard Young tableaux.
--
-- For a partition ν with a rows (padded by zeros), n = |ν|, and
-- b_i = ν_i + (a − i),
--
--   #SYT(ν) · Π_i b_i!  =  n! · Π_{i<j} (b_i − b_j).
--
-- Here #SYT(ν) = `Arithmetic.YoungDiagram.#SYT` counts growth paths from
-- the empty shape; no hook lengths are used.  The proof is induction on n.
-- The base case n = 0 is the superfactorial identity
-- Π_{i<j}(j − i) = Π_{i<a} i!  for b = (a−1, …, 0).  The step is
-- `Arithmetic.AitkenRecursion.recursion`.
--
-- The theorem is first proved in ℤ with V(b) of
-- `Arithmetic.VandermondeShift`, then transferred to ℕ, where b is strictly
-- decreasing and every factor b_i − b_j is a truncated difference.
--
-- References:  A. C. Aitken, Proc. Roy. Soc. Edinburgh 61 (1943);
-- G. Frobenius, "Über die Charaktere der symmetrischen Gruppe" (1900).
-- R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999,
-- Cor. 7.21.6 (hook length formula) is equivalent but not used here.

module Arithmetic.AitkenFormula where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _!; _∸_; _≤_; z≤n)
import Data.Nat.Properties as ℕₚ
open import Data.Integer.Base using (ℤ; +_; 1ℤ; 0ℤ) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
import Data.Integer.Properties as ℤₚ
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; replicate; map)
import Data.Vec.Properties as Vecₚ
open import Data.Vec.Relation.Unary.All as All using (All; all?)
open import Data.Vec.Relation.Unary.All using ([]; _∷_)
open import Data.Vec.Relation.Unary.AllPairs as AP using (AllPairs)
open import Data.Vec.Relation.Unary.Linked using (Linked; [-]; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (NonZero)
import Data.Nat.Solver as NS
open NS.+-*-Solver using () renaming (solve to solveℕ; _:*_ to _:*ℕ_; _:=_ to _:=ℕ_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.IntegerSolver ℤₚ.+-*-commutativeRing using (solve; _:+_; _:*_; _:=_; :-_; con)
open import Arithmetic.DividedDifference ℤₚ.+-*-commutativeRing using (prodV)
open import Arithmetic.VandermondeShift ℤₚ.+-*-commutativeRing using (Vd)
open import Arithmetic.YoungDiagram
open import Arithmetic.AitkenRecursion

private variable
  a m n : ℕ

------------------------------------------------------------------------
-- Base case: b = (a−1, …, 1, 0)

-- c! · Π_{j<k} (m − j) = m!  when m = k + c.
prod-zeros : ∀ k c m → m ≡ k + c →
  + (c !) *ᶻ prodV (map (λ y → + m -ᶻ y) (bv (replicate k 0))) ≡ + (m !)
prod-zeros zero    c m refl = ℤₚ.*-identityʳ (+ (c !))
prod-zeros (suc k) c m refl =
  trans (cong (λ z → + (c !) *ᶻ (z *ᶻ R)) fac)
  (trans (solve 3 (λ f s r → f :* (s :* r) := s :* f :* r) refl (+ (c !)) (+ suc c) R)
  (trans (cong (_*ᶻ R) (sym (ℤₚ.pos-* (suc c) (c !))))
         (prod-zeros k (suc c) (suc k + c) (sym (ℕₚ.+-suc k c)))))
  where
    R = prodV (map (λ y → + (suc k + c) -ᶻ y) (bv (replicate k 0)))
    fac : + (suc k + c) -ᶻ + k ≡ + suc c
    fac = trans (cong (λ z → (1ℤ +ᶻ z) -ᶻ + k) (ℤₚ.pos-+ k c))
            (solve 3 (λ o K C → (o :+ (K :+ C)) :+ :- K := o :+ C) refl 1ℤ (+ k) (+ c))

-- Π_{i<j}(b_i − b_j) = Π_i b_i!  for b = (a−1, …, 0).
base-eq : ∀ a → + Fb (replicate a 0) ≡ Vd (bv (replicate a 0))
base-eq zero = refl
base-eq (suc m) =
  trans (ℤₚ.pos-* (m !) (Fb bz))
  (trans (cong (+ (m !) *ᶻ_) (base-eq m))
  (trans (ℤₚ.*-comm (+ (m !)) (Vd (bv bz)))
         (cong (Vd (bv bz) *ᶻ_) (sym pm))))
  where
    bz = replicate m 0
    pm : prodV (map (λ y → + m -ᶻ y) (bv bz)) ≡ + (m !)
    pm = trans (sym (ℤₚ.*-identityˡ _)) (prod-zeros m 0 m (sym (ℕₚ.+-identityʳ m)))

size-zero : ∀ (ν : Vec ℕ a) → size ν ≡ 0 → ν ≡ replicate a 0
size-zero []          _ = refl
size-zero (zero ∷ u)  p = cong (zero ∷_) (size-zero u p)
size-zero (suc x ∷ u) ()

all-zeros : ∀ a → All (_≡ 0) (replicate a 0)
all-zeros zero    = []
all-zeros (suc a) = refl ∷ all-zeros a

one-if-yes : ∀ {P : Set} (d : Dec P) → P → one-if d ≡ 1
one-if-yes (yes _) _ = refl
one-if-yes (no ¬p) p = ⊥-elim (¬p p)

cnt-zero : ∀ (ν : Partition a) → size (rows ν) ≡ 0 → cnt 0 ν ≡ 1
cnt-zero ν sz = one-if-yes (all? (λ x → x ℕₚ.≟ 0) (rows ν)) (subst (All (_≡ 0)) (sym (size-zero (rows ν) sz)) (all-zeros _))

Ind-zero : ∀ a → Ind a 0
Ind-zero a ν sz = trans (cong (λ z → + (z * Fb (rows ν))) (cnt-zero ν sz))
  (subst (λ r → + (1 * Fb r) ≡ + (0 !) *ᶻ Vd (bv r)) (sym (size-zero (rows ν) sz))
    (trans (cong +_ (ℕₚ.*-identityˡ _)) (trans (base-eq a) (sym (ℤₚ.*-identityˡ _)))))

-- Aitken's formula in ℤ.
aitken-ℤ : ∀ n → Ind a n
aitken-ℤ zero    = Ind-zero _
aitken-ℤ (suc n) = recursion n (aitken-ℤ n)

------------------------------------------------------------------------
-- Transfer to ℕ

-- Π of a vector of naturals.
ΠN : Vec ℕ n → ℕ
ΠN []      = 1
ΠN (x ∷ u) = x * ΠN u

-- V(b) = Π_{i<j} (b_i ∸ b_j).
Vℕ : Vec ℕ a → ℕ
Vℕ []      = 1
Vℕ (x ∷ u) = Vℕ u * ΠN (map (λ y → x ∸ y) u)

decr⇒all : ∀ {x} {u : Vec ℕ n} → Decreasing (x ∷ u) → All (_≤ x) u
decr⇒all {u = []}    _       = []
decr⇒all {u = y ∷ u} (h ∷ d) = h ∷ All.map (λ q → ℕₚ.≤-trans q h) (decr⇒all d)

decr-tail : ∀ {x} {u : Vec ℕ n} → Decreasing (x ∷ u) → Decreasing u
decr-tail {u = []}    _       = Linked.[]
  where open import Data.Vec.Relation.Unary.Linked as Linked using ([])
decr-tail {u = y ∷ u} (_ ∷ d) = d

-- If every ν_j ≤ x then every b_j ≤ x + (number of rows).
bn-bound : ∀ {x} (u : Vec ℕ m) → All (_≤ x) u → All (_≤ x + m) (bn u)
bn-bound []      []       = []
bn-bound {x = x} (z ∷ u) (p ∷ ps) =
  ℕₚ.+-mono-≤ p (ℕₚ.n≤1+n _) ∷ All.map (λ q → ℕₚ.≤-trans q (ℕₚ.+-monoʳ-≤ x (ℕₚ.n≤1+n _))) (bn-bound u ps)

-- The shifted parts of a partition are weakly decreasing (in fact strictly).
bn-pairs : ∀ (ν : Vec ℕ a) → Decreasing ν → AllPairs (λ x y → y ≤ x) (bn ν)
bn-pairs []      _ = AP.[]
bn-pairs (x ∷ u) d = bn-bound u (decr⇒all d) AP.∷ bn-pairs u (decr-tail d)

prod-bridge : ∀ {x} (u : Vec ℕ m) → All (_≤ x) u →
  prodV (map (λ y → + x -ᶻ y) (map +_ u)) ≡ + ΠN (map (λ y → x ∸ y) u)
prod-bridge []      []       = refl
prod-bridge {x = x} (z ∷ u) (p ∷ ps) =
  trans (cong₂ _*ᶻ_ (trans (ℤₚ.m-n≡m⊖n x z) (ℤₚ.⊖-≥ p)) (prod-bridge u ps))
        (sym (ℤₚ.pos-* (x ∸ z) _))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

bridge : ∀ (b : Vec ℕ a) → AllPairs (λ x y → y ≤ x) b → Vd (map +_ b) ≡ + Vℕ b
bridge []      AP.[]         = refl
bridge (x ∷ u) (ps AP.∷ pss) =
  trans (cong₂ _*ᶻ_ (bridge u pss) (prod-bridge u ps)) (sym (ℤₚ.pos-* (Vℕ u) _))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

-- Aitken's formula:  #SYT(ν) · Π b_i! = n! · V(b),  n = |ν|,
-- b_i = ν_i + a − i, with all quantities natural numbers.
aitken : ∀ (ν : Partition a) →
  #SYT ν * Fb (rows ν) ≡ (size (rows ν) !) * Vℕ (bn (rows ν))
aitken ν = ℤₚ.+-injective
  (trans (aitken-ℤ _ ν refl)
    (trans (cong (+ (size (rows ν) !) *ᶻ_) (bridge (bn (rows ν)) (bn-pairs (rows ν) (decr ν))))
           (sym (ℤₚ.pos-* (size (rows ν) !) _))))

------------------------------------------------------------------------
-- Padding by a zero row

-- Appending a zero row adds 1 to every b_i and appends b = 0.
bn-pad : ∀ (ν : Vec ℕ a) → bn (ν ∷ʳ 0) ≡ map suc (bn ν) ∷ʳ 0
bn-pad []      = refl
bn-pad {suc m} (x ∷ u) = cong₂ _∷_ (ℕₚ.+-suc x m) (bn-pad u)
  where open import Relation.Binary.PropositionalEquality using (cong₂)

-- Π (b_i + 1)
Πs : Vec ℕ a → ℕ
Πs b = ΠN (map suc b)

Πs-nz : ∀ (b : Vec ℕ a) → NonZero (Πs b)
Πs-nz []      = _
Πs-nz (x ∷ u) = ℕₚ.m*n≢0 (suc x) (Πs u) {{_}} {{Πs-nz u}}

Fb-nz : ∀ (ν : Vec ℕ a) → NonZero (Fb ν)
Fb-nz []            = _
Fb-nz {suc m} (x ∷ u) = ℕₚ.m*n≢0 ((x + m) !) (Fb u) {{(x + m) ℕₚ.!≢0}} {{Fb-nz u}}

ΠN-snoc : ∀ (w : Vec ℕ n) y → ΠN (w ∷ʳ y) ≡ ΠN w * y
ΠN-snoc []      y = trans (ℕₚ.*-identityʳ y) (sym (ℕₚ.*-identityˡ y))
ΠN-snoc (z ∷ w) y = trans (cong (z *_) (ΠN-snoc w y)) (sym (ℕₚ.*-assoc z (ΠN w) y))

-- Π b_i! is multiplied by Π (b_i + 1).
Fb-pad : ∀ (ν : Vec ℕ a) → Fb (ν ∷ʳ 0) ≡ Fb ν * Πs (bn ν)
Fb-pad []      = refl
Fb-pad {suc m} (x ∷ u) rewrite ℕₚ.+-suc x m | Fb-pad u =
  solveℕ 4 (λ s f g P → s :*ℕ f :*ℕ (g :*ℕ P) :=ℕ f :*ℕ g :*ℕ (s :*ℕ P)) refl (suc (x + m)) ((x + m) !) (Fb u) (Πs (bn u))

-- V(b) is multiplied by the same factor.
Vℕ-pad : ∀ (b : Vec ℕ a) → Vℕ (map suc b ∷ʳ 0) ≡ Vℕ b * Πs b
Vℕ-pad []      = refl
Vℕ-pad (x ∷ u) rewrite Vecₚ.map-∷ʳ (λ y → suc x ∸ y) 0 (map suc u)
                     | ΠN-snoc (map (λ y → suc x ∸ y) (map suc u)) (suc x ∸ 0)
                     | Vℕ-pad u
                     | sym (Vecₚ.map-∘ (λ y → suc x ∸ y) suc u) =
  solveℕ 4 (λ V P Q s → V :*ℕ P :*ℕ (Q :*ℕ s) :=ℕ V :*ℕ Q :*ℕ (s :*ℕ P)) refl (Vℕ u) (Πs u) (ΠN (map (λ y → x ∸ y) u)) (suc x)

-- #SYT does not depend on the number of zero rows.
#SYT-pad : ∀ (ν : Partition a) → #SYT (pad ν) ≡ #SYT ν
#SYT-pad ν = ℕₚ.*-cancelʳ-≡ (#SYT (pad ν)) (#SYT ν) (Fb ρ * P) {{ℕₚ.m*n≢0 (Fb ρ) P {{Fb-nz ρ}} {{Πs-nz (bn ρ)}}}}
  (begin
    #SYT (pad ν) * (Fb ρ * P)
      ≡⟨ cong (#SYT (pad ν) *_) (sym (Fb-pad ρ)) ⟩
    #SYT (pad ν) * Fb (ρ ∷ʳ 0)
      ≡⟨ aitken (pad ν) ⟩
    (size (ρ ∷ʳ 0) !) * Vℕ (bn (ρ ∷ʳ 0))
      ≡⟨ cong₂ (λ s v → (s !) * v) (size-pad ρ) (trans (cong Vℕ (bn-pad ρ)) (Vℕ-pad (bn ρ))) ⟩
    (size ρ !) * (Vℕ (bn ρ) * P)
      ≡⟨ sym (ℕₚ.*-assoc (size ρ !) (Vℕ (bn ρ)) P) ⟩
    ((size ρ !) * Vℕ (bn ρ)) * P
      ≡⟨ cong (_* P) (sym (aitken ν)) ⟩
    (#SYT ν * Fb ρ) * P
      ≡⟨ ℕₚ.*-assoc (#SYT ν) (Fb ρ) P ⟩
    #SYT ν * (Fb ρ * P) ∎)
  where
    ρ = rows ν
    P = Πs (bn ρ)
    open import Relation.Binary.PropositionalEquality using (cong₂)
    open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
    open ≡-Reasoning
