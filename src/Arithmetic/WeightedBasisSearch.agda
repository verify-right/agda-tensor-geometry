{-# OPTIONS --safe --without-K #-}
-- Exhaustive search for a weighted determinant basis of maximal score.
--
-- A pool of N integer rows P s (length n) with natural weights H s is given; a basis is a selection v of n pool
-- rows, with rows P (v a) and weights H (v a), and matrix X v. For a prime p the score of a selection with
-- det X v = p^e · u, p ∤ u, is  Σₐ H (v a) − e. Maximising it over all N^n selections is done by enumeration
-- (`allSel`) with a fold that keeps the best admissible selection; singular selections (det = 0) are skipped.
-- No complexity claim is made. `certificate` extracts the one-row exchange certificate of the optimum, which
-- `Arithmetic.WeightedBasisConverse` and `exchange-optimal` validate independently.
--   `search` returns either evidence that every selection is singular, or an admissible selection b with its
--   decomposition of det X b such that every admissible selection v, with any decomposition of det X v, satisfies
--   score v ≤ score b, written without subtraction as  Σ H_v + e_b ≤ Σ H_b + e_v   (`Best.optimal`).
-- Ties are kept in favour of the selection found later in the enumeration; repeated rows give singular selections
-- and are skipped; for n = 0 the empty selection has det 1 and score 0.
-- Proof obligations: the score order is total and transitive (`⪯-trans`), the exponent e does not depend on the
-- decomposition (`Arithmetic.IntegerValuation.unique`), and the enumeration is complete (`allSel-complete`).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ)
module Arithmetic.WeightedBasisSearch (q : ℕ) (pp : Prime (suc (suc q))) {N n : ℕ}
  (P : Fin N → Fin n → ℤ) (H : Fin N → ℕ) where

open import Data.Nat.Base as ℕ using (zero; _≤_; _+_)
import Data.Nat.Properties as NP
import Data.Nat.Tactic.RingSolver as NS
import Data.Fin.Base as Fin
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup; map)
open import Data.List.Base as List using (List; []; _∷_; concat; allFin)
import Data.List.Base
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-concat⁺′; ∈-map⁺; ∈-allFin)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.IntegerValuation q pp using (Decomposition; decomposition; decompose; unique)
open Decomposition using (exponent′; coprime′; equation′)
open import Data.Integer.Divisibility.Signed using (divides)
open import Data.Nat.Primality using (prime⇒nonZero)

p : ℕ
p = suc (suc q)

Sel : Set
Sel = Vec (Fin N) n

-- The matrix and weights of a selection.
X : Sel → Matrix n n
X v = lookup (map P v)

HW : Sel → Fin n → ℕ
HW v = lookup (map H v)

e : ∀ {d} → Decomposition d → ℕ
e = exponent′

-- No decomposition of 0.
no-decomposition-zero : Decomposition (ℤ.+ 0) → ⊥
no-decomposition-zero (decomposition ex u eq np) = np (divides (ℤ.+ 0) u0)
  where
  instance _ = prime⇒nonZero pp
  instance _ = NP.m^n≢0 p ex
  u0 : u ≡ ℤ.+ 0 ℤ.* ℤ.+ p
  u0 = trans (ZP.*-cancelˡ-≡ (pw p ex) u ℤ.0ℤ (trans (sym eq) (sym (ZP.*-zeroʳ (pw p ex))))) refl

private
  rearr₁ : ∀ a b c d → (a + b) + (c + d) ≡ (a + d) + (c + b)
  rearr₁ = NS.solve-∀
  rearr₂ : ∀ a b c d → (a + b) + (c + d) ≡ (c + b) + (a + d)
  rearr₂ = NS.solve-∀

-- Score order, transitivity.
⪯-trans : ∀ Sw eB SB eD eV Sv → Sw + eB ≤ SB + eD → SB + eV ≤ Sv + eB → Sw + eV ≤ Sv + eD
⪯-trans Sw eB SB eD eV Sv h₁ h₂ = NP.+-cancelʳ-≤ (SB + eB) _ _ (subst₂ _≤_ eq₁ eq₂ (NP.+-mono-≤ h₁ h₂))
  where
  eq₁ : (Sw + eB) + (SB + eV) ≡ (Sw + eV) + (SB + eB)
  eq₁ = rearr₁ Sw eB SB eV
  eq₂ : (SB + eD) + (Sv + eB) ≡ (Sv + eD) + (SB + eB)
  eq₂ = rearr₂ SB eD Sv eB

-- The best selection of a list.
record Best (xs : List Sel) : Set where
  field
    sel : Sel
    mem : sel ∈ xs
    dec : Decomposition (det (X sel))
    optimal : ∀ v → v ∈ xs → ∀ (D : Decomposition (det (X v))) → sumN (HW v) + e dec ≤ sumN (HW sel) + e D

Search : List Sel → Set
Search xs = (∀ v → v ∈ xs → det (X v) ≡ ℤ.+ 0) ⊎ Best xs

private
  uniq : ∀ v (nz : det (X v) E.≢ ℤ.+ 0) (D : Decomposition (det (X v))) → e (decompose (det (X v)) nz) ≡ e D
  uniq v nz D = unique (decompose (det (X v)) nz) D

  sing⇒nodec : ∀ v → det (X v) ≡ ℤ.+ 0 → Decomposition (det (X v)) → ⊥
  sing⇒nodec v z D = no-decomposition-zero (subst Decomposition z D)

  -- Extending a search by one selection.
  extend : ∀ v xs → Search xs → Search (v ∷ xs)
  extend v xs s with det (X v) ZP.≟ ℤ.+ 0
  extend v xs (inj₁ sing) | yes z = inj₁ λ { w (here refl) → z ; w (there w∈) → sing w w∈ }
  extend v xs (inj₂ B) | yes z = inj₂ record
    { sel = Best.sel B ; mem = there (Best.mem B) ; dec = Best.dec B
    ; optimal = λ { w (here refl) D → ⊥-elim (sing⇒nodec w z D) ; w (there w∈) D → Best.optimal B w w∈ D } }
  extend v xs (inj₁ sing) | no nz = inj₂ record
    { sel = v ; mem = here refl ; dec = Dv
    ; optimal = λ { w (here refl) D → NP.≤-reflexive (cong (sumN (HW w) +_) (uniq w nz D))
                  ; w (there w∈) D → ⊥-elim (sing⇒nodec w (sing w w∈) D) } }
    where Dv = decompose (det (X v)) nz
  extend v xs (inj₂ B) | no nz with NP.≤-total (sumN (HW v) + e (Best.dec B)) (sumN (HW (Best.sel B)) + e Dv)
    where Dv = decompose (det (X v)) nz
  ... | inj₁ v⪯B = inj₂ record
    { sel = Best.sel B ; mem = there (Best.mem B) ; dec = Best.dec B
    ; optimal = λ { w (here refl) D → subst (λ t → sumN (HW w) + e (Best.dec B) ≤ sumN (HW (Best.sel B)) + t) (uniq w nz D) v⪯B
                  ; w (there w∈) D → Best.optimal B w w∈ D } }
  ... | inj₂ B⪯v = inj₂ record
    { sel = v ; mem = here refl ; dec = decompose (det (X v)) nz
    ; optimal = λ { w (here refl) D → NP.≤-reflexive (cong (sumN (HW w) +_) (uniq w nz D))
                  ; w (there w∈) D → ⪯-trans (sumN (HW w)) (e (Best.dec B)) (sumN (HW (Best.sel B))) (e D)
                      (e (decompose (det (X v)) nz)) (sumN (HW v)) (Best.optimal B w w∈ D) B⪯v } }

search : ∀ xs → Search xs
search [] = inj₁ (λ v ())
search (v ∷ xs) = extend v xs (search xs)

------------------------------------------------------------------------
-- Enumeration of all selections.

allSel : ∀ k → List (Vec (Fin N) k)
allSel zero = [] ∷ []
allSel (suc k) = concat (List.map (λ x → List.map (x ∷_) (allSel k)) (allFin N))

allSel-complete : ∀ k (v : Vec (Fin N) k) → v ∈ allSel k
allSel-complete zero [] = here refl
allSel-complete (suc k) (x ∷ v) =
  ∈-concat⁺′ (∈-map⁺ (x ∷_) (allSel-complete k v)) (∈-map⁺ (λ y → List.map (y ∷_) (allSel k)) (∈-allFin x))

-- Either every selection is singular, or a best selection exists, over all N^n selections.
optimum : Search (allSel n)
optimum = search (allSel n)

------------------------------------------------------------------------
-- One-row exchange certificate of the optimum.

open import Data.Vec.Base using (_[_]≔_; tabulate)
import Data.Vec.Properties as VP
open import Matrix.Determinant ZP.+-*-commutativeRing using (D)
open import Arithmetic.WeightedBasis using (replace)
open import Arithmetic.WeightedBasisConverse using (upd; score⇔exchange; inequality⇔divides)
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Fin.Base using (Fin)
import Function.Bundles
open Decomposition using (cofactor)

-- Replacing row i of the basis X v by pool row s is the basis of the selection v [ i ]≔ s.
replace-sel : ∀ v i s → replace (X v) i (P s) ≡ det (X (v [ i ]≔ s))
replace-sel v i s = trans (cong (λ r → D (r [ i ]≔ P s)) (VP.tabulate∘lookup (map P v)))
  (trans (cong D (sym (VP.map-[]≔ P v i)))
    (sym (cong D (VP.tabulate∘lookup (map P (v [ i ]≔ s))))))

hw-upd : ∀ {k} (v : Vec (Fin N) k) i s a → lookup (map H (v [ i ]≔ s)) a ≡ upd (lookup (map H v)) i (H s) a
hw-upd (x ∷ v) Fin.zero s Fin.zero = refl
hw-upd (x ∷ v) Fin.zero s (Fin.suc a) = refl
hw-upd (x ∷ v) (Fin.suc i) s Fin.zero = refl
hw-upd (x ∷ v) (Fin.suc i) s (Fin.suc a) = hw-upd v i s a

sumN-cong : ∀ {k} {f g : Fin k → ℕ} → (∀ a → f a ≡ g a) → sumN f ≡ sumN g
sumN-cong {zero} e = refl
sumN-cong {suc k} e = cong₂ _+_ (e Fin.zero) (sumN-cong (λ a → e (Fin.suc a)))
  where open E using (cong₂)

-- p^(H s + v) ∣ p^(H_b i) · D(X b [i := s]) unless that determinant is 0.
PoolExchange : Sel → ℕ → Set
PoolExchange b vb = ∀ s i → replace (X b) i (P s) ≡ ℤ.+ 0 ⊎ pw p (H s + vb) ∣ pw p (HW b i) ℤ.* replace (X b) i (P s)

certificate : (B : Best (allSel n)) → PoolExchange (Best.sel B) (e (Best.dec B))
certificate B s i with det (X v′) ZP.≟ ℤ.+ 0
  where v′ = Best.sel B [ i ]≔ s
... | yes z = inj₁ (trans (replace-sel (Best.sel B) i s) z)
... | no nz = inj₂ (subst (λ t → pw p (H s + e (Best.dec B)) ∣ pw p (HW (Best.sel B) i) ℤ.* t) (sym rep)
      (Function.Bundles.Equivalence.to (inequality⇔divides pp (e D′) (cofactor D′) (Decomposition.coprime′ D′) (H s) (e (Best.dec B)) (HW (Best.sel B) i))
        (Function.Bundles.Equivalence.to (score⇔exchange (HW (Best.sel B)) i (H s) (e (Best.dec B)) (e D′)) ineq)))
  where
  b = Best.sel B
  v′ = b [ i ]≔ s
  D′ : Decomposition (det (X v′))
  D′ = decompose (det (X v′)) nz
  rep : replace (X b) i (P s) ≡ pw p (e D′) ℤ.* cofactor D′
  rep = trans (replace-sel b i s) (Decomposition.equation′ D′)
  ineq : sumN (upd (HW b) i (H s)) + e (Best.dec B) ≤ sumN (HW b) + e D′
  ineq = subst (λ t → t + e (Best.dec B) ≤ sumN (HW b) + e D′) (sumN-cong (hw-upd b i s))
           (Best.optimal B v′ (allSel-complete n v′) D′)
