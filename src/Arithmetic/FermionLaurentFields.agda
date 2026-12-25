{-# OPTIONS --safe --without-K #-}
-- Laurent-valued fields of the fermion algebra.
--
-- E = `End` is the ring of laurentRing-linear operators on functions
-- State n → Laurent (`Algebra.LinearEndomorphism`); `laurentCentral` embeds
-- the Laurent ring centrally. The field with label (side, j) is the divided
-- derivative of order j: its creation and annihilation parts are
--
--   C (s,j) = Σ_r  binom(r,j) T^{e_s(r−j)}          · c_r
--   A (s,j) = Σ_r  negativeChoose(r,j) T^{e_s(−r−1−j)} · a_r
--
-- where e_true d = d, e_false d = 0 (`fieldExponent`: the first variable is
-- set to 1, the second is the Laurent indeterminate T).
--
-- Source: Lean `Fermion.creationCoeff`, `annihilationCoeff`, `fieldExponent`
-- (WickPolynomial.lean) and `fieldMatrix` (WickNormalMatrix.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/
-- Differences from the Lean: a matrix entry (α, β) is `ap T (δS β) α`
-- (column-vector convention); with this convention the Lean creation
-- operator c_r is `op false r` and the annihilation operator a_r is
-- `op true r` of `Arithmetic.FermionWick`, which uses the transposed names.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
module Arithmetic.FermionLaurentFields (n : ℕ) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; map; _++_; length; [])
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ; _*_; -_; _-_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Laurent
open import Algebra.Wick using (CentralEmbedding; module Algebra)
open import Arithmetic.FermionBasis using (State; choose)
open import Algebra.LinearEndomorphism laurentRing (State n)
open import Arithmetic.FermionModes using (occ; erase; wedgeSign; negativeChoose; ι; listMode; blockMode)
open import Arithmetic.FermionLaurentActions
open import Arithmetic.FermionOperators laurentRing using (act)
open import Arithmetic.FermionWick laurentRing n using (op)

-- (1) The Laurent ring acts centrally on Laurent-valued operators.
laurentCentral : CentralEmbedding laurentRing End
laurentCentral = centralEmbedding

------------------------------------------------------------------------
-- Finite sums of operators

sumL : ∀ {m} → (Fin m → Lin) → Lin
sumL {zero}  F = 0ᴸ
sumL {suc m} F = F zero +ᴸ sumL (λ i → F (suc i))

ap-sumL : ∀ {m} (F : Fin m → Lin) g x → ap (sumL F) g x ≡ sumA (λ r → ap (F r) g x)
ap-sumL {zero}  F g x = refl
ap-sumL {suc m} F g x = cong (λ t → ap (F zero) g x ++ t) (ap-sumL (λ i → F (suc i)) g x)

sumA-cong : ∀ {m} {f g : Fin m → Laurent} → (∀ r → f r ≈ g r) → sumA f ≈ sumA g
sumA-cong {zero}  e = ≈-refl {[]}
sumA-cong {suc m} {f} {g} e =
  ⊕-cong {f zero} {g zero} {sumA (λ i → f (suc i))} {sumA (λ i → g (suc i))} (e zero) (sumA-cong (λ i → e (suc i)))

-- A linear map commutes with sums of scaled functions.
ap-sumA : ∀ {m} (T : Lin) (c : Fin m → Laurent) (h : Fin m → State n → Laurent) α →
  ap T (λ x → sumA (λ r → c r ⊛ h r x)) α ≈ sumA (λ r → c r ⊛ ap T (h r) α)
ap-sumA {zero}  T c h α = ap-0 T α
ap-sumA {suc m} T c h α =
  ≈-trans {ap T (λ x → (c zero ⊛ h zero x) ++ sumA (λ r → c (suc r) ⊛ h (suc r) x)) α}
    {ap T (λ x → c zero ⊛ h zero x) α ++ ap T (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α}
    {(c zero ⊛ ap T (h zero) α) ++ sumA (λ r → c (suc r) ⊛ ap T (h (suc r)) α)}
    (ap-+ T (λ x → c zero ⊛ h zero x) (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α)
    (⊕-cong {ap T (λ x → c zero ⊛ h zero x) α} {c zero ⊛ ap T (h zero) α}
       {ap T (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α} {sumA (λ r → c (suc r) ⊛ ap T (h (suc r)) α)}
       (ap-• T (c zero) (h zero) α) (ap-sumA T (λ r → c (suc r)) (λ r → h (suc r)) α))

------------------------------------------------------------------------
-- Fields

FieldLabel : Set
FieldLabel = Bool × ℕ

-- Lean `fieldExponent`: the first variable is set to one.
fieldExponent : Bool → ℤ → ℤ
fieldExponent true  d = d
fieldExponent false _ = 0ℤ

-- Lean `creationCoeff`, `annihilationCoeff` (c · T^e is `monomial e c`).
creationCoeff : FieldLabel → ℕ → Laurent
creationCoeff (s , j) r = monomial (fieldExponent s (ι r - ι j)) (ι (choose r j))

annihilationCoeff : FieldLabel → ℕ → Laurent
annihilationCoeff (s , j) r = monomial (fieldExponent s (- ι r - 1ℤ - ι j)) (negativeChoose r j)

-- The creation part is Σ_r creationCoeff · (Lean creation c_r = op false r).
Cf Af : FieldLabel → Lin
Cf f = sumL (λ r → scalar (creationCoeff f (toℕ r)) *ᴸ op false r)
Af f = sumL (λ r → scalar (annihilationCoeff f (toℕ r)) *ᴸ op true r)

-- Matrix entry with output α and input β.
mat : Lin → State n → State n → Laurent
mat T α β = ap T (δS β) α

private
  gate-⊛ : ∀ b p q → gate b (p ⊛ q) ≈ gate b p ⊛ q
  gate-⊛ true  p q = ≈-refl {p ⊛ q}
  gate-⊛ false p q = ≈-refl {[]}


-- Lean `creation_mul_apply`, summed.
create-step : ∀ f (N : Lin) α β → mat (Cf f *ᴸ N) α β ≈
  sumA (λ r → creationCoeff f (toℕ r) ⊛ gate (occ r α) (lz (wedgeSign r α) ⊛ mat N (erase r α) β))
create-step f N α β w =
  trans (cong (λ t → coef t w) (ap-sumL (λ r → scalar (creationCoeff f (toℕ r)) *ᴸ op false r) (ap N (δS β)) α))
    (sumA-cong (λ r → ⊛-congʳ {act false r (ap N (δS β)) α}
        {gate (occ r α) (lz (wedgeSign r α) ⊛ ap N (δS β) (erase r α))}
        (creationCoeff f (toℕ r)) (act-false-apply r (ap N (δS β)) α)) w)

-- Lean `mul_annihilation_apply`, summed.
annih-step : ∀ f (N : Lin) α β → mat (N *ᴸ Af f) α β ≈
  sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ mat N α (erase r β))
annih-step f N α β =
  ≈-trans {ap N (ap (Af f) (δS β)) α}
    {ap N (λ x → sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x)) α}
    {sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ mat N α (erase r β))}
    (ap-cong N (λ x → pointwise x) α)
    (ap-sumA N (λ r → annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β)))
       (λ r x → δS (erase r β) x) α)
  where
    pointwise : ∀ x → ap (Af f) (δS β) x ≈
      sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x)
    pointwise x w = trans (cong (λ t → coef t w) (ap-sumL (λ r → scalar (annihilationCoeff f (toℕ r)) *ᴸ op true r) (δS β) x))
      (sumA-cong (λ r → ≈-trans {annihilationCoeff f (toℕ r) ⊛ act true r (δS β) x}
          {annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
          {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
          (⊛-congʳ {act true r (δS β) x} {gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
             (annihilationCoeff f (toℕ r)) (act-true-δ r β x))
          (≈-trans {annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
             {annihilationCoeff f (toℕ r) ⊛ (gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x)}
             {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
             (⊛-congʳ {gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
                {gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x}
                (annihilationCoeff f (toℕ r)) (gate-⊛ (occ r β) (lz (wedgeSign r β)) (δS (erase r β) x)))
             (≈-sym {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
                {annihilationCoeff f (toℕ r) ⊛ (gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x)}
                (⊛-assoc (annihilationCoeff f (toℕ r)) (gate (occ r β) (lz (wedgeSign r β))) (δS (erase r β) x))))) w)
