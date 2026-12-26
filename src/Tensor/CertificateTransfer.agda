{-# OPTIONS --safe --without-K #-}
-- Certificate transfer for admissible functionals.
--
-- Problem.  Let T^⊗n = Σᵢ αᵢ Sᵢ^⊗n (αᵢ ≠ 0) be a verified decomposition at one power n,
-- and let F be admissible (`Tensor.AdmissibleFunctional`).  Then the values of F on all
-- the powers T^⊗nm are bounded by the single number  x = Σᵢ F_n(Sᵢ^⊗n):
--
--   `transfer`        F_{nm}(T^⊗nm) ≤ x ^ m           (m ≥ 0, roots cleared).
--
-- The corresponding rate statement is  F̃(T) ≤ x^(1/n).  Taking the rate needs real roots
-- or the cleared form; only the cleared finite inequality is proved here.
--
-- Block form.  Write B = T^⊗n ∈ Pow k (so k = n·dim) and Cᵢ = Sᵢ^⊗n ∈ Pow k.  The
-- statement proved is: B ≈ Σᵢ αᵢ • Cᵢ implies F(B^⊗m) ≤ (Σᵢ F Cᵢ)^m, where
-- B^⊗m = B ⊗ (B ⊗ ( … ⊗ unit)).  Putting B = T^⊗n identifies B^⊗m with T^⊗nm.
--
-- Proof (induction on m, no multinomial theorem).  Call `Dec B x` a certificate that B
-- is a combination of terms with total mass x.  Then for every U,
--   F(B ⊗ U) ≤ x * F U
-- by induction on the certificate: for a term B ≈ α • C, F((α•C) ⊗ U) = F(α • (C ⊗ U))
-- = F(C ⊗ U) ≤ F C * F U by (iv), (ii); for a sum, (i) and distributivity.  Applying
-- this with U = B^⊗m gives F(B^⊗(m+1)) ≤ x * F(B^⊗m).  The permutation law (iii) and
-- the bound (v) are not used.  This replaces the type-counting argument that groups
-- the p^m multi-indices by type (Christandl–Hoeberechts–Nieuwboer–Vrana–Zuiddam, arXiv:2411.15789v2, Lemma 2.3 as cited in the review).
--
-- Hypotheses stay in the type: scalar-nonvanishing is part of the certificate (`term`),
-- and the decomposition is data, not an existence claim.  Nothing here is about the
-- existence of decompositions; no Noetherianity or uniformity in the rank is used.
--
-- THE TRAP.  A single power does NOT give a rate bound without paying for the number p
-- of terms: ⟨2⟩ = e₁⊗e₁⊗e₁ + e₂⊗e₂⊗e₂ is a sum of two rank-one tensors (each with F-rate
-- 1) while the flattening rate of ⟨2⟩ is 2.  The bound `transfer` has x = 2 there and is
-- tight.  The tempting shortcut  F_{nm}(T^⊗nm) ≤ (maxᵢ F_n(Sᵢ^⊗n))^m  (group the
-- multi-indices by type and pay once per type) is false: permuted products of the Sᵢ are
-- distinct tensors; (iii) equates their F-values, not the tensors, so (i) charges each
-- term.  The refutation is machine-checked in `Tensor.CertificateTransferTrap`.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.CertificateTransfer (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
open import Data.Nat.Properties using (*-monoʳ-≤; *-monoˡ-≤; +-mono-≤; ≤-trans; ≤-reflexive; *-identityʳ; *-distribʳ-+; ≤-refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Binary.Structures using (IsEquivalence)
private module E {n} = IsEquivalence (≈-equiv {n})

------------------------------------------------------------------------
-- Powers

infixl 7 _⊛_
_⊛_ : ℕ → ℕ → ℕ
k ⊛ zero  = 0
k ⊛ suc m = k + k ⊛ m

infixr 8 _⊗^_
_⊗^_ : ∀ {k} → Pow k → (m : ℕ) → Pow (k ⊛ m)
X ⊗^ zero  = unit
X ⊗^ suc m = X ⊗ (X ⊗^ m)

------------------------------------------------------------------------
-- Certified combinations

-- `Dec B x`: B is a combination of terms αᵢ • Cᵢ (αᵢ ≠ 0) with Σᵢ F Cᵢ = x.
data Dec {k} : Pow k → ℕ → Set where
  term : ∀ {B} α (C : Pow k) → Nonzero α → B ≈ α • C → Dec B (F C)
  plus : ∀ {B} {B₁ B₂ : Pow k} {x₁ x₂} → B ≈ B₁ ⊞ B₂ → Dec B₁ x₁ → Dec B₂ x₂ → Dec B (x₁ + x₂)

-- Multiplying a certified combination by U costs the mass times F U.
dec-mul : ∀ {k j} {B : Pow k} {x} → Dec B x → (U : Pow j) → F (B ⊗ U) ≤ x * F U
dec-mul (term {B} α C nz e) U =
  ≤-trans (≤-reflexive (trans (F-cong (⊗-congˡ e))
            (trans (F-cong (⊗-scale α C U)) (scale α (C ⊗ U) nz))))
          (mul C U)
dec-mul (plus {B} {B₁} {B₂} {x₁} {x₂} e d₁ d₂) U =
  ≤-trans (≤-reflexive (F-cong (E.trans (⊗-congˡ e) (⊗-distrib B₁ B₂ U))))
    (≤-trans (add (B₁ ⊗ U) (B₂ ⊗ U))
      (≤-trans (+-mono-≤ (dec-mul d₁ U) (dec-mul d₂ U))
               (≤-reflexive (sym (*-distribʳ-+ (F U) x₁ x₂)))))

------------------------------------------------------------------------
-- The transfer inequality

-- F(B^⊗m) ≤ x^m.
transfer : ∀ {k} {B : Pow k} {x} → Dec B x → ∀ m → F (B ⊗^ m) ≤ x ^ m
transfer d zero    = unit-F
transfer {B = B} {x} d (suc m) =
  ≤-trans (dec-mul d (B ⊗^ m)) (*-monoʳ-≤ x (transfer d m))

------------------------------------------------------------------------
-- Lists of terms (a first term and a list, so the sum is never empty)

-- A term αᵢ • Cᵢ with α ≠ 0.
record Term (k : ℕ) : Set where
  constructor term′
  field
    coeff : Scalar
    nonzero : Nonzero coeff
    factor : Pow k

mass : ∀ {k} → Term k → List (Term k) → ℕ
mass t []       = F (Term.factor t)
mass t (u ∷ us) = F (Term.factor t) + mass u us

combine : ∀ {k} → Term k → List (Term k) → Pow k
combine t []       = Term.coeff t • Term.factor t
combine t (u ∷ us) = Term.coeff t • Term.factor t ⊞ combine u us

-- B ≈ Σᵢ αᵢ • Cᵢ certifies the mass Σᵢ F Cᵢ.
dec-list : ∀ {k} {B : Pow k} (t : Term k) (ts : List (Term k)) →
  B ≈ combine t ts → Dec B (mass t ts)
dec-list t [] e = term (Term.coeff t) (Term.factor t) (Term.nonzero t) e
dec-list t (u ∷ us) e =
  plus e (term (Term.coeff t) (Term.factor t) (Term.nonzero t) E.refl) (dec-list u us E.refl)

-- Cleared form of the theorem: F(B^⊗m) ≤ (Σᵢ F Cᵢ)^m.
transfer-list : ∀ {k} {B : Pow k} (t : Term k) (ts : List (Term k)) → B ≈ combine t ts →
  ∀ m → F (B ⊗^ m) ≤ mass t ts ^ m
transfer-list t ts e = transfer (dec-list t ts e)
