{-# OPTIONS --safe --without-K #-}
-- Global optimality of a weighted determinant basis from single-row exchange certificates.
--
-- Rows X (basis) and C (competitor) are n × n integer matrices with weights H_X, H_C : Fin n → ℕ.
-- With det X = p^(v_X)·u, det C = p^(v_C)·w for a prime p and p ∤ u, p ∤ w, define
--     score X = Σ H_X − v_X,   score C = Σ H_C − v_C.
-- If every replacement determinant D(X[i := C a]) is 0 or satisfies
--     H_C a + v_X ≤ H_X i + v_p(D(X[i := C a])),               (`Exchange`)
-- then score C ≤ score X (`exchange-optimal`). The competitor C is arbitrary, so X is globally optimal
-- once the n² one-row exchanges from X to the rows of C pass; no enumeration of bases is needed to
-- check a supplied optimum. Proof (`Arithmetic.WeightedBasis`): Y = C·adj X has entries D(X[i := C a])
-- and det X · det Y = (det X)ⁿ det C; the exchange bounds give p^(ΣH_C + n v_X) ∣ p^(ΣH_X) det Y
-- by `row-column-power`; cancel det X and the powers of p.
-- Source: constructive form of Proposition 11.11 and §7.1 of the research note on determinant-weighted
-- bases (one-row exchange certificate).
module Arithmetic.WeightedBasisOptimal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility as ND using ()
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒nonZero; prime⇒nonTrivial)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣⇒∣ᵤ; ∣ᵤ⇒∣; *-cancelˡ-∣)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Arithmetic.WeightedBasis

private
  p∣ : ℕ → ℤ → Set
  p∣ p x = ℤ.+ p ∣ x

  euclid : ∀ {p} → Prime p → ∀ a b → p∣ p (a ℤ.* b) → p∣ p a ⊎ p∣ p b
  euclid {p} pp a b d with euclidsLemma ℤ.∣ a ∣ ℤ.∣ b ∣ pp (subst (p ND.∣_) (ZP.abs-* a b) (∣⇒∣ᵤ d))
  ... | inj₁ x = inj₁ (∣ᵤ⇒∣ x)
  ... | inj₂ x = inj₂ (∣ᵤ⇒∣ x)

  ¬∣1 : ∀ {p} → Prime p → ¬ p∣ p (ℤ.+ 1)
  ¬∣1 {p} pp d with ND.∣1⇒≡1 {p} (∣⇒∣ᵤ d)
  ... | refl with prime⇒nonTrivial pp
  ... | ()

  ¬∣* : ∀ {p} → Prime p → ∀ a b → ¬ p∣ p a → ¬ p∣ p b → ¬ p∣ p (a ℤ.* b)
  ¬∣* pp a b na nb d with euclid pp a b d
  ... | inj₁ x = na x
  ... | inj₂ x = nb x

  ¬∣pow : ∀ {p} → Prime p → ∀ a m → ¬ p∣ p a → ¬ p∣ p (pow a m)
  ¬∣pow pp a zero na = ¬∣1 pp
  ¬∣pow pp a (suc m) na = ¬∣* pp a (pow a m) na (¬∣pow pp a m na)

module Lemmas where
  pw-suc : ∀ p e → pw p (suc e) ≡ ℤ.+ p ℤ.* pw p e
  pw-suc p e = ZP.pos-* p (p ^ e)

  val-le : ∀ {p} → Prime p → ∀ w → ¬ p∣ p w → ∀ e f → pw p e ∣ pw p f ℤ.* w → e ≤ f
  val-le pp w nw zero f d = ℕ.z≤n
  val-le {p} pp w nw (suc e) zero d = ⊥-elim (nw (ZI.∣-trans p∣pe pe∣w))
    where
    import Data.Integer.Divisibility.Signed as ZI
    p∣pe : p∣ p (pw p (suc e))
    p∣pe = divides (pw p e) (trans (pw-suc p e) (ZP.*-comm (ℤ.+ p) (pw p e)))
    pe∣w : pw p (suc e) ∣ w
    pe∣w = subst (pw p (suc e) ∣_) (ZP.*-identityˡ w) d
  val-le {p} pp w nw (suc e) (suc f) d = ℕ.s≤s (val-le pp w nw e f d′)
    where
    instance _ = prime⇒nonZero pp
    d′ : pw p e ∣ pw p f ℤ.* w
    d′ = *-cancelˡ-∣ (ℤ.+ p)
           (E.subst₂ _∣_ (pw-suc p e) (trans (cong (ℤ._* w) (pw-suc p f)) (ZP.*-assoc (ℤ.+ p) (pw p f) w)) d)

open Lemmas using (val-le)

private
  open import Data.Integer.Tactic.RingSolver using (solve-∀)
  open import Data.Nat.Tactic.RingSolver as NS using ()

  pow-mul : ∀ a b m → pow (a ℤ.* b) m ≡ pow a m ℤ.* pow b m
  pow-mul a b zero = refl
  pow-mul a b (suc m) = trans (cong ((a ℤ.* b) ℤ.*_) (pow-mul a b m)) (shuffle a b (pow a m) (pow b m))
    where
    shuffle : ∀ a b c d → (a ℤ.* b) ℤ.* (c ℤ.* d) ≡ (a ℤ.* c) ℤ.* (b ℤ.* d)
    shuffle = solve-∀

  pow-pw : ∀ p v m → pow (pw p v) m ≡ pw p (m ℕ.* v)
  pow-pw p v zero = refl
  pow-pw p v (suc m) = trans (cong (pw p v ℤ.*_) (pow-pw p v m)) (pw-+ p v (m ℕ.* v))

  exp-eq : ∀ h m v → h ℕ.+ suc m ℕ.* v ≡ m ℕ.* v ℕ.+ (h ℕ.+ v)
  exp-eq = NS.solve-∀

  rearr : ∀ a b c d e → b ℤ.* ((a ℤ.* c) ℤ.* (d ℤ.* e)) ≡ a ℤ.* ((b ℤ.* d) ℤ.* (c ℤ.* e))
  rearr = solve-∀

-- Exchange certificate in valuation form.
-- Score comparison: ΣH_C − v_C ≤ ΣH_X − v_X, stated without subtraction.
exchange-optimal : ∀ {m p} → Prime p → (X C : Matrix (suc m) (suc m)) (HX HC : Fin (suc m) → ℕ) →
  ∀ vX u vC w → det X ≡ pw p vX ℤ.* u → ¬ p∣ p u → det C ≡ pw p vC ℤ.* w → ¬ p∣ p w →
  Exchange p X C HX HC vX → sumN HC ℕ.+ vX ≤ sumN HX ℕ.+ vC
exchange-optimal {m} {p} pp X C HX HC vX u vC w dX nu dC nw ex = val-le pp w′ nw′ _ _ final
  where
  instance _ = prime⇒nonZero pp
  D = det X
  Y = C · adj X
  nzpw : ∀ k → ℤ.NonZero (pw p k)
  nzpw k = NP.m^n≢0 p k
  D≢0 : D ≡ ℤ.0ℤ → ⊥
  D≢0 D0 = nu (subst (λ t → ℤ.+ p ∣ t) (sym u0) (divides ℤ.0ℤ refl))
    where
    u0 : u ≡ ℤ.0ℤ
    u0 = ZP.*-cancelˡ-≡ (pw p vX) u ℤ.0ℤ {{nzpw vX}} (trans (sym dX) (trans D0 (sym (ZP.*-zeroʳ (pw p vX)))))
  nzD : ℤ.NonZero D
  nzD = ℤ.≢-nonZero D≢0
  detY : det Y ≡ pow D m ℤ.* det C
  detY = ZP.*-cancelˡ-≡ D (det Y) (pow D m ℤ.* det C) {{nzD}} (trans (cramer-det X C) (ZP.*-assoc D (pow D m) (det C)))
  w′ = pow u m ℤ.* w
  nw′ : ¬ p∣ p w′
  nw′ = ¬∣* pp (pow u m) w (¬∣pow pp u m nu) nw
  ed = exchange-divides p X C HX HC vX ex
  -- det Y = p^(m vX) · (p^(vC) · (u^m · w))
  detY′ : det Y ≡ pw p (m ℕ.* vX) ℤ.* (pw p vC ℤ.* w′)
  detY′ = trans detY (trans (cong₂ ℤ._*_ (trans (cong (λ t → pow t m) dX) (trans (pow-mul (pw p vX) u m) (cong (ℤ._* pow u m) (pow-pw p vX m)))) dC)
            (solve-∀′ (pw p (m ℕ.* vX)) (pow u m) (pw p vC) w))
    where
    solve-∀′ : ∀ a b c d → (a ℤ.* b) ℤ.* (c ℤ.* d) ≡ a ℤ.* (c ℤ.* (b ℤ.* d))
    solve-∀′ = solve-∀
  lhs : pw p (sumN HC ℕ.+ suc m ℕ.* vX) ≡ pw p (m ℕ.* vX) ℤ.* pw p (sumN HC ℕ.+ vX)
  lhs = trans (cong (pw p) (exp-eq (sumN HC) m vX)) (sym (pw-+ p (m ℕ.* vX) (sumN HC ℕ.+ vX)))
  d₁ : pw p (m ℕ.* vX) ℤ.* pw p (sumN HC ℕ.+ vX) ∣ pw p (m ℕ.* vX) ℤ.* (pw p (sumN HX ℕ.+ vC) ℤ.* w′)
  d₁ = E.subst₂ _∣_ lhs (trans (cong (pw p (sumN HX) ℤ.*_) detY′) rhs-eq) ed
    where
    rhs-eq : pw p (sumN HX) ℤ.* (pw p (m ℕ.* vX) ℤ.* (pw p vC ℤ.* w′)) ≡ pw p (m ℕ.* vX) ℤ.* (pw p (sumN HX ℕ.+ vC) ℤ.* w′)
    rhs-eq = trans (swap3 (pw p (sumN HX)) (pw p (m ℕ.* vX)) (pw p vC) w′)
               (cong (λ t → pw p (m ℕ.* vX) ℤ.* (t ℤ.* w′)) (pw-+ p (sumN HX) vC))
      where
      swap3 : ∀ a b c d → a ℤ.* (b ℤ.* (c ℤ.* d)) ≡ b ℤ.* ((a ℤ.* c) ℤ.* d)
      swap3 = solve-∀
  final : pw p (sumN HC ℕ.+ vX) ∣ pw p (sumN HX ℕ.+ vC) ℤ.* w′
  final = *-cancelˡ-∣ (pw p (m ℕ.* vX)) {{nzpw (m ℕ.* vX)}} d₁
