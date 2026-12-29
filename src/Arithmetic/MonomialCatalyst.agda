{-# OPTIONS --safe --without-K #-}
-- From monomial premises with coefficients to a catalytic comparison.
--
-- In a commutative semiring with a monotone preorder ≳ ("restricts to"), let X₁,…,X_n be elements and
-- X^p = ∏ Xᵢ^{pᵢ}.  Each premise (a, p, b, q) says  a·X^p ≳ b·X^q  with a nonzero.
-- A multiplier certificate (`Arithmetic.CatalyticMonomialComplete.catalytic-dichotomy`),
--   Σ k_l p_l + (m+1) v = Σ k_l q_l + (m+1) u,
-- turns the premises into one product premise  A·X^P ≳ B·X^Q  with P = Σ k_l p_l, Q = Σ k_l q_l
-- (`premise-product`; A = ∏ a_l^{k_l}, B = ∏ b_l^{k_l}).  If the coefficients satisfy
-- B·a^{m+1} ≳ A·b^{m+1}, then (a·X^u)^{m+1} and (b·X^v)^{m+1} are comparable with the nonzero catalyst
-- A·X^P (`power-comparison`), and `Algebra.CatalyticSum.root` removes the power (`monomial-catalytic`).
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
module Arithmetic.MonomialCatalyst {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≳_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R renaming (zero to *-zero)
open import Algebra.CatalyticOrder R _≳_
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.CatalyticSum
open import Algebra.Solver.CommutativeMonoid *-commutativeMonoid using (solve; _⊕_; id; _⊜_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All as VAll using ()
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Arithmetic.CatalyticMonomial using (Mono; _+ⱽ_; 0ⱽ; scaleⱽ; Term; Psum; Qsum; MultiplierCert)
  renaming (Rel to MRel)

------------------------------------------------------------------------
-- Powers and monomials

pow-+ : ∀ x i j → pow x (i ℕ.+ j) ≈ pow x i * pow x j
pow-+ x zero j = sym (*-identityˡ _)
pow-+ x (suc i) j = trans (*-cong refl (pow-+ x i j)) (sym (*-assoc _ _ _))

pow-* : ∀ x y k → pow (x * y) k ≈ pow x k * pow y k
pow-* x y zero = sym (*-identityˡ 1#)
pow-* x y (suc k) = trans (*-cong refl (pow-* x y k))
  (solve 4 (λ x y a b → (x ⊕ y) ⊕ (a ⊕ b) ⊜ (x ⊕ a) ⊕ (y ⊕ b)) refl x y (pow x k) (pow y k))

pow-pow : ∀ x i k → pow x (k ℕ.* i) ≈ pow (pow x i) k
pow-pow x i zero = refl
pow-pow x i (suc k) = trans (pow-+ x i (k ℕ.* i)) (*-cong refl (pow-pow x i k))

-- X^p
monv : ∀ {n} → Vec Carrier n → Mono n → Carrier
monv [] [] = 1#
monv (x ∷ X) (i ∷ q) = pow x i * monv X q

monv-+ : ∀ {n} (X : Vec Carrier n) (a b : Mono n) → monv X (a +ⱽ b) ≈ monv X a * monv X b
monv-+ [] [] [] = sym (*-identityˡ 1#)
monv-+ (x ∷ X) (i ∷ a) (j ∷ b) = trans (*-cong (pow-+ x i j) (monv-+ X a b))
  (solve 4 (λ p q r s → (p ⊕ q) ⊕ (r ⊕ s) ⊜ (p ⊕ r) ⊕ (q ⊕ s)) refl (pow x i) (pow x j) (monv X a) (monv X b))

monv-0 : ∀ {n} (X : Vec Carrier n) → monv X 0ⱽ ≈ 1#
monv-0 [] = refl
monv-0 (x ∷ X) = trans (*-cong refl (monv-0 X)) (*-identityʳ 1#)

monv-scale : ∀ {n} (X : Vec Carrier n) k (a : Mono n) → monv X (scaleⱽ k a) ≈ pow (monv X a) k
monv-scale [] k [] = sym (pow-one k)
  where
  pow-one : ∀ k → pow 1# k ≈ 1#
  pow-one zero = refl
  pow-one (suc k) = trans (*-identityˡ _) (pow-one k)
monv-scale (x ∷ X) k (i ∷ a) = trans (*-cong (pow-pow x i k) (monv-scale X k a)) (sym (pow-* (pow x i) (monv X a) k))

------------------------------------------------------------------------
-- Premises and the product premise

module _ (M : Monotone) (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
  (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
  (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Monotone M
  open Nonzero M NZ one mul add

  -- products of ordered pairs
  ≳-* : ∀ {x y u v} → x ≳ y → u ≳ v → (x * u) ≳ (y * v)
  ≳-* {x} {y} {u} {v} h k = chain (*-monoˡ M u h) (*-monoʳ y k)

  pow-≳ : ∀ {x y} → x ≳ y → ∀ k → pow x k ≳ pow y k
  pow-≳ h zero = incl refl
  pow-≳ h (suc k) = ≳-* h (pow-≳ h k)

  -- a·X^p ≳ b·X^q with a nonzero
  record Rule {n} (X : Vec Carrier n) : Set (c ⊔ ℓ ⊔ p) where
    field
      a b : Carrier
      rel : MRel n
      nza : NZ a
      holds : (a * monv X (proj₁ rel)) ≳ (b * monv X (proj₂ rel))

  module _ {n} (X : Vec Carrier n) (nzX : VAll.All NZ X) where

    monv-nz : ∀ q → NZ (monv X q)
    monv-nz q = go X nzX q
      where
      go : ∀ {m} (Y : Vec Carrier m) → VAll.All NZ Y → ∀ q → NZ (monv Y q)
      go [] _ [] = one
      go (y ∷ Y) (ny VAll.∷ nY) (i ∷ q) = mul (pow-nz ny i) (go Y nY q)

    -- (pow a k * A) · X^{kp + P} = (a X^p)^k · (A X^P)
    rearr : ∀ a A k (pp rest : Mono n) →
      (pow a k * A) * monv X (scaleⱽ k pp +ⱽ rest) ≈ pow (a * monv X pp) k * (A * monv X rest)
    rearr a A k pp rest = begin
      (pow a k * A) * monv X (scaleⱽ k pp +ⱽ rest)
        ≈⟨ *-cong refl (monv-+ X (scaleⱽ k pp) rest) ⟩
      (pow a k * A) * (monv X (scaleⱽ k pp) * monv X rest)
        ≈⟨ *-cong refl (*-cong (monv-scale X k pp) refl) ⟩
      (pow a k * A) * (pow (monv X pp) k * monv X rest)
        ≈⟨ solve 4 (λ u v w z → (u ⊕ v) ⊕ (w ⊕ z) ⊜ (u ⊕ w) ⊕ (v ⊕ z)) refl (pow a k) A (pow (monv X pp) k) (monv X rest) ⟩
      (pow a k * pow (monv X pp) k) * (A * monv X rest)
        ≈⟨ *-cong (sym (pow-* a (monv X pp) k)) refl ⟩
      pow (a * monv X pp) k * (A * monv X rest) ∎

    -- The product premise A·X^{ΣkP} ≳ B·X^{ΣkQ}.
    premise-product : ∀ (rules : List (Rule X)) ts → All (λ t → proj₂ t ∈ map Rule.rel rules) ts →
      ∃ λ A → ∃ λ B → NZ A × ((A * monv X (Psum ts)) ≳ (B * monv X (Qsum ts)))
    premise-product rules [] [] = 1# , 1# , one ,
      chain (incl (*-cong refl (monv-0 X))) (incl (*-cong refl (sym (monv-0 X))))
    premise-product rules ((k , pp , qq) ∷ ts) (mem ∷ ms) =
      step (premise-product rules ts ms) (∈-map⁻ Rule.rel mem)
      where
      step : (∃ λ A → ∃ λ B → NZ A × ((A * monv X (Psum ts)) ≳ (B * monv X (Qsum ts)))) →
        (∃ λ r → r ∈ rules × (pp , qq) ≡ Rule.rel r) →
        ∃ λ A → ∃ λ B → NZ A × ((A * monv X (Psum ((k , pp , qq) ∷ ts))) ≳ (B * monv X (Qsum ((k , pp , qq) ∷ ts))))
      step (A , B , nA , h) (r , _ , e) =
        pow (Rule.a r) k * A , pow (Rule.b r) k * B , mul (pow-nz (Rule.nza r) k) nA ,
        chain (incl (rearr (Rule.a r) A k pp (Psum ts)))
          (chain (≳-* (pow-≳ hr k) h) (incl (sym (rearr (Rule.b r) B k qq (Qsum ts)))))
        where
        hr : (Rule.a r * monv X pp) ≳ (Rule.b r * monv X qq)
        hr = ≡.subst (λ z → (Rule.a r * monv X (proj₁ z)) ≳ (Rule.b r * monv X (proj₂ z))) (≡.sym e) (Rule.holds r)

    -- The power comparison (a X^u)^{m+1} ~ (b X^v)^{m+1}, from a certificate, with the catalyst A·X^P.
    power-comparison : ∀ (rules : List (Rule X)) {u v} (C : MultiplierCert (map Rule.rel rules) u v)
      (a b : Carrier) →
      ∀ A B → NZ A → (A * monv X (Psum (MultiplierCert.terms C))) ≳ (B * monv X (Qsum (MultiplierCert.terms C))) →
      (B * pow a (suc (MultiplierCert.power-pred C))) ≳ (A * pow b (suc (MultiplierCert.power-pred C))) →
      Cat (pow (a * monv X u) (suc (MultiplierCert.power-pred C))) (pow (b * monv X v) (suc (MultiplierCert.power-pred C)))
    power-comparison rules {u} {v} C a b A B nA h hc =
      A * Pm , mul nA (monv-nz Pt) ,
      chain (incl e1) (chain (*-monoʳ _ h) (chain (incl e2) (chain (*-monoˡ M _ hc) (incl e3))))
      where
      m′ = suc (MultiplierCert.power-pred C)
      Pt = Psum (MultiplierCert.terms C)
      Qt = Qsum (MultiplierCert.terms C)
      Pm = monv X Pt
      Qm = monv X Qt
      Us = monv X (scaleⱽ m′ u)
      Vs = monv X (scaleⱽ m′ v)
      a′ = pow a m′
      b′ = pow b m′
      eq : Pm * Vs ≈ Qm * Us
      eq = trans (sym (monv-+ X Pt (scaleⱽ m′ v)))
             (trans (reflexive (≡.cong (monv X) (MultiplierCert.balance C))) (monv-+ X Qt (scaleⱽ m′ u)))
      powU : pow (a * monv X u) m′ ≈ a′ * Us
      powU = trans (pow-* a (monv X u) m′) (*-cong refl (sym (monv-scale X m′ u)))
      powV : pow (b * monv X v) m′ ≈ b′ * Vs
      powV = trans (pow-* b (monv X v) m′) (*-cong refl (sym (monv-scale X m′ v)))
      e1 : pow (a * monv X u) m′ * (A * Pm) ≈ (a′ * Us) * (A * Pm)
      e1 = *-cong powU refl
      e2 : (a′ * Us) * (B * Qm) ≈ (B * a′) * (Pm * Vs)
      e2 = trans (solve 4 (λ w x y z → (w ⊕ x) ⊕ (y ⊕ z) ⊜ (y ⊕ w) ⊕ (z ⊕ x)) refl a′ Us B Qm)
                 (*-cong refl (sym eq))
      e3 : (A * b′) * (Pm * Vs) ≈ pow (b * monv X v) m′ * (A * Pm)
      e3 = trans (solve 4 (λ w x y z → (w ⊕ x) ⊕ (y ⊕ z) ⊜ (x ⊕ z) ⊕ (w ⊕ y)) refl A b′ Pm Vs)
                 (*-cong (sym powV) refl)

    -- Monomial premises and a multiplier certificate give a catalytic comparison of a·X^u with b·X^v
    -- as soon as the coefficients A, B of the product premise satisfy B a^{m+1} ≳ A b^{m+1}.
    monomial-catalytic : ∀ (rules : List (Rule X)) {u v} (C : MultiplierCert (map Rule.rel rules) u v) (a b : Carrier) →
      NZ a → ∃ λ A → ∃ λ B → NZ A ×
        ((B * pow a (suc (MultiplierCert.power-pred C))) ≳ (A * pow b (suc (MultiplierCert.power-pred C))) →
         Cat (a * monv X u) (b * monv X v))
    monomial-catalytic rules {u} {v} C a b na with premise-product rules (MultiplierCert.terms C) (MultiplierCert.members C)
    ... | A , B , nA , h = A , B , nA , λ hc →
      Algebra.CatalyticSum.root R _≳_ M NZ one mul add (a * monv X u) (b * monv X v) (MultiplierCert.power-pred C)
        (mul na (monv-nz u)) (power-comparison rules C a b A B nA h hc)
