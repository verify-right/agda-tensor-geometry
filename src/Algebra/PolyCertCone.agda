{-# OPTIONS --safe --without-K #-}
-- Cones of nonnegative combinations and elimination of one cut, over an abstract commutative ring K
-- with variables x : I → K (instantiated by signed polynomials).  `Nn D a` says that D is built from
-- natural constants and variables by + and ·, and has value a at the all-ones point; `Cone Γ c` says that
-- c is a nonnegative combination (multipliers `Nn`) of the rows Γ and the constant 1.
--
--   tele       Nn D a  ⇒  D − a ∈ Cone   if every  xᵢ − 1 ∈ Cone   (telescoping of D at the all-ones point)
--   split      c ∈ Cone (Γ ∪ {f})  ⇒  c = P + D·f  with P ∈ Cone Γ and Nn D a
--   cut-elim   refutations −(w+1) ∈ Cone for Γ ∪ {f} and Γ ∪ {−f} give one for Γ.
--
-- A zero value a = 0 forces D = 0 (`Nn-zero`), the case where the child is kept without the cut.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (Eliminate one cut; integer implementation).
module Algebra.PolyCertCone where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertCut using (merge-identity)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties using (m+n≡0⇒m≡0; m+n≡0⇒n≡0; m*n≡0⇒m≡0∨n≡0)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_; subst)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (-‿distribʳ-*; -‿anti-homo-+)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Tactic.RingSolver.NonReflective (fromCommutativeRing K (λ _ → nothing)) using (solve; _⊜_; _⊗_; _⊕_)
  private
    nat = natCast commutativeSemiring
    cancel-mid : ∀ u y → ((- u) + (u + y)) ≈ y
    cancel-mid u y = trans (sym (+-assoc (- u) u y)) (trans (+-congʳ (-‿inverseˡ u)) (+-identityˡ y))
    ≡⇒≈ : ∀ {a b} → a ≡ b → a ≈ b
    ≡⇒≈ P.refl = refl

  data Nn : Carrier → ℕ → Set (c ⊔ ℓ) where
    nn-nat : ∀ k → Nn (nat k) k
    nn-var : ∀ i → Nn (x i) 1
    nn-add : ∀ {D E a b} → Nn D a → Nn E b → Nn (D + E) (a ℕ.+ b)
    nn-mul : ∀ {D E a b} → Nn D a → Nn E b → Nn (D * E) (a ℕ.* b)
    nn-resp : ∀ {D D′ a} → D ≈ D′ → Nn D a → Nn D′ a

  data Cone (Γ : Carrier → Set (c ⊔ ℓ)) : Carrier → Set (c ⊔ ℓ) where
    row : ∀ {g} → Γ g → Cone Γ g
    one : Cone Γ 1#
    add : ∀ {p q} → Cone Γ p → Cone Γ q → Cone Γ (p + q)
    mulN : ∀ {D a q} → Nn D a → Cone Γ q → Cone Γ (D * q)
    resp : ∀ {p q} → p ≈ q → Cone Γ p → Cone Γ q

  -- Γ with one more row f
  data _+row_ (Γ : Carrier → Set (c ⊔ ℓ)) (f : Carrier) : Carrier → Set (c ⊔ ℓ) where
    old : ∀ {g} → Γ g → (Γ +row f) g
    new : ∀ {g} → g ≈ f → (Γ +row f) g

  Nn-zero : ∀ {D a} → Nn D a → a ≡ 0 → D ≈ 0#
  Nn-zero (nn-nat .0) P.refl = refl
  Nn-zero (nn-var i) ()
  Nn-zero (nn-add nD nE) h = trans (+-cong (Nn-zero nD (m+n≡0⇒m≡0 _ h)) (Nn-zero nE (m+n≡0⇒n≡0 _ h))) (+-identityˡ 0#)
  Nn-zero (nn-mul {a = a} nD nE) h with m*n≡0⇒m≡0∨n≡0 a h
  ... | inj₁ ha = trans (*-congʳ (Nn-zero nD ha)) (zeroˡ _)
  ... | inj₂ hb = trans (*-congˡ (Nn-zero nE hb)) (zeroʳ _)
  Nn-zero (nn-resp e nD) h = trans (sym e) (Nn-zero nD h)

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} where

    zero-cone : Cone Γ 0#
    zero-cone = resp (zeroˡ 1#) (mulN (nn-nat 0) one)

    -- telescoping at the all-ones point
    tele : (∀ i → Cone Γ (x i - 1#)) → ∀ {D a} → Nn D a → Cone Γ (D - nat a)
    tele low (nn-nat k) = resp (sym (-‿inverseʳ (nat k))) zero-cone
    tele low (nn-var i) = resp (+-congˡ (-‿cong (sym (+-identityʳ 1#)))) (low i)
    tele low (nn-add {D} {E} {a} {b} nD nE) = resp (add-eq D E (nat a) (nat b) (nat (a ℕ.+ b)) (natCast-+ commutativeSemiring a b))
                                               (add (tele low nD) (tele low nE))
      where
        add-eq : ∀ D E A B S → S ≈ (A + B) → ((D - A) + (E - B)) ≈ ((D + E) - S)
        add-eq D E A B S h = begin
          (D - A) + (E - B)         ≈⟨ solve 4 (λ d e p q → ((d ⊕ p) ⊕ (e ⊕ q)) ⊜ ((d ⊕ e) ⊕ (p ⊕ q))) refl D E (- A) (- B) ⟩
          (D + E) + ((- A) + (- B)) ≈⟨ +-congˡ (trans (+-comm (- A) (- B)) (sym (-‿anti-homo-+ A B))) ⟩
          (D + E) - (A + B)         ≈⟨ +-congˡ (-‿cong (sym h)) ⟩
          (D + E) - S               ∎
    tele low (nn-mul {D} {E} {a} {b} nD nE) = resp (mul-eq D E (nat a) (nat b) (nat (a ℕ.* b)) (natCast-* commutativeSemiring a b))
                                               (add (mulN nD (tele low nE)) (mulN (nn-nat b) (tele low nD)))
      where
        mul-eq : ∀ D E A B S → S ≈ (A * B) → ((D * (E - B)) + (B * (D - A))) ≈ ((D * E) - S)
        mul-eq D E A B S h = begin
          D * (E - B) + B * (D - A)         ≈⟨ +-cong (trans (distribˡ D E (- B)) (+-congˡ (sym (-‿distribʳ-* D B))))
                                                      (trans (distribˡ B D (- A)) (+-congˡ (sym (-‿distribʳ-* B A)))) ⟩
          (D * E - D * B) + (B * D - B * A) ≈⟨ +-congˡ (+-cong (*-comm B D) (-‿cong (*-comm B A))) ⟩
          (D * E - D * B) + (D * B - A * B) ≈⟨ trans (+-assoc (D * E) (- (D * B)) _) (+-congˡ (cancel-mid (D * B) (- (A * B)))) ⟩
          D * E - (A * B)                   ≈⟨ +-congˡ (-‿cong (sym h)) ⟩
          D * E - S                         ∎
    tele low (nn-resp {D} {D′} {a} e nD) = resp (+-congʳ e) (tele low nD)

    -- every element of the cone over Γ ∪ {f} is  P + D·f  with P in the cone over Γ
    Split : Carrier → Carrier → Set (c ⊔ ℓ)
    Split f q = Σ Carrier λ P → Σ Carrier λ D → Σ ℕ λ a → Cone Γ P × Nn D a × (q ≈ (P + D * f))

    split : ∀ {f q} → Cone (Γ +row f) q → Split f q
    split {f} (row (old {g} h)) = g , nat 0 , 0 , row h , nn-nat 0 , sym (trans (+-congˡ (zeroˡ f)) (+-identityʳ g))
    split {f} (row (new {g} e)) = 0# , nat 1 , 1 , zero-cone , nn-nat 1 ,
      trans e (sym (trans (+-identityˡ _) (trans (*-congʳ (+-identityʳ 1#)) (*-identityˡ f))))
    split {f} one = 1# , nat 0 , 0 , one , nn-nat 0 , sym (trans (+-congˡ (zeroˡ f)) (+-identityʳ 1#))
    split {f} (add p q) with split p | split q
    ... | P , D , a , cP , nD , eP | Q , E , b , cQ , nE , eQ =
      P + Q , D + E , a ℕ.+ b , add cP cQ , nn-add nD nE ,
      trans (+-cong eP eQ) (solve 5 (λ p d q e g → ((p ⊕ d ⊗ g) ⊕ (q ⊕ e ⊗ g)) ⊜ ((p ⊕ q) ⊕ (d ⊕ e) ⊗ g)) refl P D Q E f)
    split {f} (mulN {N} {n} nN p) with split p
    ... | P , D , a , cP , nD , eP =
      N * P , N * D , n ℕ.* a , mulN nN cP , nn-mul nN nD ,
      trans (*-congˡ eP) (trans (distribˡ N P (D * f)) (+-congˡ (sym (*-assoc N D f))))
    split (resp e p) with split p
    ... | P , D , a , cP , nD , eP = P , D , a , cP , nD , trans (sym e) eP

  -- refutations: −(w+1) lies in the cone
  Ref : (Carrier → Set (c ⊔ ℓ)) → Set (c ⊔ ℓ)
  Ref Γ = Σ ℕ λ w → Cone Γ (- nat (suc w))

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} (low : ∀ i → Cone Γ (x i - 1#)) where

    -- the children carry  −d₁ = P + D f  and  −d₂ = Q − E f;  W = d₁E + d₂D has value w₀ = d₁b + d₂a
    merge : ∀ {f} (d₁ d₂ w′ : ℕ) {P Q D E a b} → Cone Γ P → Cone Γ Q → Nn D a → Nn E b →
      (- nat d₁) ≈ (P + D * f) → (- nat d₂) ≈ (Q - (E * f)) →
      (d₁ ℕ.* b ℕ.+ d₂ ℕ.* a) ≡ suc w′ → Cone Γ (- nat (suc w′))
    merge {f} d₁ d₂ w′ {P} {Q} {D} {E} {a} {b} cP cQ nD nE h₁ h₂ eqw =
      subst (λ k → Cone Γ (- nat k)) eqw (resp (sym target) full)
      where
        W w₀ : Carrier
        W = nat d₁ * E + nat d₂ * D
        w₀ = nat (d₁ ℕ.* b ℕ.+ d₂ ℕ.* a)
        nW : Nn W (d₁ ℕ.* b ℕ.+ d₂ ℕ.* a)
        nW = nn-add (nn-mul (nn-nat d₁) nE) (nn-mul (nn-nat d₂) nD)
        full : Cone Γ ((E * P + D * Q) + (W - w₀))
        full = add (add (mulN nE cP) (mulN nD cQ)) (tele low nW)
        target : (- w₀) ≈ ((E * P + D * Q) + (W - w₀))
        target = begin
          - w₀                      ≈⟨ sym (cancel-mid W (- w₀)) ⟩
          (- W) + (W - w₀)          ≈⟨ +-congʳ (merge-identity K (nat d₁) (nat d₂) P Q D E f h₁ h₂) ⟩
          (E * P + D * Q) + (W - w₀) ∎

    -- elimination of the cut f
    cut-elim : ∀ {f} → Ref (Γ +row f) → Ref (Γ +row (- f)) → Ref Γ
    cut-elim {f} (w₁ , c₁) (w₂ , c₂) with split c₁ | split c₂
    ... | P , D , a , cP , nD , e₁ | Q , E , b , cQ , nE , e₂ = go a b nD nE
      where
        d₁ = suc w₁
        d₂ = suc w₂
        h₂ : (- nat d₂) ≈ (Q - (E * f))
        h₂ = trans e₂ (+-congˡ (sym (-‿distribʳ-* E f)))
        -- zero value forces the multiplier to vanish: that child is a refutation of Γ itself
        go : ∀ a b → Nn D a → Nn E b → Ref Γ
        go zero b nD nE = w₁ , resp (sym (trans e₁ (trans (+-congˡ (trans (*-congʳ (Nn-zero nD P.refl)) (zeroˡ f))) (+-identityʳ P)))) cP
        go (suc a′) zero nD nE = w₂ , resp (sym (trans e₂ (trans (+-congˡ (trans (*-congʳ (Nn-zero nE P.refl)) (trans (zeroˡ (- f)) refl))) (+-identityʳ Q)))) cQ
        go (suc a′) (suc b′) nD nE = (b′ ℕ.+ w₁ ℕ.* suc b′ ℕ.+ suc w₂ ℕ.* suc a′) ,
          merge d₁ d₂ _ cP cQ nD nE e₁ h₂ P.refl
