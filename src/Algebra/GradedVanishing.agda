{-# OPTIONS --safe --without-K #-}
-- Graded vanishing of arrangement homology from a length function (report Theorem 4.2).
--
-- `Acyc≥ X As L`: every arrangement cycle vanishing on sets of size < L is the boundary of an arrangement chain
-- vanishing on sets of size < L + 1 (homology vanishes in degrees ≥ L).
-- `cone≥`: deletion acyclic in degrees ≥ L + 1 and restriction acyclic in degrees ≥ L give the full arrangement
-- acyclic in degrees ≥ L + 1 (the construction of `Algebra.ConeTransfer.to-full`, tracking supports).
-- `top≥`: X ⊆ A₀ gives acyclicity in all degrees (`Algebra.TopMemberContraction`).
-- `Length`: len on subgroups with len Y = 0 ⇒ Y = 0, and for all Y, A: Y ⊆ A or len (Y ∩ A) < len Y
-- (e.g. dimension of subspaces of a finite-dimensional space over a finite field, supplied as data).
-- `vanishing`: homology vanishes in degrees ≥ max(1, len X).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.GradedVanishing {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (_∩_; In; Cycle)
open import Algebra.ConeTransfer G using (Chain-in; module Split)
open import Algebra.TopVanishing G using (size)
import Algebra.TopMemberContraction G as TM
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n; _⊔_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)

Supp≥ : ∀ {n} → ℕ → Chain n → Set ℓ
Supp≥ L f = ∀ U → size U < L → f U ≈ ε

-- ∂g at V reads g only at sets of size |V| + 1.
∂-agree : ∀ {n} (g g′ : Chain n) V → (∀ U → size U P.≡ suc (size V) → g U ≈ g′ U) → ∂ g V ≈ ∂ g′ V
∂-agree g g′ [] e = refl
∂-agree g g′ (false ∷ V) e = ∙-cong (e (true ∷ V) P.refl) (∂-agree _ _ V (λ U s → e (false ∷ U) s))
∂-agree g g′ (true ∷ V) e = ⁻¹-cong (∂-agree _ _ V (λ U s → e (true ∷ U) (P.cong suc s)))

module _ {p : Level} where
  Acyc≥ : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → ℕ → Set (c ⊔ˡ ℓ ⊔ˡ p)
  Acyc≥ {n} X As L = ∀ f → Chain-in X As f → Cycle f → Supp≥ L f →
    Σ[ b ∈ Chain n ] (Chain-in X As b × Supp≥ (suc L) b × ∂ b ≋ f)

  mono≥ : ∀ {n} {X : Subgroup p} {As : Fin n → Subgroup p} {L L′} → L ≤ L′ → Acyc≥ X As L → Acyc≥ X As L′
  mono≥ {n} {X} {As} {L} {L′} le ac f m c s = b′ , b′-in , b′-s , b′-∂
    where
    r = ac f m c (λ U u → s U (NP.<-≤-trans u le))
    b = proj₁ r
    -- Truncate b below L′ + 1.
    b′ : Chain n
    b′ U with size U NP.<? suc L′
    ... | yes _ = ε
    ... | no _ = b U
    b′-in : Chain-in X As b′
    b′-in U with size U NP.<? suc L′
    ... | yes _ = ε-closed X , λ i _ → ε-closed (As i)
    ... | no _ = proj₁ (proj₂ r) U
    b′-s : Supp≥ (suc L′) b′
    b′-s U u with size U NP.<? suc L′
    ... | yes _ = refl
    ... | no ¬u = ⊥-elim (¬u u)
    b′-∂ : ∂ b′ ≋ f
    b′-∂ V with size V NP.<? L′
    ... | yes v = trans (∂-agree b′ (λ _ → ε) V low) (trans (∂-zero V) (sym (s V v)))
      where
      low : ∀ U → size U P.≡ suc (size V) → b′ U ≈ ε
      low U e with size U NP.<? suc L′
      ... | yes _ = refl
      ... | no ¬u = ⊥-elim (¬u (P.subst (_< suc L′) (P.sym e) (s≤s v)))
    ... | no ¬v = trans (∂-agree b′ b V high) (proj₂ (proj₂ (proj₂ r)) V)
      where
      high : ∀ U → size U P.≡ suc (size V) → b′ U ≈ b U
      high U e with size U NP.<? suc L′
      ... | yes u = ⊥-elim (¬v (NP.≤-pred (P.subst (_< suc L′) e u)))
      ... | no _ = refl

  -- A zero ambient group: every chain is 0.
  zero≥ : ∀ {n} (X : Subgroup p) (As : Fin n → Subgroup p) → (∀ {x} → member X x → x ≈ ε) → ∀ L → Acyc≥ X As L
  zero≥ X As z L f m c s = (λ _ → ε) , (λ U → ε-closed X , λ i _ → ε-closed (As i)) , (λ _ _ → refl) ,
    λ V → trans (∂-zero V) (sym (z (proj₁ (m V))))

  top≥ : ∀ {n} (X : Subgroup p) (As : Fin (suc n) → Subgroup p) → (∀ {x} → member X x → member (As zero) x) →
    ∀ L → Acyc≥ X As L
  top≥ X As X⊆A₀ L f m c s = TM.h f , TM.h-in X As X⊆A₀ f m , hs ,
    λ U → trans (sym (trans (∙-congˡ (h0 U)) (identityʳ _))) (TM.homotopy f U)
    where
    hs : Supp≥ (suc L) (TM.h f)
    hs (true ∷ V) (s≤s u) = s (false ∷ V) u
    hs (false ∷ V) _ = refl
    h0 : ∀ U → TM.h (∂ f) U ≈ ε
    h0 (true ∷ V) = c (false ∷ V)
    h0 (false ∷ V) = refl

  module _ {n} (X : Subgroup p) (As : Fin (suc n) → Subgroup p) where
    open Split X As

    private
      res⇒del : ∀ {V x} → In X′ Res V x → In X Rest V x
      res⇒del ((x∈ , _) , w) = x∈ , λ i e → proj₂ (w i e)
      res⇒true : ∀ {V x} → In X′ Res V x → In X As (true ∷ V) x
      res⇒true ((x∈ , a∈) , w) = x∈ , λ { zero _ → a∈ ; (suc i) e → proj₂ (w i e) }
      del⇒false : ∀ {V x} → In X Rest V x → In X As (false ∷ V) x
      del⇒false (x∈ , w) = x∈ , λ { zero () ; (suc i) e → w i e }
      true⇒res : ∀ {V x} → In X As (true ∷ V) x → In X′ Res V x
      true⇒res (x∈ , w) = (x∈ , w zero P.refl) , λ i e → w zero P.refl , w (suc i) e
      false⇒del : ∀ {V x} → In X As (false ∷ V) x → In X Rest V x
      false⇒del (x∈ , w) = x∈ , λ i e → w (suc i) e

    cone≥ : ∀ {L} → Acyc≥ X Rest (suc L) → Acyc≥ X′ Res L → Acyc≥ X As (suc L)
    cone≥ {L} del res f m c s = b , b-in , b-s , b-∂
      where
      ft ff : Chain n
      ft V = f (true ∷ V)
      ff V = f (false ∷ V)
      ft-cyc : Cycle ft
      ft-cyc V = trans (sym (⁻¹-involutive _)) (trans (⁻¹-cong (c (true ∷ V))) ε⁻¹≈ε)
      rt = res ft (λ V → true⇒res (m (true ∷ V))) ft-cyc (λ V u → s (true ∷ V) (s≤s u))
      bt = proj₁ rt
      g : Chain n
      g V = ff V ∙ bt V
      g-in : Chain-in X Rest g
      g-in V = let (x∈ , w) = false⇒del {V} {ff V} (m (false ∷ V)) ; (y∈ , v) = res⇒del {V} {bt V} (proj₁ (proj₂ rt) V) in
               ∙-closed X x∈ y∈ , λ i e → ∙-closed (As (suc i)) (w i e) (v i e)
      sum0 : ∀ V → ft V ∙ ∂ ff V ≈ ε
      sum0 V = c (false ∷ V)
      g-cyc : Cycle g
      g-cyc V = trans (∂-add ff bt V)
        (trans (∙-cong (trans (sym (identityˡ _)) (trans (∙-congʳ (sym (inverseˡ (ft V)))) (trans (assoc _ _ _) (trans (∙-congˡ (sum0 V)) (identityʳ _)))))
                       (proj₂ (proj₂ (proj₂ rt)) V))
               (inverseˡ (ft V)))
      g-s : Supp≥ (suc L) g
      g-s V u = trans (∙-cong (s (false ∷ V) u) (proj₁ (proj₂ (proj₂ rt)) V u)) (identityˡ ε)
      rf = del g g-in g-cyc g-s
      b : Chain (suc n)
      b (true ∷ V) = bt V ⁻¹
      b (false ∷ V) = proj₁ rf V
      b-in : Chain-in X As b
      b-in (true ∷ V) = let ((x∈ , a∈) , w) = proj₁ (proj₂ rt) V in
        res⇒true ((⁻¹-closed X x∈ , ⁻¹-closed (As zero) a∈) , λ i e → ⁻¹-closed (As zero) (proj₁ (w i e)) , ⁻¹-closed (As (suc i)) (proj₂ (w i e)))
      b-in (false ∷ V) = del⇒false (proj₁ (proj₂ rf) V)
      b-s : Supp≥ (suc (suc L)) b
      b-s (true ∷ V) (s≤s u) = trans (⁻¹-cong (proj₁ (proj₂ (proj₂ rt)) V u)) ε⁻¹≈ε
      b-s (false ∷ V) u = proj₁ (proj₂ (proj₂ rf)) V u
      b-∂ : ∂ b ≋ f
      b-∂ (true ∷ V) = trans (⁻¹-cong (trans (∂-inverse bt V) (⁻¹-cong (proj₂ (proj₂ (proj₂ rt)) V)))) (⁻¹-involutive _)
      b-∂ (false ∷ V) = trans (∙-congˡ (trans (proj₂ (proj₂ (proj₂ rf)) V) (comm _ _)))
        (trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseˡ (bt V))) (identityˡ _)))

  record Length : Set (c ⊔ˡ ℓ ⊔ˡ Level.suc p) where
    field
      len : Subgroup p → ℕ
      len-zero : ∀ Y → len Y P.≡ 0 → ∀ {y} → member Y y → y ≈ ε
      split : ∀ Y B → (∀ {y} → member Y y → member B y) ⊎ (suc (len (Y ∩ B)) ≤ len Y)

  private
    arith : ∀ k x → suc (suc k) ≤ x → suc k ≤ ℕ.pred (1 ℕ.⊔ x)
    arith k (suc (suc x)) (s≤s (s≤s le)) = s≤s le

    sp : ∀ x → 1 ℕ.⊔ x P.≡ suc (ℕ.pred (1 ℕ.⊔ x))
    sp zero = P.refl
    sp (suc x) = P.refl

  module _ (Ln : Length) where
    open Length Ln

    bound : Subgroup p → ℕ
    bound Y = 1 ℕ.⊔ len Y

    vanishing : ∀ {n} (X : Subgroup p) (As : Fin n → Subgroup p) → Acyc≥ X As (bound X)
    vanishing {zero} X As f m c s = (λ _ → ε) , (λ U → ε-closed X , λ ()) , (λ _ _ → refl) ,
      λ { [] → sym (s [] (NP.m≤m⊔n 1 (len X))) }
    vanishing {suc n} X As with split X (As zero)
    ... | inj₁ X⊆A₀ = top≥ X As X⊆A₀ (bound X)
    ... | inj₂ lt = P.subst (Acyc≥ X As) (P.sym bound≡) (cone≥ X As del res)
      where
      L′ = ℕ.pred (bound X)
      bound≡ : bound X P.≡ suc L′
      bound≡ = sp (len X)
      del : Acyc≥ X (λ i → As (suc i)) (suc L′)
      del = P.subst (Acyc≥ X (λ i → As (suc i))) bound≡ (vanishing X (λ i → As (suc i)))
      X′ = X ∩ As zero
      res : Acyc≥ X′ (λ i → As zero ∩ As (suc i)) L′
      res with len X′ in eq
      ... | zero = zero≥ X′ (λ i → As zero ∩ As (suc i)) (len-zero X′ eq) L′
      ... | suc k = mono≥ {X = X′} {As = λ i → As zero ∩ As (suc i)} le (vanishing X′ (λ i → As zero ∩ As (suc i)))
        where
        le : bound X′ ≤ L′
        le = P.subst (λ t → 1 ℕ.⊔ t ≤ L′) (P.sym eq) (arith k (len X) lt)
