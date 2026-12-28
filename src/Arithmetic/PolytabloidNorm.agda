{-# OPTIONS --safe --without-K #-}

-- The squared norm of a polytabloid is the order of its column group.
--
-- Let e_t = Σ_{σ ∈ C_t} sgn(σ) {σ t}, with coordinate function `coef`.  For ⟨f, g⟩ = Σ_r f(r) g(r) the tabloids are
-- orthonormal.  If different entries have different cells, then different elements of C_t give different tabloids
-- (`rowIn-injective`: rows and columns determine the cells).  Hence `polytabloid-norm`: ⟨e_t, e_t⟩ = |C_t|.
--
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §4.

module Arithmetic.PolytabloidNorm where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; length; map)
import Data.List.Membership.Setoid as Membership
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
open import Data.Nat.Base using (ℕ; suc; _^_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup)
open import Function.Base using (_∘_)
open import Function.Bundles using (Inverse)
import Data.Fin.Permutation as FP
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Algebra.FinSumSupport QP.+-0-monoid using (sum-single)
open import Algebra.RationalAMGM using (ν; ν-+)
open import Arithmetic.ColumnGroup using (ColumnGroup; ColumnGroup-∈; ColumnGroup-unique; Cok)
open import Arithmetic.GarnirTableau using (rowOf; colOf; rowIn; src)
open import Arithmetic.IntegerRational using (ι; +-homo)
open import Arithmetic.JucysMurphyAdjacentTransposition using (Extensional)
open import Arithmetic.PermutationSign using (sgnB-cong)
open import Arithmetic.PolytabloidTriangular using (_≈T_; _≈T?_; sgnZ; pick; sumZ; term; coef)
open import Arithmetic.SignedPermutationAction using (SPerm)
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidInnerProduct using (form; form-cong; form-comm; form-+; form-*)
open import Tensor.WordBasis using (wix; wenum; wenum-wix; wix-wenum)

open SPerm

private
  sign-square : ∀ b → ι (sgnZ b) ℚ.* ι (sgnZ b) ≡ 1ℚ
  sign-square false = refl
  sign-square true  = refl

  pick-yes : ∀ {A : Set} (d : Dec A) → A → ∀ a → pick d a ≡ a
  pick-yes (yes _) _ a = refl
  pick-yes (no ¬h) h a = ⊥-elim (¬h h)

  pick-no : ∀ {A : Set} (d : Dec A) → ¬ A → ∀ a → pick d a ≡ + 0
  pick-no (yes h) ¬h a = ⊥-elim (¬h h)
  pick-no (no _)  _  a = refl

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y) where
  private
    S = SPermSetoid n
    module SS = Setoid S
    open Membership S using (_∈_)

    C : List (SPerm (Fin n))
    C = ColumnGroup ℕP._≟_ pos

    δ : SPerm (Fin n) → Tabloid ℓ n → ℚ
    δ σ r = ι (term pos r σ)

    partial : List (SPerm (Fin n)) → Tabloid ℓ n → ℚ
    partial L r = ι (sumZ (map (term pos r) L))

  -- an element of the column group is determined by its tabloid
  rowIn-injective : ∀ {σ τ} → Cok ℕP._≟_ pos σ → Cok ℕP._≟_ pos τ → rowIn pos σ ≈T rowIn pos τ → σ ≈ₛ τ
  rowIn-injective {σ} {τ} (hσ , cσ) (hτ , cτ) e = mk≈ same (trans hσ (trans (sgnB-cong same) (sym hτ)))
    where
    source : ∀ x → src pos σ x ≡ src pos τ x
    source x = pos-inj (cong₂ _,_ (e x) (trans (cσ x) (sym (cτ x))))
    same : ∀ x → Inverse.to (π σ) x ≡ Inverse.to (π τ) x
    same x = trans (sym (FP.inverseʳ (π τ)))
      (cong (Inverse.to (π τ)) (trans (sym (source (Inverse.to (π σ) x))) (FP.inverseˡ (π σ))))

  private
    δ-at : ∀ σ r → rowIn pos σ ≈T r → δ σ r ≡ ι (sgnZ (sign σ))
    δ-at σ r e = cong ι (pick-yes (rowIn pos σ ≈T? r) e (sgnZ (sign σ)))

    δ-off : ∀ σ r → ¬ (rowIn pos σ ≈T r) → δ σ r ≡ 0ℚ
    δ-off σ r e = cong ι (pick-no (rowIn pos σ ≈T? r) e (sgnZ (sign σ)))

    -- pairing with a signed tabloid evaluates there
    evaluate : ∀ σ {g : Tabloid ℓ n → ℚ} → Extensional g → form (δ σ) g ≡ ι (sgnZ (sign σ)) ℚ.* g (rowIn pos σ)
    evaluate σ {g} ext = trans
      (sum-single (λ k → δ σ (word k) ℚ.* g (word k)) k₀ off)
      (cong₂ ℚ._*_ (δ-at σ (word k₀) (λ x → sym (at x))) (ext at))
      where
      word : Fin (ℓ ^ n) → Tabloid ℓ n
      word k = lookup (wenum n k)
      k₀ : Fin (ℓ ^ n)
      k₀ = wix (tabulate (rowIn pos σ))
      at : ∀ x → word k₀ x ≡ rowIn pos σ x
      at x = trans (cong (λ w → lookup w x) (wenum-wix (tabulate (rowIn pos σ)))) (lookup∘tabulate (rowIn pos σ) x)
      off : ∀ k → k ≢ k₀ → δ σ (word k) ℚ.* g (word k) ≡ 0ℚ
      off k ne = trans (cong (ℚ._* g (word k)) (δ-off σ (word k) (λ e → ne
        (trans (sym (wix-wenum n k)) (cong wix (trans (sym (tabulate∘lookup (wenum n k))) (tabulate-cong (λ x → sym (e x)))))))))
        (QP.*-zeroˡ (g (word k)))

    term-extensional : ∀ σ {r s : Tabloid ℓ n} → r ≈T s → term pos r σ ≡ term pos s σ
    term-extensional σ {r} {s} e = go (rowIn pos σ ≈T? r)
      where
      a : ℤ
      a = sgnZ (sign σ)
      go : (d : Dec (rowIn pos σ ≈T r)) → pick d a ≡ pick (rowIn pos σ ≈T? s) a
      go (yes h) = sym (pick-yes (rowIn pos σ ≈T? s) (λ x → trans (h x) (e x)) a)
      go (no ¬h) = sym (pick-no (rowIn pos σ ≈T? s) (λ h → ¬h (λ x → trans (h x) (sym (e x)))) a)

    sum-extensional : ∀ L {r s : Tabloid ℓ n} → r ≈T s → sumZ (map (term pos r) L) ≡ sumZ (map (term pos s) L)
    sum-extensional []      e = refl
    sum-extensional (σ ∷ L) e = cong₂ ℤ._+_ (term-extensional σ e) (sum-extensional L e)

    split : ∀ σ L r → partial (σ ∷ L) r ≡ δ σ r ℚ.+ partial L r
    split σ L r = +-homo (term pos r σ) (sumZ (map (term pos r) L))

    -- the other elements do not reach the tabloid of σ
    vanish : ∀ σ L → Cok ℕP._≟_ pos σ → All (Cok ℕP._≟_ pos) L → All (λ τ → ¬ (σ ≈ₛ τ)) L →
      sumZ (map (term pos (rowIn pos σ)) L) ≡ + 0
    vanish σ []      cσ []         []         = refl
    vanish σ (τ ∷ L) cσ (cτ ∷ cL) (ne ∷ nes) = cong₂ ℤ._+_
      (pick-no (rowIn pos τ ≈T? rowIn pos σ) (λ e → ne (rowIn-injective cσ cτ (λ x → sym (e x)))) (sgnZ (sign τ)))
      (vanish σ L cσ cL nes)

    partial-norm : ∀ L → All (Cok ℕP._≟_ pos) L → UniqueS.Unique S L → form (partial L) (partial L) ≡ ν (length L)
    partial-norm [] _ _ = trans (form-cong {g = partial []} {partial []} zero-times (λ _ → refl))
      (trans (form-* 0ℚ (partial []) (partial [])) (QP.*-zeroˡ (form (partial []) (partial []))))
      where
      zero-times : ∀ r → partial [] r ≡ 0ℚ ℚ.* partial [] r
      zero-times r = refl
    partial-norm (σ ∷ L) (cσ ∷ cL) (ne AP.∷ uL) = begin
      form (partial (σ ∷ L)) (partial (σ ∷ L))
        ≡⟨ form-cong (split σ L) (split σ L) ⟩
      form u u
        ≡⟨ form-+ (δ σ) (partial L) u ⟩
      form (δ σ) u ℚ.+ form (partial L) u
        ≡⟨ cong₂ ℚ._+_ first (trans (form-comm (partial L) u) (form-+ (δ σ) (partial L) (partial L))) ⟩
      1ℚ ℚ.+ (form (δ σ) (partial L) ℚ.+ form (partial L) (partial L))
        ≡⟨ cong₂ (λ p q → 1ℚ ℚ.+ (p ℚ.+ q)) mixed (partial-norm L cL uL) ⟩
      1ℚ ℚ.+ (0ℚ ℚ.+ ν (length L))
        ≡⟨ cong (1ℚ ℚ.+_) (QP.+-identityˡ (ν (length L))) ⟩
      1ℚ ℚ.+ ν (length L)
        ≡⟨ ν-+ 1 (length L) ⟨
      ν (suc (length L)) ∎
      where
      open ≡-Reasoning
      s : ℚ
      s = ι (sgnZ (sign σ))
      u : Tabloid ℓ n → ℚ
      u r = δ σ r ℚ.+ partial L r
      u-extensional : Extensional u
      u-extensional e = cong₂ ℚ._+_ (cong ι (term-extensional σ e)) (cong ι (sum-extensional L e))
      absent : partial L (rowIn pos σ) ≡ 0ℚ
      absent = cong ι (vanish σ L cσ cL ne)
      mixed : form (δ σ) (partial L) ≡ 0ℚ
      mixed = trans (evaluate σ (λ e → cong ι (sum-extensional L e)))
        (trans (cong (s ℚ.*_) absent) (QP.*-zeroʳ s))
      first : form (δ σ) u ≡ 1ℚ
      first = trans (evaluate σ u-extensional)
        (trans (cong (s ℚ.*_) (trans (cong₂ ℚ._+_ (δ-at σ (rowIn pos σ) (λ _ → refl)) absent) (QP.+-identityʳ s)))
          (sign-square (sign σ)))

    members : ∀ L → (∀ {σ} → σ ∈ L → Cok ℕP._≟_ pos σ) → All (Cok ℕP._≟_ pos) L
    members []      h = []
    members (σ ∷ L) h = h (here SS.refl) ∷ members L (h ∘ there)

  -- ⟨e_t, e_t⟩ = |C_t|
  polytabloid-norm : form (λ r → ι (coef pos r)) (λ r → ι (coef pos r)) ≡ ν (length (ColumnGroup ℕP._≟_ pos))
  polytabloid-norm = partial-norm C (members C (ColumnGroup-∈ ℕP._≟_ pos)) (ColumnGroup-unique ℕP._≟_ pos)
