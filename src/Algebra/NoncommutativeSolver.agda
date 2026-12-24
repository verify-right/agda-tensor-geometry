{-# OPTIONS --safe --without-K #-}
-- A normalizer for identities in a (noncommutative) ring.
--
-- Expressions over n variables (`Expr`) are expanded into signed words (`norm`): a monomial is a sign and a
-- word in the variables, with interpretation ±ρ(w₁)·…·ρ(w_k). `solve e₁ e₂ _` proves ⟦e₁⟧ ≈ ⟦e₂⟧ whenever the
-- monomials of e₁ − e₂ cancel in opposite pairs (`cancels`, decided by computation). Soundness uses only the ring
-- axioms; multiplication is not assumed commutative. Intended for operator identities (perturbation lemma,
-- tensor trick) in endomorphism rings, the role of Lean's `noncomm_ring` in TauCeti.
open import Algebra.Bundles using (Ring)
module Algebra.NoncommutativeSolver {c ℓ} (R : Ring c ℓ) where

open Ring R
open import Algebra.Properties.Ring R using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive; -0#≈0#)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
open import Algebra.FoldMap as FoldMap using (rules)
import Data.Nat.Base as ℕ
open ℕ using (ℕ)
import Data.List.Base
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Bool.Base using (Bool; true; false; not; _xor_; T)
import Data.Bool.Properties as BoolP
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as ListP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
import Data.Product.Properties as ProdP
open import Relation.Nullary using (yes; no; Dec)
import Relation.Binary.PropositionalEquality as P
open import Data.Unit.Base using (⊤)
open import Relation.Binary.Reasoning.Setoid setoid

infixl 6 _⊕_
infixl 7 _⊗_
data Expr (n : ℕ) : Set where
  var : Fin n → Expr n
  𝟎 𝟏 : Expr n
  _⊕_ _⊗_ : Expr n → Expr n → Expr n
  ⊝_ : Expr n → Expr n

module _ {n : ℕ} (ρ : Fin n → Carrier) where
  ⟦_⟧ : Expr n → Carrier
  ⟦ var i ⟧ = ρ i
  ⟦ 𝟎 ⟧ = 0#
  ⟦ 𝟏 ⟧ = 1#
  ⟦ a ⊕ b ⟧ = ⟦ a ⟧ + ⟦ b ⟧
  ⟦ a ⊗ b ⟧ = ⟦ a ⟧ * ⟦ b ⟧
  ⟦ ⊝ a ⟧ = - ⟦ a ⟧

  Mono : Set
  Mono = Bool × List (Fin n)

  word : List (Fin n) → Carrier
  word [] = 1#
  word (i ∷ w) = ρ i * word w

  sgn : Bool → Carrier → Carrier
  sgn true x = x
  sgn false x = - x

  ⟦_⟧m : Mono → Carrier
  ⟦ s , w ⟧m = sgn s (word w)

  ⟦_⟧l : List Mono → Carrier
  ⟦ [] ⟧l = 0#
  ⟦ m ∷ ms ⟧l = ⟦ m ⟧m + ⟦ ms ⟧l

  flip : Mono → Mono
  flip (s , w) = not s , w

  mulM : Mono → Mono → Mono
  mulM (s , w) (t , v) = not (s xor t) , w ++ v

  mul : List Mono → List Mono → List Mono
  mul ms ns = concatMap (λ m → map (mulM m) ns) ms

  norm : Expr n → List Mono
  norm (var i) = (true , i ∷ []) ∷ []
  norm 𝟎 = []
  norm 𝟏 = (true , []) ∷ []
  norm (a ⊕ b) = norm a ++ norm b
  norm (a ⊗ b) = mul (norm a) (norm b)
  norm (⊝ a) = map flip (norm a)

  ++-sound : ∀ ms ns → ⟦ ms ++ ns ⟧l ≈ ⟦ ms ⟧l + ⟦ ns ⟧l
  ++-sound [] ns = sym (+-identityˡ _)
  ++-sound (m ∷ ms) ns = trans (+-congˡ (++-sound ms ns)) (sym (+-assoc _ _ _))

  flip-sound : ∀ m → ⟦ flip m ⟧m ≈ - ⟦ m ⟧m
  flip-sound (true , w) = refl
  flip-sound (false , w) = sym (-‿involutive _)

  map-flip : ∀ ms → ⟦ map flip ms ⟧l ≈ - ⟦ ms ⟧l
  map-flip [] = sym -0#≈0#
  map-flip (m ∷ ms) = trans (+-cong (flip-sound m) (map-flip ms)) (⁻¹-∙-comm _ _)

  word-++ : ∀ w v → word (w ++ v) ≈ word w * word v
  word-++ = FoldMap.Laws.++-homo *-monoid {h = word} (rules refl λ _ _ → refl)

  sgn-mul : ∀ s t x y → sgn s x * sgn t y ≈ sgn (not (s xor t)) (x * y)
  sgn-mul true true x y = refl
  sgn-mul true false x y = sym (-‿distribʳ-* x y)
  sgn-mul false true x y = sym (-‿distribˡ-* x y)
  sgn-mul false false x y = trans (sym (-‿distribˡ-* x (- y))) (trans (-‿cong (sym (-‿distribʳ-* x y))) (-‿involutive _))

  mulM-sound : ∀ m k → ⟦ mulM m k ⟧m ≈ ⟦ m ⟧m * ⟦ k ⟧m
  mulM-sound (s , w) (t , v) = sym (trans (sgn-mul s t (word w) (word v)) (sgn-cong (not (s xor t)) (sym (word-++ w v))))
    where
    sgn-cong : ∀ b {x y} → x ≈ y → sgn b x ≈ sgn b y
    sgn-cong true e = e
    sgn-cong false e = -‿cong e

  map-mulM : ∀ m ns → ⟦ map (mulM m) ns ⟧l ≈ ⟦ m ⟧m * ⟦ ns ⟧l
  map-mulM m [] = sym (zeroʳ _)
  map-mulM m (k ∷ ns) = trans (+-cong (mulM-sound m k) (map-mulM m ns)) (sym (distribˡ _ _ _))

  mul-sound : ∀ ms ns → ⟦ mul ms ns ⟧l ≈ ⟦ ms ⟧l * ⟦ ns ⟧l
  mul-sound [] ns = sym (zeroˡ _)
  mul-sound (m ∷ ms) ns = trans (++-sound (map (mulM m) ns) (mul ms ns))
    (trans (+-cong (map-mulM m ns) (mul-sound ms ns)) (sym (distribʳ _ _ _)))

  norm-sound : ∀ e → ⟦ norm e ⟧l ≈ ⟦ e ⟧
  norm-sound (var i) = trans (+-identityʳ _) (*-identityʳ (ρ i))
  norm-sound 𝟎 = refl
  norm-sound 𝟏 = +-identityʳ _
  norm-sound (a ⊕ b) = trans (++-sound (norm a) (norm b)) (+-cong (norm-sound a) (norm-sound b))
  norm-sound (a ⊗ b) = trans (mul-sound (norm a) (norm b)) (*-cong (norm-sound a) (norm-sound b))
  norm-sound (⊝ a) = trans (map-flip (norm a)) (-‿cong (norm-sound a))

  -- Cancellation of opposite monomials.
  _≟m_ : (x y : Mono) → Dec (x P.≡ y)
  _≟m_ = ProdP.≡-dec BoolP._≟_ (ListP.≡-dec FinP._≟_)

  remove : Mono → List Mono → Maybe (List Mono)
  remove x [] = nothing
  remove x (m ∷ ms) with x ≟m m
  ... | yes _ = just ms
  ... | no _ with remove x ms
  ...   | just ms′ = just (m ∷ ms′)
  ...   | nothing = nothing

  remove-sound : ∀ x ms {ms′} → remove x ms P.≡ just ms′ → ⟦ ms ⟧l ≈ ⟦ x ⟧m + ⟦ ms′ ⟧l
  remove-sound x (m ∷ ms) e with x ≟m m
  remove-sound x (m ∷ ms) P.refl | yes P.refl = refl
  ... | no _ with remove x ms in eq
  remove-sound x (m ∷ ms) P.refl | no _ | just ms′ =
    trans (+-congˡ (remove-sound x ms eq)) (trans (sym (+-assoc _ _ _)) (trans (+-congʳ (+-comm _ _)) (+-assoc _ _ _)))

  cancelsF : ℕ → List Mono → Bool
  cancelsF _ [] = true
  cancelsF ℕ.zero (m ∷ ms) = false
  cancelsF (ℕ.suc f) (m ∷ ms) with remove (flip m) ms
  ... | just ms′ = cancelsF f ms′
  ... | nothing = false

  cancels : List Mono → Bool
  cancels ms = cancelsF (Data.List.Base.length ms) ms

  cancelsF-sound : ∀ f ms → T (cancelsF f ms) → ⟦ ms ⟧l ≈ 0#
  cancelsF-sound _ [] _ = refl
  cancelsF-sound (ℕ.suc f) (m ∷ ms) t with remove (flip m) ms in eq
  ... | just ms′ = begin
    ⟦ m ⟧m + ⟦ ms ⟧l                       ≈⟨ +-congˡ (remove-sound (flip m) ms eq) ⟩
    ⟦ m ⟧m + (⟦ flip m ⟧m + ⟦ ms′ ⟧l)       ≈⟨ sym (+-assoc _ _ _) ⟩
    (⟦ m ⟧m + ⟦ flip m ⟧m) + ⟦ ms′ ⟧l       ≈⟨ +-congʳ (trans (+-congˡ (flip-sound m)) (-‿inverseʳ _)) ⟩
    0# + ⟦ ms′ ⟧l                           ≈⟨ +-identityˡ _ ⟩
    ⟦ ms′ ⟧l                                ≈⟨ cancelsF-sound f ms′ t ⟩
    0#                                      ∎

  cancels-sound : ∀ ms → T (cancels ms) → ⟦ ms ⟧l ≈ 0#
  cancels-sound ms = cancelsF-sound _ ms

  solve : ∀ (e₁ e₂ : Expr n) → T (cancels (norm e₁ ++ map flip (norm e₂))) → ⟦ e₁ ⟧ ≈ ⟦ e₂ ⟧
  solve e₁ e₂ t = x∙y⁻¹≈ε⇒x≈y ⟦ e₁ ⟧ ⟦ e₂ ⟧ (begin
    ⟦ e₁ ⟧ - ⟦ e₂ ⟧                                    ≈⟨ sym (+-cong (norm-sound e₁) (trans (map-flip (norm e₂)) (-‿cong (norm-sound e₂)))) ⟩
    ⟦ norm e₁ ⟧l + ⟦ map flip (norm e₂) ⟧l              ≈⟨ sym (++-sound (norm e₁) (map flip (norm e₂))) ⟩
    ⟦ norm e₁ ++ map flip (norm e₂) ⟧l                  ≈⟨ cancels-sound (norm e₁ ++ map flip (norm e₂)) t ⟩
    0#                                                  ∎)
    where open import Algebra.Properties.Group +-group using (x∙y⁻¹≈ε⇒x≈y)

-- Example: (x + y)(x − y) = x² − xy + yx − y² with xy ≠ yx kept apart.
module _ (x y : Carrier) where
  private
    open import Data.Fin.Base using () renaming (zero to f0; suc to fs)
    ρ₂ : Fin 2 → Carrier
    ρ₂ f0 = x
    ρ₂ (fs _) = y
    X Y : Expr 2
    X = var f0
    Y = var (fs f0)

  difference-of-squares : (x + y) * (x - y) ≈ ((x * x - x * y) + y * x) - y * y
  difference-of-squares = solve ρ₂ ((X ⊕ Y) ⊗ (X ⊕ (⊝ Y))) ((((X ⊗ X) ⊕ (⊝ (X ⊗ Y))) ⊕ (Y ⊗ X)) ⊕ (⊝ (Y ⊗ Y))) _
