{-# OPTIONS --safe --without-K #-}
-- Convex hulls and linear maps; the hull of a union.
--
-- For a ℚ-linear map T between rational modules,
--   conv (T[W]) = T[conv W]                      (conv-map⁺, conv-map⁻)
-- and, for two sets A, B,
--   x ∈ conv (A ∪ B)  iff  x = a + b  where a and b are nonnegative
--   combinations of A and B whose masses add to 1       (union-split, union-join)
-- (no division: the masses are not normalised).
-- Together with translation and scaling (Arithmetic.ConvexCalculus) this
-- gives affine maps x ↦ T x + c.
module Arithmetic.ConvexMap where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

record LinearMap (M N : QModule) : Set where
  module A = QModule M
  module B = QModule N
  field
    T : A.P → B.P
    T-⊕ : ∀ x y → T (x A.⊕ y) ≡ T x B.⊕ T y
    T-⊙ : ∀ s x → T (s A.⊙ x) ≡ s B.⊙ T x

module Maps (M N : QModule) (F : LinearMap M N) where
  open LinearMap F
  private
    module S = Calc M
    module R = Calc N
  open QModule M using () renaming (𝟎 to 𝟎ₘ; _⊕_ to _⊕ₘ_; _⊙_ to _⊙ₘ_)
  open QModule N using () renaming (𝟎 to 𝟎ₙ; _⊕_ to _⊕ₙ_; _⊙_ to _⊙ₙ_)

  Img : (QModule.P M → Set) → QModule.P N → Set
  Img W z = Σ (QModule.P M) λ p → W p × T p ≡ z

  T-𝟎 : T 𝟎ₘ ≡ 𝟎ₙ
  T-𝟎 = trans (cong T (sym (QModule.⊙-zero M 𝟎ₘ))) (trans (T-⊙ 0ℚ 𝟎ₘ) (QModule.⊙-zero N (T 𝟎ₘ)))

  tm : ∀ W → List (S.Item W) → List (R.Item (Img W))
  tm W [] = []
  tm W (i ∷ r) = R.item (S.w i) (S.nn i) (T (S.pt i)) (S.pt i , S.mem i , refl) ∷ tm W r

  ⟦tm⟧ : ∀ W (ws : List (S.Item W)) → R.⟦ tm W ws ⟧ ≡ T S.⟦ ws ⟧
  ⟦tm⟧ W [] = sym T-𝟎
  ⟦tm⟧ W (i ∷ r) = trans (cong₂ _⊕ₙ_ (sym (T-⊙ (S.w i) (S.pt i))) (⟦tm⟧ W r)) (sym (T-⊕ _ _))

  mass-tm : ∀ W (ws : List (S.Item W)) → R.mass (tm W ws) ≡ S.mass ws
  mass-tm W [] = refl
  mass-tm W (i ∷ r) = cong (S.w i +_) (mass-tm W r)

  -- Theorem. T[conv W] ⊆ conv T[W].
  conv-map⁺ : ∀ W {x} → S.Conv W x → R.Conv (Img W) (T x)
  conv-map⁺ W (ws , m , e) = tm W ws , trans (mass-tm W ws) m , trans (⟦tm⟧ W ws) (cong T e)

  lift : ∀ W → List (R.Item (Img W)) → List (S.Item W)
  lift W [] = []
  lift W (R.item s n z (p , mp , e) ∷ r) = S.item s n p mp ∷ lift W r

  mass-lift : ∀ W (ws : List (R.Item (Img W))) → S.mass (lift W ws) ≡ R.mass ws
  mass-lift W [] = refl
  mass-lift W (R.item s n z (p , mp , e) ∷ r) = cong (s +_) (mass-lift W r)

  ⟦lift⟧ : ∀ W (ws : List (R.Item (Img W))) → T S.⟦ lift W ws ⟧ ≡ R.⟦ ws ⟧
  ⟦lift⟧ W [] = T-𝟎
  ⟦lift⟧ W (R.item s n z (p , mp , e) ∷ r) =
    trans (T-⊕ (s ⊙ₘ p) _) (cong₂ _⊕ₙ_ (trans (T-⊙ s p) (cong (s ⊙ₙ_) e)) (⟦lift⟧ W r))

  -- Theorem. conv T[W] ⊆ T[conv W].
  conv-map⁻ : ∀ W {y} → R.Conv (Img W) y →
    Σ (QModule.P M) λ x → S.Conv W x × T x ≡ y
  conv-map⁻ W (ws , m , e) = S.⟦ lift W ws ⟧ , (lift W ws , trans (mass-lift W ws) m , refl) , trans (⟦lift⟧ W ws) e

------------------------------------------------------------------------
-- Hull of a union

module Union (M : QModule) where
  open QModule M
  open Calc M

  split : ∀ {A B} (ws : List (Item (λ p → A p ⊎ B p))) →
    Σ (List (Item A)) λ as → Σ (List (Item B)) λ bs →
      mass as + mass bs ≡ mass ws × ⟦ as ⟧ ⊕ ⟦ bs ⟧ ≡ ⟦ ws ⟧
  split [] = [] , [] , Q.+-identityˡ 0ℚ , ⊕-identityˡ 𝟎
  split (item s n p (inj₁ a) ∷ r) with split r
  ... | as , bs , m , e =
    item s n p a ∷ as , bs , trans (Q.+-assoc s (mass as) (mass bs)) (cong (s +_) m)
    , trans (⊕-assoc (s ⊙ p) ⟦ as ⟧ ⟦ bs ⟧) (cong (s ⊙ p ⊕_) e)
  split (item s n p (inj₂ b) ∷ r) with split r
  ... | as , bs , m , e =
    as , item s n p b ∷ bs , trans (swap′ (mass as) s (mass bs)) (cong (s +_) m)
    , trans (swap ⟦ as ⟧ (s ⊙ p) ⟦ bs ⟧) (cong (s ⊙ p ⊕_) e)
    where
    swap′ : ∀ a s b → a + (s + b) ≡ s + (a + b)
    swap′ = solve-∀

  -- Theorem. conv (A ∪ B) splits into a combination of A and one of B.
  union-split : ∀ {A B x} → Conv (λ p → A p ⊎ B p) x →
    Σ (List (Item A)) λ as → Σ (List (Item B)) λ bs → mass as + mass bs ≡ 1ℚ × ⟦ as ⟧ ⊕ ⟦ bs ⟧ ≡ x
  union-split (ws , m , e) with split ws
  ... | as , bs , m′ , e′ = as , bs , trans m′ m , trans e′ e

  -- Theorem. Conversely, such a pair of combinations lies in conv (A ∪ B).
  union-join : ∀ {A B} (as : List (Item A)) (bs : List (Item B)) → mass as + mass bs ≡ 1ℚ →
    Conv (λ p → A p ⊎ B p) (⟦ as ⟧ ⊕ ⟦ bs ⟧)
  union-join {A} {B} as bs m =
    map (mapItem {A} {λ p → A p ⊎ B p} inj₁) as ++ map (mapItem {B} {λ p → A p ⊎ B p} inj₂) bs
    , trans (mass++ (map (mapItem {A} {λ p → A p ⊎ B p} inj₁) as) (map (mapItem {B} {λ p → A p ⊎ B p} inj₂) bs)) (trans (cong₂ _+_ (mass-map {A} {λ p → A p ⊎ B p} inj₁ as) (mass-map {B} {λ p → A p ⊎ B p} inj₂ bs)) m)
    , trans (⟦++⟧ (map (mapItem {A} {λ p → A p ⊎ B p} inj₁) as) (map (mapItem {B} {λ p → A p ⊎ B p} inj₂) bs)) (cong₂ _⊕_ (⟦map⟧ {A} {λ p → A p ⊎ B p} inj₁ as) (⟦map⟧ {B} {λ p → A p ⊎ B p} inj₂ bs))
