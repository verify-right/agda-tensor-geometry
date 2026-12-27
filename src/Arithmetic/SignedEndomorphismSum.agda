{-# OPTIONS --safe --without-K #-}

-- Signed sums of group endomorphisms and the Garnir vanishing principle.
--
-- A signed endomorphism of an abelian group M is an additive map f : M → M with a sign
-- (Bool, true = −1).  Permutation actions on a Specht module are of this form.
-- The signed sum of a list gs at v is  Σ_{g ∈ gs} sgn g · g v.
--
-- Garnir principle.  Let H be a list of signed endomorphisms that act on v by their sign
-- (h v = sgn h · v), and R a list of "transversal" elements.  If the signed sum over the
-- products r∘h (r ∈ R, h ∈ H) vanishes at v, then |H| · Σ_{r∈R} sgn r · r v = 0.
--
-- For the symmetric group, H = S_A × S_B ⊆ C_t, R = a transversal of H in S_{A∪B}, and
-- the product list enumerates S_{A∪B}.  The product sum N v vanishes at v = e_t because
-- two points of A∪B lie in one row of every c t (pigeonhole), so a transposition fixes
-- the tabloid {c t} and N{c t} = 0.  Over a torsion-free module this gives G e_t = 0.
-- References: James, LNM 682, §7–8 (Garnir relations); Fulton, Young Tableaux, §7.4.

module Arithmetic.SignedEndomorphismSum where

open import Level using (_⊔_)
open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
import Algebra.Properties.Group as GroupProps
import Algebra.Properties.AbelianGroup as AbGroupProps

module Signed {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open AbGroupProps V using (⁻¹-∙-comm)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- sign action: sg false x = x, sg true x = −x
  sg : Bool → M → M
  sg false x = x
  sg true  x = x ⁻¹

  sg-cong : ∀ b {x y} → x ≈ y → sg b x ≈ sg b y
  sg-cong false p = p
  sg-cong true  p = ⁻¹-cong p

  sg-sg : ∀ b x → sg b (sg b x) ≈ x
  sg-sg false x = refl
  sg-sg true  x = ⁻¹-involutive x

  -- sg (a xor b) = sg a ∘ sg b
  sg-xor : ∀ a b x → sg (a xor b) x ≈ sg a (sg b x)
  sg-xor false b x = refl
  sg-xor true false x = refl
  sg-xor true true x = sym (⁻¹-involutive x)

  sg-∙ : ∀ b x y → sg b (x ∙ y) ≈ sg b x ∙ sg b y
  sg-∙ false x y = refl
  sg-∙ true  x y = sym (⁻¹-∙-comm x y)

  sg-ε : ∀ b → sg b ε ≈ ε
  sg-ε false = refl
  sg-ε true  = ε⁻¹≈ε

  -- n-fold multiple
  rep : ℕ → M → M
  rep zero    x = ε
  rep (suc n) x = x ∙ rep n x

  rep-ε : ∀ n → rep n ε ≈ ε
  rep-ε zero    = refl
  rep-ε (suc n) = trans (∙-cong refl (rep-ε n)) (identityˡ ε)

  rep-∙ : ∀ n x y → rep n (x ∙ y) ≈ rep n x ∙ rep n y
  rep-∙ zero x y = sym (identityˡ ε)
  rep-∙ (suc n) x y = begin
    (x ∙ y) ∙ rep n (x ∙ y)           ≈⟨ ∙-cong refl (rep-∙ n x y) ⟩
    (x ∙ y) ∙ (rep n x ∙ rep n y)     ≈⟨ assoc x y (rep n x ∙ rep n y) ⟩
    x ∙ (y ∙ (rep n x ∙ rep n y))     ≈⟨ ∙-cong refl (sym (assoc y (rep n x) (rep n y))) ⟩
    x ∙ ((y ∙ rep n x) ∙ rep n y)     ≈⟨ ∙-cong refl (∙-cong (comm y (rep n x)) refl) ⟩
    x ∙ ((rep n x ∙ y) ∙ rep n y)     ≈⟨ ∙-cong refl (assoc (rep n x) y (rep n y)) ⟩
    x ∙ (rep n x ∙ (y ∙ rep n y))     ≈⟨ sym (assoc x (rep n x) (y ∙ rep n y)) ⟩
    (x ∙ rep n x) ∙ (y ∙ rep n y)     ∎

  -- additive signed endomorphisms
  record SEnd : Set (c ⊔ ℓ) where
    field
      fun      : M → M
      fun-cong : ∀ {x y} → x ≈ y → fun x ≈ fun y
      fun-∙    : ∀ x y → fun (x ∙ y) ≈ fun x ∙ fun y
      fun-ε    : fun ε ≈ ε
      sgn      : Bool
  open SEnd

  infixr 9 _∘_
  _∘_ : SEnd → SEnd → SEnd
  fun      (g ∘ h) x = fun g (fun h x)
  fun-cong (g ∘ h) p = fun-cong g (fun-cong h p)
  fun-∙    (g ∘ h) x y = trans (fun-cong g (fun-∙ h x y)) (fun-∙ g _ _)
  fun-ε    (g ∘ h) = trans (fun-cong g (fun-ε h)) (fun-ε g)
  sgn      (g ∘ h) = sgn g xor sgn h

  fun-sg : ∀ g b x → fun g (sg b x) ≈ sg b (fun g x)
  fun-sg g false x = refl
  fun-sg g true  x = inverseʳ-unique (fun g x) (fun g (x ⁻¹)) (begin
    fun g x ∙ fun g (x ⁻¹) ≈⟨ sym (fun-∙ g x (x ⁻¹)) ⟩
    fun g (x ∙ x ⁻¹)       ≈⟨ fun-cong g (inverseʳ x) ⟩
    fun g ε                ≈⟨ fun-ε g ⟩
    ε                      ∎)

  -- the signed term sgn g · g v and the signed sum over a list
  term : SEnd → M → M
  term g v = sg (sgn g) (fun g v)

  signed-sum : List SEnd → M → M
  signed-sum []       v = ε
  signed-sum (g ∷ gs) v = term g v ∙ signed-sum gs v

  signed-sum-++ : ∀ xs ys v → signed-sum (xs ++ ys) v ≈ signed-sum xs v ∙ signed-sum ys v
  signed-sum-++ [] ys v = sym (identityˡ _)
  signed-sum-++ (x ∷ xs) ys v = begin
    term x v ∙ signed-sum (xs ++ ys) v                 ≈⟨ ∙-cong refl (signed-sum-++ xs ys v) ⟩
    term x v ∙ (signed-sum xs v ∙ signed-sum ys v)     ≈⟨ sym (assoc _ _ _) ⟩
    (term x v ∙ signed-sum xs v) ∙ signed-sum ys v     ∎

  -- an element acting by its sign
  Acts-by-sign : SEnd → M → Set ℓ
  Acts-by-sign h v = fun h v ≈ sg (sgn h) v

  -- r ∘ h contributes the same term as r
  term-∘ : ∀ r h v → Acts-by-sign h v → term (r ∘ h) v ≈ term r v
  term-∘ r h v a = begin
    sg (sgn r xor sgn h) (fun r (fun h v))          ≈⟨ sg-xor (sgn r) (sgn h) _ ⟩
    sg (sgn r) (sg (sgn h) (fun r (fun h v)))       ≈⟨ sg-cong (sgn r) (sg-cong (sgn h) (fun-cong r a)) ⟩
    sg (sgn r) (sg (sgn h) (fun r (sg (sgn h) v)))  ≈⟨ sg-cong (sgn r) (sg-cong (sgn h) (fun-sg r (sgn h) v)) ⟩
    sg (sgn r) (sg (sgn h) (sg (sgn h) (fun r v)))  ≈⟨ sg-cong (sgn r) (sg-sg (sgn h) _) ⟩
    sg (sgn r) (fun r v)                            ∎

  sum-coset : ∀ r H v → All (λ h → Acts-by-sign h v) H →
              signed-sum (map (r ∘_) H) v ≈ rep (length H) (term r v)
  sum-coset r []       v []       = refl
  sum-coset r (h ∷ H) v (a ∷ as) = ∙-cong (term-∘ r h v a) (sum-coset r H v as)

  -- the product list R ⋆ H = [ r ∘ h | r ∈ R, h ∈ H ]
  _⋆_ : List SEnd → List SEnd → List SEnd
  R ⋆ H = concatMap (λ r → map (r ∘_) H) R

  sum-⋆ : ∀ R H v → All (λ h → Acts-by-sign h v) H →
          signed-sum (R ⋆ H) v ≈ rep (length H) (signed-sum R v)
  sum-⋆ []      H v as = sym (rep-ε (length H))
  sum-⋆ (r ∷ R) H v as = begin
    signed-sum (map (r ∘_) H ++ (R ⋆ H)) v
      ≈⟨ signed-sum-++ (map (r ∘_) H) (R ⋆ H) v ⟩
    signed-sum (map (r ∘_) H) v ∙ signed-sum (R ⋆ H) v
      ≈⟨ ∙-cong (sum-coset r H v as) (sum-⋆ R H v as) ⟩
    rep (length H) (term r v) ∙ rep (length H) (signed-sum R v)
      ≈⟨ sym (rep-∙ (length H) _ _) ⟩
    rep (length H) (term r v ∙ signed-sum R v)  ∎

  -- Garnir vanishing principle
  garnir-vanishing : ∀ R H v → All (λ h → Acts-by-sign h v) H →
                     signed-sum (R ⋆ H) v ≈ ε →
                     rep (length H) (signed-sum R v) ≈ ε
  garnir-vanishing R H v as z = trans (sym (sum-⋆ R H v as)) z
