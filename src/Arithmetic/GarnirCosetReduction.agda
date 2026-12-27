{-# OPTIONS --safe --without-K #-}

-- The `coset` hypothesis of the Garnir vanishing, reduced to list combinatorics in S_m.
--
-- Garnir vanishing (Arithmetic.GarnirSubset) needs lists R, H of permutations of Fin n with
--     R ⋆ H  ↭  Ps = extended images of allSPerms m,      R ⋆ H = [ r ∘ h | r ∈ R, h ∈ H ].
-- Take R = extend R₀ and H = extend H₀ for lists R₀, H₀ of permutations of Fin m.  Since
-- extend and actS are homomorphisms up to ≈, R ⋆ H is pointwise equal to the image of the
-- product list R₀ ∘ H₀ in S_m, and unique lists with the same members are permutations
-- (Arithmetic.UniqueListPermutation.bag⇒↭).  So `coset` holds as soon as
--   (1) the products r ∘ h are pairwise distinct (R₀ is a transversal of H₀ cosets, H₀ a set), and
--   (2) the products are exactly the honest permutations listed in allSPerms m.
-- Condition (2) is "R₀ H₀ = S_m"; condition (1) is "r h = r' h' implies r = r', h = h'".  For a
-- Young subgroup H₀ = S_a × S_b ⊆ S_{a+b} and R₀ the shuffles, both are the unique-factorisation
-- statement S_{a+b} ≅ Sh(a,b) × S_a × S_b (Sagan, The Symmetric Group, 2nd ed., §1.1 and §2.9).
-- That statement is not proved here.

module Arithmetic.GarnirCosetReduction where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; concatMap; _++_)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Membership.Setoid as Membership
open import Data.Nat.Base using (ℕ)
import Relation.Binary.PropositionalEquality as Eq
open import Data.List.Properties using (map-++)
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_; SPermSetoid; allSPerms; allSPerms-unique)
open import Arithmetic.SignedPermutationExtend using (Emb; extend; extend-∘)
open import Arithmetic.GarnirAssemblySetoid using (actS-∘-≈ₑ; actS-cong)
open import Arithmetic.GarnirSubset using (actE; actE-cong)
open import Arithmetic.UniqueListPermutation using (bag⇒↭)

module _ {c ℓ} {m n : ℕ} (V : AbelianGroup c ℓ) (E : Emb m n) where
  private
    X = Fin n
    W = PW-Ab.abelianGroup X V
    S = SPermSetoid m
  open Signed W using (_⋆_; _∘_)

  -- the product list R₀ ∘ H₀ in S_m
  _⋆ₚ_ : List (SPerm (Fin m)) → List (SPerm (Fin m)) → List (SPerm (Fin m))
  R₀ ⋆ₚ H₀ = concatMap (λ r → map (r ∘ₚ_) H₀) R₀

  private
    inner : ∀ r H₀ → PW.Pointwise (_≈ₑ_ W)
      (map (actS X V (extend E r) ∘_) (map ((λ p → actS X V (extend E p))) H₀))
      (map (actE V E) (map (r ∘ₚ_) H₀))
    inner r []       = PW.[]
    inner r (h ∷ H₀) =
      ≈ₑ-trans W (≈ₑ-sym W (actS-∘-≈ₑ V (extend E r) (extend E h)))
                 (≈ₑ-sym W (actS-cong V (extend-∘ E r h)))
        PW.∷ inner r H₀

    ⋆-≋ : ∀ R₀ H₀ → PW.Pointwise (_≈ₑ_ W)
      (map ((λ p → actS X V (extend E p))) R₀ ⋆ map ((λ p → actS X V (extend E p))) H₀)
      (map (actE V E) (R₀ ⋆ₚ H₀))
    ⋆-≋ []       H₀ = PW.[]
    ⋆-≋ (r ∷ R₀) H₀ =
      Eq.subst (PW.Pointwise (_≈ₑ_ W) _) (Eq.sym (map-++ (actE V E) (map (r ∘ₚ_) H₀) (R₀ ⋆ₚ H₀)))
        (PW.++⁺ (inner r H₀) (⋆-≋ R₀ H₀))

  coset-from-bag : ∀ (R₀ H₀ : List (SPerm (Fin m))) →
    UniqueS.Unique S (R₀ ⋆ₚ H₀) →
    (∀ {z} → Membership._∈_ S z (R₀ ⋆ₚ H₀) → Membership._∈_ S z (allSPerms m)) →
    (∀ {z} → Membership._∈_ S z (allSPerms m) → Membership._∈_ S z (R₀ ⋆ₚ H₀)) →
    _↭ₑ_ W (map ((λ p → actS X V (extend E p))) R₀ ⋆ map ((λ p → actS X V (extend E p))) H₀)
           (map (actE V E) (allSPerms m))
  coset-from-bag R₀ H₀ u into onto =
    Perm.trans (Perm.refl (⋆-≋ R₀ H₀))
      (PermP.map⁺ S (SEndSetoid W) (actE-cong V E)
        (bag⇒↭ S u (allSPerms-unique m) into onto))
