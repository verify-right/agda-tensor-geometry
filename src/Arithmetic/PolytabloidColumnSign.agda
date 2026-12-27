{-# OPTIONS --safe --without-K #-}

-- Column permutations act on polytabloids by their sign.
--
-- Let σ be a permutation of the entries and C a list of column permutations with
-- C·σ = {c σ | c ∈ C} a rearrangement of C (for instance σ ∈ C and C a group).  Then
--     Σ_{c∈C} sgn c · c·(σ·v)  =  sgn σ · Σ_{c∈C} sgn c · c·v          for every vector v.
-- With v = b_t and σ·b_t = b_{σt} this says e_{σt} = sgn σ · e_t: replacing a tableau by a
-- tableau with the same columns, reordered inside the columns, changes the polytabloid by the
-- sign (James, LNM 682, Lemma 8.1 (column-standardisation); Fulton, Young Tableaux, §7.4).
-- Note the translation is on the right: c·(σ·v) = (cσ)·v.  Arithmetic.PolytabloidVector
-- has the left version, σ·e_t = sgn σ · e_t when σC ↭ C.

module Arithmetic.PolytabloidColumnSign where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (_xor_)
import Data.Bool.Properties as BoolP
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Pointwise as PW
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as Eq

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (SPermSetoid)
open import Arithmetic.GarnirAssemblySetoid using (map-act-↭)
open import Arithmetic.GarnirTableau using (rowOf; rowIn)
open import Arithmetic.PolytabloidVector
open import Arithmetic.SignedRepresentation using (module Representation; Representation; module TabloidVectors; TabloidVectors)

-- right translation in a general abelian group:
-- Σ_{g∈G} term (g∘k) v = sgn k · Σ_{g∈G} term g (k v)
module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open Signed V
  open SEnd
  open AbelianGroup V renaming (Carrier to M)
  open import Relation.Binary.Reasoning.Setoid setoid

  term-∘ʳ : ∀ g k v → term (g ∘ k) v ≈ sg (sgn k) (term g (fun k v))
  term-∘ʳ g k v =
    trans (sg-≡ V (BoolP.xor-comm (sgn g) (sgn k)) _) (sg-xor (sgn k) (sgn g) (fun g (fun k v)))

  signed-sum-∘ʳ : ∀ G k v → signed-sum (map (_∘ k) G) v ≈ sg (sgn k) (signed-sum G (fun k v))
  signed-sum-∘ʳ []       k v = sym (sg-ε (sgn k))
  signed-sum-∘ʳ (g ∷ G) k v = begin
    term (g ∘ k) v ∙ signed-sum (map (_∘ k) G) v
      ≈⟨ ∙-cong (term-∘ʳ g k v) (signed-sum-∘ʳ G k v) ⟩
    sg (sgn k) (term g (fun k v)) ∙ sg (sgn k) (signed-sum G (fun k v))
      ≈⟨ sym (sg-∙ (sgn k) _ _) ⟩
    sg (sgn k) (term g (fun k v) ∙ signed-sum G (fun k v)) ∎

  signed-sum-cong-v : ∀ G {v w} → v ≈ w → signed-sum G v ≈ signed-sum G w
  signed-sum-cong-v []       p = refl
  signed-sum-cong-v (g ∷ G) p =
    ∙-cong (sg-cong (sgn g) (fun-cong g p)) (signed-sum-cong-v G p)

  -- if G∘k ↭ G, then Σ_G term g (k v) = sgn k · Σ_G term g v
  acts-by-sign-right : ∀ G k v → _↭ₑ_ V (map (_∘ k) G) G →
    signed-sum G (fun k v) ≈ sg (sgn k) (signed-sum G v)
  acts-by-sign-right G k v p = begin
    signed-sum G (fun k v)
      ≈⟨ sym (sg-sg (sgn k) _) ⟩
    sg (sgn k) (sg (sgn k) (signed-sum G (fun k v)))
      ≈⟨ sg-cong (sgn k) (sym (signed-sum-∘ʳ G k v)) ⟩
    sg (sgn k) (signed-sum (map (_∘ k) G) v)
      ≈⟨ sg-cong (sgn k) (signed-sum-↭ₛ V p v) ⟩
    sg (sgn k) (signed-sum G v) ∎

-- polytabloids in a representation
module _ {c ℓ} {n ℓr : ℕ} (ρ : Representation n c ℓ) where
  open Representation ρ using (W; act; act-cong; act-∘)
  private
    X = Fin n
  open Signed W
  open SEnd

  translateʳ-↭ : ∀ σ C → Perm._↭_ (SPermSetoid n) (map (_∘ₚ σ) C) C →
    _↭ₑ_ W (map (_∘ act σ) (map act C)) (map act C)
  translateʳ-↭ σ C p = Perm.trans (Perm.refl (go C)) (map-act-↭ ρ p)
    where
    go : ∀ D → PW.Pointwise (_≈ₑ_ W) (map (_∘ act σ) (map act D))
                                     (map act (map (_∘ₚ σ) D))
    go []      = PW.[]
    go (d ∷ D) = ≈ₑ-sym W (act-∘ d σ) PW.∷ go D

  -- e_{σt} = sgn σ · e_t for column permutations σ (C∘σ ↭ C), for any vector v
  signed-sum-column-sign : ∀ σ C (v : AbelianGroup.Carrier W) →
    Perm._↭_ (SPermSetoid n) (map (_∘ₚ σ) C) C →
    AbelianGroup._≈_ W (signed-sum (map act C) (fun (act σ) v))
                       (sg (sgn (act σ)) (signed-sum (map act C) v))
  signed-sum-column-sign σ C v p =
    acts-by-sign-right W (map act C) (act σ) v (translateʳ-↭ σ C p)

  -- polytabloid of a tableau obtained from t by a column permutation σ:
  -- pos′ is the position data of σ t, i.e. has the tabloid rowIn pos σ
  polytabloid-column-sign : ∀ {Col : Set} (T : TabloidVectors ρ ℓr)
    (pos pos′ : X → Fin ℓr × Col) σ C →
    (∀ x → rowOf pos′ x ≡ rowIn pos σ x) →
    Perm._↭_ (SPermSetoid n) (map (_∘ₚ σ) C) C →
    AbelianGroup._≈_ W (polytabloid ρ T pos′ C)
                       (sg (sgn (act σ)) (polytabloid ρ T pos C))
  polytabloid-column-sign T pos pos′ σ C rows p =
    AbelianGroup.trans W
      (signed-sum-cong-v W (map act C)
         (AbelianGroup.trans W (vec-cong rows) (AbelianGroup.sym W (act-vec σ (rowOf pos)))))
      (signed-sum-column-sign σ C (b ρ T pos) p)
    where open TabloidVectors T
