{-# OPTIONS --safe --without-K #-}

-- Garnir vanishing for A ∪ B ⊊ Fin n.
--
-- Let ι : Fin m ↪ Fin n (Arithmetic.SignedPermutationExtend) enumerate the subset X of
-- entries that the Garnir set A ∪ B occupies, and let Ps = {extend ρ : ρ ∈ S_m} be the
-- permutations of Fin n fixing every entry outside X.  The map act ∘ extend is a ≈ₑ-homomorphic
-- image of `allSPerms m`, so `allSPerms-saturatedₑ` transfers (`allSPerms-saturated-extended`):
-- for the transposition τ = (ι a  ι b) of two X-entries, Ps ↭ₑ Q ∪τ τ.  The remaining
-- hypotheses are as in Arithmetic.GarnirAssemblySetoid.
-- Reference: James, LNM 682, §7–8 (Garnir relations, Young subgroup S_X).

module Arithmetic.GarnirSubset where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; length; concatMap)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Arithmetic.SignedPermutationSubgroup using (left-translation-↭)
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (∃; _×_; _,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong)
open import Data.Bool.Base using (_xor_)
open import Arithmetic.SignedPermutationList using (mk≈)
open import Function.Bundles using (Inverse)
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
open import Data.Fin.Base using (Fin)

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedTranspositionCancellation using (_∪τ_)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; SPermSetoid; allSPerms; allSPerms-saturated)
open import Arithmetic.SignedPermutationExtend
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.GarnirAssemblySetoid
open import Arithmetic.SignedRepresentation using (module Representation; Representation)
import Relation.Binary.Bundles as B

-- right congruence of ∘ₚ for ≈ₛ
∘ₚ-congʳ : ∀ {k} (r : SPerm (Fin k)) {p q} → p ≈ₛ q → (r ∘ₚ p) ≈ₛ (r ∘ₚ q)
∘ₚ-congʳ r e = mk≈ (λ x → cong (Inverse.to (SPerm.π r)) (_≈ₛ_.fun≈ e x)) (cong (SPerm.sign r xor_) (_≈ₛ_.sign≈ e))

module _ {c ℓ} {m n : ℕ} (ρ : Representation n c ℓ) (E : Emb m n) where
  open Representation ρ using (W; act; act-cong; act-∘)
  private
    X = Fin n
    S = SPermSetoid m
  open Emb E
  open Signed W using (_⋆_; signed-sum)

  -- the signed endomorphism of an extended permutation of Fin m
  actE : SPerm (Fin m) → Signed.SEnd W
  actE = act ∘ extend E

  actE-cong : ∀ {p q} → p ≈ₛ q → _≈ₑ_ W (actE p) (actE q)
  actE-cong e = act-cong (extend-cong E e)

  -- act (extend (q ∘ τ)) ≈ act (extend q) ∘ act (ι a  ι b)
  pairsE-≋ : ∀ a b (ne : a ≢ b) Q → PW.Pointwise (_≈ₑ_ W)
    (map actE (concatMap (λ q → q ∷ (q ∘ₚ transposition a b ne) ∷ []) Q))
    (_∪τ_ W (map actE Q) (act (transposition (ι a) (ι b) (λ e → ne (ι-inj E e)))))
  pairsE-≋ a b ne []      = PW.[]
  pairsE-≋ a b ne (q ∷ Q) =
    ≈ₑ-refl W PW.∷
    ≈ₑ-trans W (act-cong (B.Setoid.trans (SPermSetoid _) (extend-∘ E q (transposition a b ne))
                                        (∘ₚ-congʳ (extend E q) (extend-transposition E a b ne))))
               (act-∘ (extend E q) (transposition (ι a) (ι b) (λ e → ne (ι-inj E e))))
    PW.∷ pairsE-≋ a b ne Q

  -- b: saturation transfers along actE
  allSPerms-saturated-extended : ∀ a b (ne : a ≢ b) →
    ∃ λ Q → _↭ₑ_ W (map actE (allSPerms m))
                   (_∪τ_ W Q (act (transposition (ι a) (ι b) (λ e → ne (ι-inj E e)))))
  allSPerms-saturated-extended a b ne with allSPerms-saturated a b ne
  ... | Q , p = map actE Q ,
    Perm.trans (PermP.map⁺ S (SEndSetoid W) actE-cong p) (Perm.refl (pairsE-≋ a b ne Q))

  -- c: the vanishing theorem for A ∪ B ⊆ ι(Fin m)
  module _ {Row : Set} {a b : ℕ} (jA : Fin a → Fin m) (jB : Fin b → Fin m)
           (disjointJ : ∀ i k → jA i ≢ jB k)
           (C R H : List (SPerm X)) (v₀ : AbelianGroup.Carrier W) (rowIn : SPerm X → X → Row)
           (mixed-row : All (λ k → ∃ λ i → ∃ λ j → rowIn k (ι (jA i)) ≡ rowIn k (ι (jB j))) C)
           (swap-fixes : ∀ k i j → rowIn k (ι (jA i)) ≡ rowIn k (ι (jB j)) →
                         AbelianGroup._≈_ W
                           (Signed.SEnd.fun (swapE ρ (ι ∘ jA) (ι ∘ jB) (λ i k e → disjointJ i k (ι-inj E e)) i j)
                                            (Signed.SEnd.fun (act k) v₀))
                           (Signed.SEnd.fun (act k) v₀))
           (uC : UniqueS.Unique (SPermSetoid n) C)
           (∘-closed : ∀ {x y} → Any (x ≈ₛ_) C → Any (y ≈ₛ_) C → Any ((x ∘ₚ y) ≈ₛ_) C)
           (inv : ∀ {x} → Any (x ≈ₛ_) C → ∃ λ y → Any (y ≈ₛ_) C × (x ∘ₚ y) ≈ₛ idₚ)
           (H⊆C : All (λ h → Any (h ≈ₛ_) C) H)
           (coset : _↭ₑ_ W (map act R ⋆ map act H) (map actE (allSPerms m)))
           (H-nonempty : ∃ λ k → length H ≡ suc k)
           where

    garnir-data-subset : GarnirDataₛ ρ Row
    garnir-data-subset = record
      { a = a ; b = b ; ιA = ι ∘ jA ; ιB = ι ∘ jB
      ; disjoint = λ i k e → disjointJ i k (ι-inj E e)
      ; C = C ; R = R ; H = H ; v₀ = v₀ ; Ps = map actE (allSPerms m) ; rowIn = rowIn
      ; mixed-row = mixed-row ; swap-fixes = swap-fixes
      ; saturated = λ i j → allSPerms-saturated-extended (jA i) (jB j) (disjointJ i j)
      ; coset = coset
      ; H-closed = AllP.map⁺ (All.map (λ {h} h∈C →
          translate-↭ ρ h C (left-translation-↭ C uC ∘-closed inv h∈C)) H⊆C)
      ; H-nonempty = H-nonempty }

    garnir-vanishing-subset : TorsionFree W →
      AbelianGroup._≈_ W (signed-sum (map act R) (signed-sum (map act C) v₀))
                         (AbelianGroup.ε W)
    garnir-vanishing-subset = garnir-vanishing-abstractₛ ρ garnir-data-subset
