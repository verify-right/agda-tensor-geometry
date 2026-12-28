{-# OPTIONS --safe --without-K #-}

-- General Garnir vanishing with the setoid permutation relation.
--
-- Concrete lists of permutations (Arithmetic.SignedPermutationList,
-- Arithmetic.SignedPermutationSubgroup) are permutations only up to `_≈ₛ_`: equal functions
-- and equal signs.  The hypotheses here use ↭ₑ, the permutation relation over `_≈ₑ_`
-- (Arithmetic.SignedSumSetoid).
--
--   * garnir-vanishing-lists : the vanishing theorem for lists of signed endomorphisms of any torsion-free
--     abelian group.  Arithmetic.GarnirAssembly, with propositional ↭, is an instance.
--   * GarnirDataₛ, garnir-vanishing-abstractₛ : G e = Σ_{r∈R} sgn r · r e = 0.
--   * Transfer: act sends ≈ₛ to ≈ₑ, hence ↭ over ≈ₛ to ↭ₑ (`map-act-↭`);
--     `allSPerms-saturatedₑ` is the `saturated` field for A ∪ B = Fin n.
--   * garnir-vanishing-full-Sn: entries Fin n, with the column list C a unique list closed under
--     ∘ and right inverses (a group), H ⊆ C, and R ⋆ H a rearrangement of all of S_n.
-- Parts 2 and 3 hold for every `Representation` of the permutations of Fin n.
-- References: James, LNM 682, §7–8; Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirAssemblySetoid where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; length; concatMap)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
open import Data.List.Properties using (length-map)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Level as Level using (_⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as Eq
import Algebra.Properties.Group as GroupProps

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedTranspositionCancellation using (_∪τ_; cancel-∪τ)
open import Arithmetic.SignedSumPermutation using (column-sum; fun-signed-sum)
open import Arithmetic.SignedSumLinear using (sum-column)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; mk≈; SPermSetoid; allSPerms; allSPerms-saturated)
open import Arithmetic.SignedPermutationSubgroup using (left-translation-↭)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree; garnir-cancel)
open import Arithmetic.SignedRepresentation using (module Representation; Representation)

------------------------------------------------------------------------
-- Part 1: the column sum argument over ↭ₑ

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Data.Bool.Base using (true)

  -- one column element: a transposition fixing w, and P a rearrangement of Q ∪ Qτ
  Pairableₛ : List SEnd → M → Set (c ⊔ ℓ)
  Pairableₛ P w = ∃ λ τ → ∃ λ Q → sgn τ ≡ true × fun τ w ≈ w × _↭ₑ_ V P (_∪τ_ V Q τ)

  N-vanishes-atₛ : ∀ P w → Pairableₛ P w → signed-sum P w ≈ ε
  N-vanishes-atₛ P w (τ , Q , odd , fix , perm) =
    trans (signed-sum-↭ₛ V perm w) (cancel-∪τ V Q τ w odd fix)

  N-vanishes-generalₛ : ∀ C P v₀ → All (λ k → Pairableₛ P (fun k v₀)) C → column-sum V C P v₀ ≈ ε
  N-vanishes-generalₛ []      P v₀ []       = refl
  N-vanishes-generalₛ (k ∷ C) P v₀ (a ∷ as) =
    trans (∙-cong (trans (sg-cong (sgn k) (N-vanishes-atₛ P _ a)) (sg-ε (sgn k)))
                  (N-vanishes-generalₛ C P v₀ as))
          (identityˡ ε)

  acts-by-sign-columnₛ : ∀ k C v₀ → _↭ₑ_ V (map (k ∘_) C) C → Acts-by-sign k (signed-sum C v₀)
  acts-by-sign-columnₛ k C v₀ perm =
    trans (fun-signed-sum V k C v₀) (sg-cong (sgn k) (signed-sum-↭ₛ V perm v₀))

  acts-by-sign-listₛ : ∀ H C v₀ → All (λ k → _↭ₑ_ V (map (k ∘_) C) C) H →
                       All (λ k → Acts-by-sign k (signed-sum C v₀)) H
  acts-by-sign-listₛ []      C v₀ []       = []
  acts-by-sign-listₛ (k ∷ H) C v₀ (p ∷ ps) =
    acts-by-sign-columnₛ k C v₀ p ∷ acts-by-sign-listₛ H C v₀ ps

  -- G e = 0 for e = Σ_{c∈C} sgn c · c v₀: every c v₀ is fixed by an odd τ that pairs the list P,
  -- R ⋆ H is a rearrangement of P, and every k ∈ H rearranges C.
  garnir-vanishing-lists : TorsionFree V → ∀ v₀ {C R H P} →
    All (λ k → Pairableₛ P (fun k v₀)) C → _↭ₑ_ V (R ⋆ H) P →
    All (λ k → _↭ₑ_ V (map (k ∘_) C) C) H → (∃ λ m → length H ≡ suc m) →
    signed-sum R (signed-sum C v₀) ≈ ε
  garnir-vanishing-lists tf v₀ {C} {R} {H} {P} pairs coset closed (m , len) =
    garnir-cancel V tf {R} {H} {signed-sum C v₀} m len
      (garnir-vanishing R H (signed-sum C v₀) (acts-by-sign-listₛ H C v₀ closed)
        (trans (signed-sum-↭ₛ V coset (signed-sum C v₀))
          (trans (sum-column V P C v₀) (N-vanishes-generalₛ C P v₀ pairs))))

------------------------------------------------------------------------
-- Part 2: GarnirDataₛ and the vanishing theorem

module _ {c ℓ} {n : ℕ} (ρ : Representation n c ℓ) where
  open Representation ρ using (W; act; act-cong; act-∘)
  private
    X = Fin n
  open Signed W
  open SEnd

  swapE : ∀ {a b} (ιA : Fin a → X) (ιB : Fin b → X) → (∀ i k → ιA i ≢ ιB k) →
          Fin a → Fin b → SEnd
  swapE ιA ιB dis i k = act (transposition (ιA i) (ιB k) (dis i k))

  record GarnirDataₛ (Row : Set) : Set (c Level.⊔ ℓ) where
    field
      a b      : ℕ
      ιA       : Fin a → X
      ιB       : Fin b → X
      disjoint : ∀ i k → ιA i ≢ ιB k
      C R H    : List (SPerm X)
      v₀       : AbelianGroup.Carrier W
      Ps       : List SEnd
      rowIn    : SPerm X → X → Row
      mixed-row  : All (λ k → ∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) C
      swap-fixes : ∀ k i j → rowIn k (ιA i) ≡ rowIn k (ιB j) →
                   AbelianGroup._≈_ W (fun (swapE ιA ιB disjoint i j) (fun (act k) v₀))
                                      (fun (act k) v₀)
      saturated  : ∀ i j → ∃ λ Q → _↭ₑ_ W Ps (_∪τ_ W Q (swapE ιA ιB disjoint i j))
      coset      : _↭ₑ_ W (map act R ⋆ map act H) Ps
      H-closed   : All (λ k → _↭ₑ_ W (map (k ∘_) (map act C)) (map act C))
                       (map act H)
      H-nonempty : ∃ λ m → length H ≡ suc m

  module _ {Row} (D : GarnirDataₛ Row) where
    open GarnirDataₛ D
    open AbelianGroup W using (_≈_; ε)

    private
      Cs Rs : List SEnd
      Cs = map act C
      Rs = map act R

    eₛ : AbelianGroup.Carrier W
    eₛ = signed-sum Cs v₀

    pair-oneₛ : ∀ k → (∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) →
                Pairableₛ W Ps (fun (act k) v₀)
    pair-oneₛ k (i , j , eq) =
      swapE ιA ιB disjoint i j , proj₁ (saturated i j) ,
      Eq.refl ,
      swap-fixes k i j eq , proj₂ (saturated i j)

    pairableₛ : All (λ k → Pairableₛ W Ps (fun k v₀)) Cs
    pairableₛ = AllP.map⁺ (All.map (λ {k} → pair-oneₛ k) mixed-row)

    garnir-vanishing-abstractₛ : TorsionFree W → signed-sum Rs eₛ ≈ ε
    garnir-vanishing-abstractₛ tf = garnir-vanishing-lists W tf v₀
      {C = Cs} {R = Rs} {H = map act H} {P = Ps} pairableₛ coset H-closed
      (proj₁ H-nonempty , Eq.trans (length-map act H) (proj₂ H-nonempty))

------------------------------------------------------------------------
-- Part 3: transfer from ≈ₛ-lists of signed permutations to ≈ₑ-lists of endomorphisms

module _ {c ℓ} {n : ℕ} (ρ : Representation n c ℓ) where
  open Representation ρ using (W; act; act-cong; act-∘)
  private
    X = Fin n
    S = SPermSetoid n
  open Signed W
  open SEnd
  open SPerm

  map-act-↭ : ∀ {xs ys} → Perm._↭_ S xs ys → _↭ₑ_ W (map act xs) (map act ys)
  map-act-↭ = PermP.map⁺ S (SEndSetoid W) act-cong

  -- left translation: k·(act c) ≈ act (k ∘ c) termwise
  map-∘-≋ : ∀ k C → PW.Pointwise (_≈ₑ_ W) (map (act k ∘_) (map act C))
                                          (map act (map (k ∘ₚ_) C))
  map-∘-≋ k []      = PW.[]
  map-∘-≋ k (c ∷ C) = ≈ₑ-sym W (act-∘ k c) PW.∷ map-∘-≋ k C

  translate-↭ : ∀ k C → Perm._↭_ S (map (k ∘ₚ_) C) C →
                _↭ₑ_ W (map (act k ∘_) (map act C)) (map act C)
  translate-↭ k C p = Perm.trans (Perm.refl (map-∘-≋ k C)) (map-act-↭ p)

  -- act (q ∘ τ) ≈ act q ∘ act τ turns the list of pairs into Q ∪τ
  pairs-≋ : ∀ τ Q → PW.Pointwise (_≈ₑ_ W)
              (map act (concatMap (λ q → q ∷ (q ∘ₚ τ) ∷ []) Q))
              (_∪τ_ W (map act Q) (act τ))
  pairs-≋ τ []      = PW.[]
  pairs-≋ τ (q ∷ Q) = ≈ₑ-refl W PW.∷ act-∘ q τ PW.∷ pairs-≋ τ Q

  -- `saturated` for A ∪ B = Fin n
  allSPerms-saturatedₑ : ∀ i j (ne : i ≢ j) →
    ∃ λ Q → _↭ₑ_ W (map act (allSPerms n))
                    (_∪τ_ W Q (act (transposition i j ne)))
  allSPerms-saturatedₑ i j ne with allSPerms-saturated i j ne
  ... | Q , p = map act Q , Perm.trans (map-act-↭ p) (Perm.refl (pairs-≋ (transposition i j ne) Q))

  -- X = Fin n: the vanishing theorem for the full symmetric group
  module _ {Row : Set} {a b : ℕ} (ιA : Fin a → X) (ιB : Fin b → X) (disjoint : ∀ i k → ιA i ≢ ιB k)
           (C R H : List (SPerm X)) (v₀ : AbelianGroup.Carrier W) (rowIn : SPerm X → X → Row)
           (mixed-row : All (λ k → ∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) C)
           (swap-fixes : ∀ k i j → rowIn k (ιA i) ≡ rowIn k (ιB j) →
                         AbelianGroup._≈_ W (fun (swapE ρ ιA ιB disjoint i j) (fun (act k) v₀))
                                            (fun (act k) v₀))
           -- C is a group: unique, closed under ∘ and right inverses
           (uC : UniqueS.Unique S C)
           (∘-closed : ∀ {x y} → Any (x ≈ₛ_) C → Any (y ≈ₛ_) C → Any ((x ∘ₚ y) ≈ₛ_) C)
           (inv : ∀ {x} → Any (x ≈ₛ_) C → ∃ λ y → Any (y ≈ₛ_) C × (x ∘ₚ y) ≈ₛ idₚ)
           (H⊆C : All (λ h → Any (h ≈ₛ_) C) H)
           (coset : _↭ₑ_ W (map act R ⋆ map act H) (map act (allSPerms n)))
           (H-nonempty : ∃ λ m → length H ≡ suc m)
           where

    garnir-data-full-Sn : GarnirDataₛ ρ Row
    garnir-data-full-Sn = record
      { a = a ; b = b ; ιA = ιA ; ιB = ιB ; disjoint = disjoint ; C = C ; R = R ; H = H
      ; v₀ = v₀ ; Ps = map act (allSPerms n) ; rowIn = rowIn
      ; mixed-row = mixed-row ; swap-fixes = swap-fixes
      ; saturated = λ i j → allSPerms-saturatedₑ (ιA i) (ιB j) (disjoint i j)
      ; coset = coset
      ; H-closed = AllP.map⁺ (All.map (λ {h} h∈C →
          translate-↭ h C (left-translation-↭ C uC ∘-closed inv h∈C)) H⊆C)
      ; H-nonempty = H-nonempty }

    garnir-vanishing-full-Sn : TorsionFree W →
      AbelianGroup._≈_ W (signed-sum (map act R) (signed-sum (map act C) v₀))
                         (AbelianGroup.ε W)
    garnir-vanishing-full-Sn = garnir-vanishing-abstractₛ ρ garnir-data-full-Sn
