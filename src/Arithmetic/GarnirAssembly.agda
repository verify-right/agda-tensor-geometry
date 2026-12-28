{-# OPTIONS --safe --without-K #-}

-- General Garnir vanishing from abstract combinatorial data.
--
-- GarnirData collects what a concrete shape (partition, column j, rows) must supply:
--   * X = Fin n, the entries; v₀ : X → M the tabloid vector of t; C the column group list;
--   * A = ιA (Fin a), B = ιB (Fin b) ⊆ X, injective with disjoint images;
--   * P, the permutations of A ∪ B, and the coset decomposition  R ⋆ H ↭ P  with H ⊆ C;
--   * mixed-row (output of Arithmetic.GarnirPigeonhole.garnir-pigeonhole): for every
--     c ∈ C some A-entry and some B-entry lie in one row of c t;
--   * swap-fixes: then the transposition of those two entries fixes the tabloid vector c v₀;
--   * saturated: P ↭ Q ∪τ τ for every A–B transposition τ (see below).
--
-- Choice for the pairing.  P ↭ Q ∪ Qτ for a suitable Q needs the orbits of right
-- multiplication by τ on the list P to be split into pairs; without a decidable equality on
-- S_X this cannot be derived from "P ↭ map (_∘τ) P" alone.  We take the pairing as the
-- definition of τ-saturated.  A concrete shape discharges it from the coset list of
-- S_{A∪B} (stage 2); no enumeration of S_X is needed in this module.
--
-- Result: garnir-vanishing-abstract, G e = Σ_{r∈R} sgn r · r e = 0 for
-- e = Σ_{c∈C} sgn c · c v₀, over a torsion-free group.  It is the instance of
-- Arithmetic.GarnirAssemblySetoid.garnir-vanishing-lists for propositional permutations.
-- References: James, LNM 682, §7–8; Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirAssembly where

open import Algebra.Bundles using (AbelianGroup)
open import Level as Level using ()
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Relation.Binary.Permutation.Propositional as P
open P using (_↭_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as Eq
import Data.List.Relation.Unary.All as All
open import Data.List.Properties using (length-map)
import Algebra.Construct.Pointwise as PW
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedTranspositionCancellation using (_∪τ_)
open import Arithmetic.SignedSumSetoid using (SEndSetoid; _↭ₑ_)
open import Arithmetic.GarnirAssemblySetoid using (Pairableₛ; garnir-vanishing-lists)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)

module _ {c ℓ} {n : ℕ} (V : AbelianGroup c ℓ) where
  -- torsion-freeness of V gives that of X-indexed vectors, pointwise
  tf-pointwise : TorsionFree V → TorsionFree (PW.abelianGroup (Fin n) V)
  tf-pointwise tf m f z x = tf m (f x) (AbelianGroup.trans V (sym-rep (suc m) f x) (z x))
    where
    module SV = Signed V
    module SW = Signed (PW.abelianGroup (Fin n) V)
    sym-rep : ∀ k (f : Fin n → AbelianGroup.Carrier V) (x : Fin n) → AbelianGroup._≈_ V (SV.rep k (f x)) (SW.rep k f x)
    sym-rep zero    f x = AbelianGroup.refl V
    sym-rep (suc k) f x = AbelianGroup.∙-cong V (AbelianGroup.refl V) (sym-rep k f x)
  private
    X = Fin n
    W = PW.abelianGroup X V
  open Signed W
  open SEnd

  -- the transposition of the A-entry i and the B-entry j, as a signed endomorphism
  swapE : ∀ {a b} (ιA : Fin a → X) (ιB : Fin b → X) → (∀ i k → ιA i ≢ ιB k) →
          Fin a → Fin b → SEnd
  swapE ιA ιB dis i k = actS X V (transposition (ιA i) (ιB k) (dis i k))

  record GarnirData (Row : Set) : Set (c Level.⊔ ℓ) where
    field
      a b      : ℕ
      ιA       : Fin a → X
      ιB       : Fin b → X
      disjoint : ∀ i k → ιA i ≢ ιB k
      C R H    : List (SPerm X)
      v₀       : X → AbelianGroup.Carrier V
      Ps       : List SEnd
      -- row of an entry in the tableau c t
      rowIn    : SPerm X → X → Row
      mixed-row  : All (λ k → ∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) C
      swap-fixes : ∀ k i j → rowIn k (ιA i) ≡ rowIn k (ιB j) →
                   AbelianGroup._≈_ W (fun (swapE ιA ιB disjoint i j) (fun (actS X V k) v₀))
                                      (fun (actS X V k) v₀)
      saturated  : ∀ i j → ∃ λ Q → Ps ↭ (_∪τ_ W Q (swapE ιA ιB disjoint i j))
      coset      : (map (actS X V) R ⋆ map (actS X V) H) ↭ Ps
      H-closed   : All (λ k → map (k ∘_) (map (actS X V) C) ↭ map (actS X V) C) (map (actS X V) H)
      H-nonempty : ∃ λ m → length H ≡ suc m

  module _ {Row} (D : GarnirData Row) where
    open GarnirData D
    open AbelianGroup W using (_≈_; ε)

    private
      Cs Rs : List SEnd
      Cs = map (actS X V) C
      Rs = map (actS X V) R

    -- e_t = Σ_{c∈C} sgn c · c v₀
    e : X → AbelianGroup.Carrier V
    e = signed-sum Cs v₀

    -- a propositional permutation is one up to ≈ₑ
    ↭⇒↭ₑ : ∀ {xs ys} → xs ↭ ys → _↭ₑ_ W xs ys
    ↭⇒↭ₑ = P.↭⇒↭ₛ′ (Setoid.isEquivalence (SEndSetoid W))

    -- every c v₀ is pairable
    pair-one : ∀ k → (∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) →
               Pairableₛ W Ps (fun (actS X V k) v₀)
    pair-one k (i , j , eq) =
      swapE ιA ιB disjoint i j , proj₁ (saturated i j) ,
      actS-transposition-odd V (ιA i) (ιB j) (disjoint i j) ,
      swap-fixes k i j eq , ↭⇒↭ₑ (proj₂ (saturated i j))

    -- G e = 0 over a torsion-free group
    garnir-vanishing-abstract : TorsionFree W → signed-sum Rs e ≈ ε
    garnir-vanishing-abstract tf = garnir-vanishing-lists W tf v₀
      {C = Cs} {R = Rs} {H = map (actS X V) H} {P = Ps}
      (AllP.map⁺ (All.map (λ {k} → pair-one k) mixed-row)) (↭⇒↭ₑ coset) (All.map ↭⇒↭ₑ H-closed)
      (proj₁ H-nonempty , Eq.trans (length-map (actS X V) H) (proj₂ H-nonempty))
