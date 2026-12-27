{-# OPTIONS --safe --without-K #-}

-- Triangularity of the polytabloid in the tabloid basis (James, LNM 682, Lemma 8.3).
--
-- The permutation module M^λ has the tabloids as a ℤ-basis, so a vector of M^λ is a
-- function Tabloid ℓ n → ℤ (its coordinates).  The polytabloid of a tableau t with entry
-- positions `pos` has the coordinate
--
--     coef ρ = Σ_{σ ∈ C_t, {σ t} = ρ} sgn σ,                                (ρ a tabloid)
--
-- where C_t = `ColumnGroup pos` and {σ t} = `rowIn pos σ`.  Results, for a column-standard t:
--   * `coef-leading` : coef {t} = 1;
--   * `coef-below`   : coef ρ ≠ 0 implies ρ = {t} or ρ ◁ {t}.
-- Hence e_t = {t} + (tabloids strictly below {t} in dominance).
--
-- This model is faithful.  The function space Fin n → V of `Arithmetic.PolytabloidVector`
-- is not: it has dimension n·ℓ, so for λ = (2,2) the polytabloid vanishes there, and the
-- tabloid vectors of `PolytabloidVector.b` are not independent.
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682
-- (1978), Lemma 8.3 and Theorem 8.4.

module Arithmetic.PolytabloidTriangular where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?; ¬∀⇒∃¬) renaming (_≟_ to _≟F_)
open import Data.Integer.Base using (ℤ; _+_; +_; -[1+_])
open import Data.Integer.Properties using (+-identityˡ; +-identityʳ)
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Membership.Setoid as Membership
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Unary.AllPairs as AP
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Inverse)
import Data.Fin.Permutation as FP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (map′; _×?_)
import Data.Bool.Properties as BoolP

open import Arithmetic.TabloidDominance
open import Arithmetic.TabloidDominanceGeneral using (key-lemma-general)
open import Arithmetic.SignedPermutationAction using (SPerm; idₚ)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid)
open _≈ₛ_
open import Arithmetic.PermutationSign using (sgnB-cong; sgnB-id)
open import Arithmetic.GarnirTableau using (rowOf; colOf; rowIn; src; src-inj)
open import Arithmetic.ColumnGroup
  using (ColumnGroup; ColumnGroup-∈; id-∈-ColumnGroup; ColumnGroup-unique; Cok)

------------------------------------------------------------------------
-- Pointwise equality of tabloids, and integer sums

infix 4 _≈T_
_≈T_ : ∀ {ℓ n} → Tabloid ℓ n → Tabloid ℓ n → Set
s ≈T t = ∀ x → s x ≡ t x

_≈T?_ : ∀ {ℓ n} (s t : Tabloid ℓ n) → Dec (s ≈T t)
s ≈T? t = all? (λ x → s x ≟F t x)

sgnZ : Bool → ℤ
sgnZ false = + 1
sgnZ true  = -[1+ 0 ]

pick : ∀ {P : Set} → Dec P → ℤ → ℤ
pick (yes _) a = a
pick (no _)  a = + 0

sumZ : List ℤ → ℤ
sumZ []      = + 0
sumZ (a ∷ l) = a + sumZ l

------------------------------------------------------------------------

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) where
  private
    S = SPermSetoid n
    open Membership S using (_∈_)
    C = ColumnGroup ℕP._≟_ pos
    idP : SPerm (Fin n)
    idP = idₚ

  -- the coordinate of the tabloid ρ in e_t
  term : Tabloid ℓ n → SPerm (Fin n) → ℤ
  term ρ σ = pick (rowIn pos σ ≈T? ρ) (sgnZ (sign σ))

  coef : Tabloid ℓ n → ℤ
  coef ρ = sumZ (map (term ρ) C)

  private
    -- a nonzero sum has a term whose tabloid is ρ
    nonzero-∃ : ∀ ρ L → sumZ (map (term ρ) L) ≢ + 0 →
      ∃ λ σ → σ ∈ L × rowIn pos σ ≈T ρ
    nonzero-∃ ρ [] h = ⊥-elim (h refl)
    nonzero-∃ ρ (σ ∷ L) h = go (rowIn pos σ ≈T? ρ) h
      where
      go : (d : Dec (rowIn pos σ ≈T ρ)) → pick d (sgnZ (sign σ)) + sumZ (map (term ρ) L) ≢ + 0 →
           ∃ λ τ → τ ∈ (σ ∷ L) × rowIn pos τ ≈T ρ
      go (yes p) _ = σ , here (Setoid.refl S) , p
        where open import Relation.Binary.Bundles using (Setoid)
      go (no ¬p) h′ with nonzero-∃ ρ L (λ s → h′ (trans (+-identityˡ _) s))
      ... | τ , m , p = τ , there m , p

    -- decide σ ≈ id
    dec-id : ∀ σ → Dec (σ ≈ₛ idP)
    dec-id σ = map′ to-≈ from-≈
      (all? {n} {P = λ x → Inverse.to (π σ) x ≡ x} (λ x → Inverse.to (π σ) x ≟F x) ×? (sign σ BoolP.≟ false))
      where
      to-≈ : ((∀ x → Inverse.to (π σ) x ≡ x) × sign σ ≡ false) → σ ≈ₛ idP
      to-≈ (f , s) = mk≈ f s
      from-≈ : σ ≈ₛ idP → (∀ x → Inverse.to (π σ) x ≡ x) × sign σ ≡ false
      from-≈ e = fun≈ e , sign≈ e

    -- σ ≈ id moves nothing
    ≈id-src : ∀ σ → σ ≈ₛ idP → ∀ x → src pos σ x ≡ x
    ≈id-src σ e x = trans (cong (Inverse.from (π σ)) (sym (fun≈ e x))) (FP.inverseˡ (π σ))

    -- a member of the column group other than the identity moves some entry
    moved : ∀ σ → Cok ℕP._≟_ pos σ → ¬ (σ ≈ₛ idP) → ∃ λ x → src pos σ x ≢ x
    moved σ (h , _) ¬e = ¬∀⇒∃¬ n (λ x → src pos σ x ≡ x) (λ x → src pos σ x ≟F x) not-all
      where
      not-all : ¬ (∀ x → src pos σ x ≡ x)
      not-all all = ¬e (mk≈ fixes signs)
        where
        fixes : ∀ x → Inverse.to (π σ) x ≡ Inverse.to (π idP) x
        fixes x = trans (sym (all (Inverse.to (π σ) x))) (FP.inverseˡ (π σ))
        signs : sign σ ≡ sign idP
        signs = trans h (trans (sgnB-cong fixes) (sgnB-id n))

  module _ (cs : ColumnStandard (rowOf pos) (colOf pos)) where

    -- Lemma 8.3: a non-identity column-group element gives a tabloid strictly below {t}
    below : ∀ σ → σ ∈ C → ¬ (σ ≈ₛ idP) → rowIn pos σ ◁ rowOf pos
    below σ m ¬e = key-lemma-general (rowOf pos) (colOf pos) cs (src pos σ)
      (λ x y → src-inj pos σ) (proj₂ ck) (moved σ ck ¬e)
      where
      ck = ColumnGroup-∈ ℕP._≟_ pos m

    coef-below : ∀ ρ → coef ρ ≢ + 0 → ρ ≈T rowOf pos ⊎ ρ ◁ rowOf pos
    coef-below ρ h with nonzero-∃ ρ C h
    ... | σ , m , p with dec-id σ
    ...   | yes e = inj₁ (λ x → trans (sym (p x)) (cong (rowOf pos) (≈id-src σ e x)))
    ...   | no ¬e = inj₂ (◁-cong p (λ x → refl) (below σ m ¬e))

    -- a term at ρ = {t} vanishes unless σ ≈ id
    term-other : ∀ σ → σ ∈ C → ¬ (σ ≈ₛ idP) → term (rowOf pos) σ ≡ + 0
    term-other σ m ¬e = go (rowIn pos σ ≈T? rowOf pos)
      where
      go : (d : Dec (rowIn pos σ ≈T rowOf pos)) → pick d (sgnZ (sign σ)) ≡ + 0
      go (yes p) = ⊥-elim (◁-irrefl (◁-cong p (λ x → refl) (below σ m ¬e)))
      go (no _)  = refl

  private
    term-id : ∀ σ → σ ≈ₛ idP → term (rowOf pos) σ ≡ + 1
    term-id σ e = go (rowIn pos σ ≈T? rowOf pos)
      where
      go : (d : Dec (rowIn pos σ ≈T rowOf pos)) → pick d (sgnZ (sign σ)) ≡ + 1
      go (yes _) = trans (cong sgnZ (sign≈ e)) refl
      go (no ¬p) = ⊥-elim (¬p (λ x → cong (rowOf pos) (≈id-src σ e x)))

    any-all-⊥ : ∀ {σ : SPerm (Fin n)} {L} → Any (σ ≈ₛ_) L → All (λ τ → ¬ (σ ≈ₛ τ)) L → ⊥
    any-all-⊥ (here p) (q ∷ _) = q p
    any-all-⊥ (there a) (_ ∷ qs) = any-all-⊥ a qs

    open import Relation.Binary.Bundles using (Setoid)
    module SS = Setoid S

    -- sum over a duplicate-free list containing the identity
    sum-id : ∀ ρ L → UniqueS.Unique S L → idP ∈ L →
      (∀ σ → σ ∈ L → ¬ (σ ≈ₛ idP) → term ρ σ ≡ + 0) →
      (∀ σ → σ ≈ₛ idP → term ρ σ ≡ + 1) → sumZ (map (term ρ) L) ≡ + 1
    sum-id ρ [] _ () _ _
    sum-id ρ (σ ∷ L) (σ∉ AP.∷ uL) (here e) z o =
      trans (cong₂+ (o σ (SS.sym e)) (rest L σ∉ (λ τ mτ → z τ (there mτ)) (SS.sym e))) refl
      where
      cong₂+ : ∀ {a a′ b b′ : ℤ} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
      cong₂+ refl refl = refl
      rest : ∀ L′ → All (λ τ → ¬ (σ ≈ₛ τ)) L′ →
             (∀ τ → τ ∈ L′ → ¬ (τ ≈ₛ idP) → term ρ τ ≡ + 0) → σ ≈ₛ idP →
             sumZ (map (term ρ) L′) ≡ + 0
      rest [] _ _ _ = refl
      rest (τ ∷ L′) (q ∷ qs) z′ σid =
        trans (cong₂+ (z′ τ (here SS.refl) (λ τid → q (SS.trans σid (SS.sym τid))))
                      (rest L′ qs (λ τ′ mτ → z′ τ′ (there mτ)) σid))
              refl
    sum-id ρ (σ ∷ L) (σ∉ AP.∷ uL) (there m) z o =
      trans (cong₂+ (z σ (here SS.refl) ¬σid) (sum-id ρ L uL m
               (λ τ mτ → z τ (there mτ)) o))
            refl
      where
      cong₂+ : ∀ {a a′ b b′ : ℤ} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
      cong₂+ refl refl = refl
      ¬σid : ¬ (σ ≈ₛ idP)
      ¬σid σid = any-all-⊥ m (All.map (λ q i≈τ → q (SS.trans σid i≈τ)) σ∉)

  -- the coefficient of {t} in e_t is 1 (only the identity gives the tabloid {t})
  coef-leading : ColumnStandard (rowOf pos) (colOf pos) → coef (rowOf pos) ≡ + 1
  coef-leading cs =
    sum-id (rowOf pos) C (ColumnGroup-unique ℕP._≟_ pos) (id-∈-ColumnGroup ℕP._≟_ pos)
      (term-other cs) term-id
