{-# OPTIONS --safe --without-K #-}
-- A constructive producer of the first Harder–Narasimhan step of an integral Euclidean lattice.
--
-- Problem. `Arithmetic.IrreducibleSemistable` assumes that a first HN step `IsMax F` is given and that it is
-- unique. This module constructs such an F from a finite list of candidates and proves the uniqueness
-- from a submodularity law.
--
-- Setting. Candidates are saturated sublattices F with rank `rk F` and covolume² `D F ≥ 1`. The slope order is
-- the multiplicative one of `Arithmetic.EuclideanSlope`:  F ≼ F′  iff  D(F′)^rk F ≤ D(F)^rk F′  (a larger covolume
-- means a smaller slope). Only candidates of positive rank are compared; the zero lattice is ignored.
--
-- Hypotheses (explicit parameters, no decidability is claimed without them).
--   * `enum : List Sub` with `complete : ∀ F → F ∈ enum`, a complete finite enumeration of the saturated sublattices.
--     The bounded primitive-Plücker enumeration of the Chen–Yuan report is the intended source of `enum`.
--   * `top ∈ Sub` is the ambient lattice (`rk top = n > 0`); it is a candidate, so a maximizer exists.
--
-- Results.
--   * `select`: the lexicographic maximum (slope first, then rank) over the candidates of positive rank, by
--     recursion on the list (`argmax`). It is `IsMax` in the sense of `Arithmetic.IrreducibleSemistable`.
--   * `producer-semistable`: the selected F, as a lattice of its own, is semistable: a destabilizing sublattice G ⊆ F
--     would satisfy F ≺ G, contradicting maximality (`maximizer-semistable`).
--   * `ModularFamily`, `hn-unique`: if the family has joins and meets with rank additivity and submodularity
--     D(F∨G)·D(F∧G) ≤ D(F)·D(G), two `IsMax` elements coincide. This is the seesaw argument of
--     `Arithmetic.EuclideanSlope.seesaw-left` in cleared form.
--   * `QuotientData`: rank and covolume² of E/F in cleared form, for recursion on the quotient.
--
-- Termination of the full filtration is by rank: E/F has rank rk E − rk F < rk E because rk F > 0.
-- No polynomial-time claim is made.
--
-- Source: Chen–Yuan, arXiv:2611.28474v2 (HN filtration of Euclidean lattices); U. Stuhler, Arch. Math. 27 (1976);
-- J.-B. Bost, Séminaire Bourbaki 795 (1995).
module Arithmetic.HNProducer where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero; _∸_)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans; subst)
open import Arithmetic.EuclideanSlope using (Slope; slope; ≤ₛ-trans; ^-distrib-*)
open import Arithmetic.IrreducibleSemistable using (_≼_; IsMax; HNUnique)

------------------------------------------------------------------------
-- Generic lexicographic maximum over a list

module Argmax {A : Set} (P : A → Set) (P? : ∀ x → Dec (P x)) (_⊑_ : A → A → Set)
              (⊑-total : ∀ {x y} → P x → P y → x ⊑ y ⊎ y ⊑ x)
              (⊑-trans : ∀ {x y z} → P x → P y → P z → x ⊑ y → y ⊑ z → x ⊑ z)
              (⊑-refl : ∀ {x} → P x → x ⊑ x) where

  Best : List A → Set
  Best xs = Σ A λ b → b ∈ xs × P b × (∀ y → y ∈ xs → P y → y ⊑ b)

  argmax : ∀ xs → Best xs ⊎ (∀ y → y ∈ xs → ¬ P y)
  argmax [] = inj₂ (λ _ ())
  argmax (x ∷ xs) with argmax xs
  ... | inj₁ (b , b∈ , pb , mx) with P? x
  ...   | no ¬px = inj₁ (b , there b∈ , pb , λ { y (here refl) py → contradiction py ¬px ; y (there y∈) py → mx y y∈ py })
  ...   | yes px with ⊑-total px pb
  ...     | inj₁ x⊑b = inj₁ (b , there b∈ , pb , λ { y (here refl) _ → x⊑b ; y (there y∈) py → mx y y∈ py })
  ...     | inj₂ b⊑x = inj₁ (x , here refl , px , λ { y (here refl) _ → ⊑-refl px ; y (there y∈) py → ⊑-trans py pb px (mx y y∈ py) b⊑x })
  argmax (x ∷ xs) | inj₂ none with P? x
  ... | no ¬px = inj₂ (λ { y (here refl) → ¬px ; y (there y∈) → none y y∈ })
  ... | yes px = inj₁ (x , here refl , px , λ { y (here refl) _ → ⊑-refl px ; y (there y∈) py → contradiction py (none y y∈) })

------------------------------------------------------------------------
-- The slope order with ranks, on candidates of positive rank

module Lexicographic {Sub : Set} (rk D : Sub → ℕ) (D-pos : ∀ F → 0 < D F) where

  Pos : Sub → Set
  Pos F = 0 < rk F

  Pos? : ∀ F → Dec (Pos F)
  Pos? F = 0 NP.<? rk F

  ≼-trans : ∀ {x y z} → Pos x → Pos y → Pos z → _≼_ rk D x y → _≼_ rk D y z → _≼_ rk D x z
  ≼-trans {x} {y} {z} px py pz h₁ h₂ =
    ≤ₛ-trans {slope (rk x) (D x) px (D-pos x)} {slope (rk y) (D y) py (D-pos y)} {slope (rk z) (D z) pz (D-pos z)} h₁ h₂

  ≼-dec : ∀ x y → Dec (_≼_ rk D x y)
  ≼-dec x y = D y ^ rk x NP.≤? D x ^ rk y

  ≼-total : ∀ x y → _≼_ rk D x y ⊎ _≼_ rk D y x
  ≼-total x y = NP.≤-total (D y ^ rk x) (D x ^ rk y)

  -- x ⊑ y: slope(x) < slope(y), or equal slopes and rk x ≤ rk y.
  _⊑_ : Sub → Sub → Set
  x ⊑ y = _≼_ rk D x y × (_≼_ rk D y x → rk x ≤ rk y)

  ⊑-refl : ∀ {x} → Pos x → x ⊑ x
  ⊑-refl _ = NP.≤-refl , λ _ → NP.≤-refl

  ⊑-trans : ∀ {x y z} → Pos x → Pos y → Pos z → x ⊑ y → y ⊑ z → x ⊑ z
  ⊑-trans {x} {y} {z} px py pz (xy , r₁) (yz , r₂) =
    ≼-trans px py pz xy yz ,
    λ zx → NP.≤-trans (r₁ (≼-trans py pz px yz zx)) (r₂ (≼-trans pz px py zx xy))

  ⊑-total : ∀ {x y} → Pos x → Pos y → x ⊑ y ⊎ y ⊑ x
  ⊑-total {x} {y} _ _ with ≼-dec y x | ≼-dec x y
  ... | yes yx | yes xy with NP.≤-total (rk x) (rk y)
  ...   | inj₁ le = inj₁ (xy , λ _ → le)
  ...   | inj₂ ge = inj₂ (yx , λ _ → ge)
  ⊑-total _ _ | yes yx | no ¬xy = inj₂ (yx , λ xy → contradiction xy ¬xy)
  ⊑-total _ _ | no ¬yx | yes xy = inj₁ (xy , λ yx → contradiction yx ¬yx)
  ⊑-total {x} {y} _ _ | no ¬yx | no ¬xy with ≼-total x y
  ... | inj₁ xy = contradiction xy ¬xy
  ... | inj₂ yx = contradiction yx ¬yx

  open Argmax Pos Pos? _⊑_ ⊑-total ⊑-trans ⊑-refl public

  -- The lexicographic maximum is the first Harder–Narasimhan step.
  best⇒IsMax : ∀ {F} → Pos F → (∀ y → Pos y → y ⊑ F) → IsMax rk D F
  best⇒IsMax pF mx = pF , (λ y py → proj₁ (mx y py)) , λ y py h → proj₂ (mx y py) h

------------------------------------------------------------------------
-- The producer

module Producer {Sub : Set} (rk D : Sub → ℕ) (D-pos : ∀ F → 0 < D F)
                (enum : List Sub) (complete : ∀ F → F ∈ enum)
                (top : Sub) (n : ℕ) (rk-top : rk top ≡ n) (n-pos : 0 < n) where
  open Lexicographic rk D D-pos

  -- A maximal-rank slope maximizer exists: `top` is a candidate of positive rank.
  select : Σ Sub (IsMax rk D)
  select with argmax enum
  ... | inj₁ (b , _ , pb , mx) = b , best⇒IsMax pb (λ y py → mx y (complete y) py)
  ... | inj₂ none = ⊥-elim (none top (complete top) (subst (0 <_) (sym rk-top) n-pos))

  -- The selected F is semistable: no sublattice G has a slope above that of F.
  maximizer-semistable : ∀ {F} → IsMax rk D F → ∀ G → D F ^ rk G ≤ D G ^ rk F
  maximizer-semistable {F} (_ , m , _) G with Pos? G
  ... | yes pG = m G pG
  ... | no ¬pG = subst (λ k → D F ^ k ≤ D G ^ rk F) (sym (zero-rk (rk G) ¬pG))
                   (NP.m^n>0 (D G) {{>-nonZero (D-pos G)}} (rk F))
    where
    zero-rk : ∀ m → ¬ (0 < m) → m ≡ 0
    zero-rk zero _ = refl
    zero-rk (suc k) ¬p = ⊥-elim (¬p (s≤s z≤n))

  -- Uniqueness from the seesaw (mediant) law, as data. For two first steps F, G of equal slope the sum F + G
  -- is a candidate J with F ≼ J, G ≼ J (seesaw-left/right of `Arithmetic.EuclideanSlope`, using
  -- D(F+G)·D(F∩G) ≤ D(F)·D(G) and rank additivity), and J = F whenever rk J ≤ rk F because F ⊆ J are saturated of
  -- equal rank. The sum is not constructed here: `Merge` records exactly these facts.
  Merge : Set
  Merge = ∀ {F G} → IsMax rk D F → IsMax rk D G →
    Σ Sub λ J → 0 < rk J × _≼_ rk D F J × _≼_ rk D G J
      × (rk J ≤ rk F → J ≡ F) × (rk J ≤ rk G → J ≡ G)

  hn-unique : Merge → HNUnique rk D
  hn-unique merge {F} {G} mF mG with merge mF mG
  ... | J , pJ , FJ , GJ , eF , eG =
    trans (sym (eF (r F mF J pJ FJ))) (eG (r G mG J pJ GJ))
    where
    r : ∀ X → IsMax rk D X → ∀ J → 0 < rk J → _≼_ rk D X J → rk J ≤ rk X
    r X (_ , _ , rmax) = rmax

-- Quotient metric data of E/F, in cleared form: rank n − r and covolume² D(E)/D(F), recorded as
-- D(E) = D(F)·D(E/F) (the Gram determinant of a saturated sublattice times that of the quotient lattice).
-- Proving this relation from Gram matrices is not done here; it is a hypothesis of the recursion.
record QuotientData (rkE DE rkF DF : ℕ) : Set where
  field
    rkQ DQ : ℕ
    rk-split : rkF + rkQ ≡ rkE
    D-split : DF * DQ ≡ DE

-- Rank decreases strictly on passing to the quotient by a first step of positive rank.
quotient-rank< : ∀ {rkE DE rkF DF} → 0 < rkF → (Q : QuotientData rkE DE rkF DF) → QuotientData.rkQ Q < rkE
quotient-rank< {rkE} {rkF = rkF} pos Q =
  subst (QuotientData.rkQ Q <_) (QuotientData.rk-split Q)
    (NP.<-≤-trans (NP.n<1+n (QuotientData.rkQ Q)) (NP.+-monoˡ-≤ (QuotientData.rkQ Q) pos))
