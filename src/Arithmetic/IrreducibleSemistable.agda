{-# OPTIONS --safe --without-K #-}
-- Irreducible isometric actions force semistability.
--
-- Setting. Let E be an integral Euclidean lattice of rank n with covolume² det H, and let G act on E by isometries.
-- Isometries permute the saturated sublattices F ⊆ E and preserve rank and covolume². The Harder–Narasimhan (HN)
-- filtration of E has a first step F*: the saturated sublattice of maximal slope, and among those of maximal rank.
-- It is unique, hence fixed by every isometry. If E is irreducible over ℚ (no G-invariant saturated sublattice
-- other than 0 and E), then F* = E, i.e. no saturated sublattice has larger slope than E: E is semistable.
--
-- This module proves that argument abstractly. Nothing here constructs F*, enumerates sublattices or decides
-- anything: the family `Sub` of saturated sublattices, the maps `rk` and `D` (rank, covolume²), the action, and the
-- HN data are parameters. The slope order is the multiplicative one of `Arithmetic.EuclideanSlope`:
--     F ≼ F′  iff  D(F′)^rk F ≤ D(F)^rk F′      (μ(F) ≤ μ(F′); a larger covolume means a smaller slope).
-- This is `_≤ₛ_` without the positivity fields, so that the zero sublattice (rank 0, D = 1) can be a member.
--
-- Hypotheses, all explicit.
--   * `IsometricAction`: act g permutes `Sub` (with an inverse) and preserves `rk` and `D`.
--   * `IsMax F`: F has positive rank, F′ ≼ F for every F′ of positive rank, and F has maximal rank among the F′
--     with the same slope. This is the characterisation of the first HN step.
--   * uniqueness of the maximal element (`HNUnique`); a consequence of the seesaw for extensions
--     (`Arithmetic.EuclideanSlope.seesaw-left`, `seesaw-right`) that this module does not re-derive.
--   * `Irreducible`: an invariant element of `Sub` is `bot` or `top`.
--
-- Result: `irreducible⇒semistable`, and its slope form `irreducible⇒slope-bound`. The theorem says nothing about
-- whether F* exists, or about ℚ-irreducibility itself; the latter is a hypothesis (see `Arithmetic.BurnsideCertificate`
-- for a sufficient spanning condition).
--
-- Source: Chen–Yuan, arXiv:2611.28474v2, the proposition that an irreducible isometric action gives a semistable
-- lattice (cf. U. Stuhler, Arch. Math. 27 (1976), for HN filtrations of lattices).
module Arithmetic.IrreducibleSemistable where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Arithmetic.EuclideanSlope using (Slope; slope; _≤ₛ_; module Semistability)

record IsometricAction (G : Set) {Sub : Set} (rk D : Sub → ℕ) : Set where
  field
    act : G → Sub → Sub
    inv : G → G
    act-inv : ∀ g F → act g (act (inv g) F) ≡ F
    rk-act : ∀ g F → rk (act g F) ≡ rk F
    D-act : ∀ g F → D (act g F) ≡ D F

module _ {Sub : Set} (rk D : Sub → ℕ) where

  _≼_ : Sub → Sub → Set
  F ≼ F′ = D F′ ^ rk F ≤ D F ^ rk F′

  -- The first Harder–Narasimhan step.
  IsMax : Sub → Set
  IsMax F = 0 < rk F
          × (∀ F′ → 0 < rk F′ → F′ ≼ F)
          × (∀ F′ → 0 < rk F′ → F ≼ F′ → rk F′ ≤ rk F)

  HNUnique : Set
  HNUnique = ∀ {F F′} → IsMax F → IsMax F′ → F ≡ F′

-- The ≼ order is the slope order of Arithmetic.EuclideanSlope.
≼⇒≤ₛ : ∀ {Sub : Set} (rk D : Sub → ℕ) F F′ (a : 0 < rk F) (b : 0 < D F) (c : 0 < rk F′) (d : 0 < D F′) →
  _≼_ rk D F F′ → slope (rk F) (D F) a b ≤ₛ slope (rk F′) (D F′) c d
≼⇒≤ₛ _ _ _ _ _ _ _ _ h = h

module _ {G Sub : Set} {rk D : Sub → ℕ} (A : IsometricAction G rk D) where
  open IsometricAction A
  private
    _≼′_ = _≼_ rk D

  ≼-act-≡ : ∀ g F F′ → (act g F ≼′ act g F′) ≡ (F ≼′ F′)
  ≼-act-≡ g F F′ rewrite D-act g F′ | rk-act g F | rk-act g F′ | D-act g F = refl

  -- Isometries preserve the first HN step.
  act-max : ∀ g {F} → IsMax rk D F → IsMax rk D (act g F)
  act-max g {F} (p , m , r) = p′ , m′ , r′
    where
    p′ : 0 < rk (act g F)
    p′ = subst (0 <_) (sym (rk-act g F)) p
    pos⁻ : ∀ F′ → 0 < rk F′ → 0 < rk (act (inv g) F′)
    pos⁻ F′ q = subst (0 <_) (sym (rk-act (inv g) F′)) q
    ≼-act : ∀ {X Y} → X ≼′ Y → act g X ≼′ act g Y
    ≼-act {X} {Y} h = subst id (sym (≼-act-≡ g X Y)) h
    ≼-unact : ∀ {X Y} → act g X ≼′ act g Y → X ≼′ Y
    ≼-unact {X} {Y} h = subst id (≼-act-≡ g X Y) h
    m′ : ∀ F′ → 0 < rk F′ → F′ ≼′ act g F
    m′ F′ q = subst (_≼′ act g F) (act-inv g F′) (≼-act (m _ (pos⁻ F′ q)))
    r′ : ∀ F′ → 0 < rk F′ → act g F ≼′ F′ → rk F′ ≤ rk (act g F)
    r′ F′ q h = subst₂ _≤_ (trans (sym (rk-act g (act (inv g) F′))) (cong rk (act-inv g F′))) (sym (rk-act g F))
      (r (act (inv g) F′) (pos⁻ F′ q) (≼-unact (subst (act g F ≼′_) (sym (act-inv g F′)) h)))

  module _ (top bot : Sub) (n detH : ℕ)
           (rk-top : rk top ≡ n) (D-top : D top ≡ detH) (rk-bot : rk bot ≡ 0)
           (D-pos : ∀ F → 0 < D F)
           (hn : HNUnique rk D)
           (irr : ∀ F → (∀ g → act g F ≡ F) → F ≡ bot ⊎ F ≡ top)
           where

    -- The first HN step is G-invariant.
    max-invariant : ∀ {F} → IsMax rk D F → ∀ g → act g F ≡ F
    max-invariant mx g = hn (act-max g mx) mx

    -- Irreducibility forces the first HN step to be the whole lattice.
    max≡top : ∀ {F} → IsMax rk D F → F ≡ top
    max≡top {F} mx@(p , _) with irr F (max-invariant mx)
    ... | inj₂ eq = eq
    ... | inj₁ eq = ⊥-elim (NP.<-irrefl refl (subst (0 <_) (trans (cong rk eq) rk-bot) p))

    -- D(F)^n ≥ (det H)^rk F for every saturated F.
    irreducible⇒semistable : ∀ {F*} → IsMax rk D F* → Semistability.Semistable n detH rk D
    irreducible⇒semistable {F*} mx@(_ , m , _) F = go (rk F) refl
      where
      eq : F* ≡ top
      eq = max≡top mx
      go : ∀ k → rk F ≡ k → detH ^ rk F ≤ D F ^ n
      go zero e rewrite e = NP.m^n>0 (D F) {{>-nonZero (D-pos F)}} n
      go (suc k) e = subst₂ _≤_ (cong (_^ rk F) (trans (cong D eq) D-top))
                                (cong (D F ^_) (trans (cong rk eq) rk-top))
                                (m F (subst (0 <_) (sym e) (s≤s z≤n)))

    -- Slope form: no saturated F of positive rank has slope above the ambient lattice.
    irreducible⇒slope-bound : ∀ {F*} → IsMax rk D F* → (n-pos : 0 < n) (detH-pos : 0 < detH) →
      ∀ F (a : 0 < rk F) (b : 0 < D F) → slope (rk F) (D F) a b ≤ₛ slope n detH n-pos detH-pos
    irreducible⇒slope-bound mx n-pos detH-pos = Semistability.semistable⇒slope n detH rk D n-pos detH-pos (irreducible⇒semistable mx)
