{-# OPTIONS --safe --without-K #-}

-- The span and the leading coordinates of the seminormal vectors.
--
-- Let v_t = e_t + Σ_k q_k e_{s_k} be the seminormal vector of a standard tableau t of partition shape
-- (`Arithmetic.SeminormalVector`).  Results:
--   * `monic-leading`: v_t is 1 at the tabloid {t};
--   * `monic-support`: v_t vanishes at every tabloid r that is neither {t} nor strictly below {t};
--   * `polytabloid-spanned`: every polytabloid of a column-standard tableau is a rational combination of
--     seminormal vectors;
--   * `transpose-spanned`: the span of the seminormal vectors is closed under (x y);
--   * `seminormal-contents`: seminormal vectors of standard tableaux with equal contents are equal.
--
-- Proof.  The support of e_s lies weakly below {s} and {s_k} ◁ {t}.  The change of basis from e_t to v_t
-- is unitriangular and strict dominance is well founded, so e_t = v_t − Σ_k q_k e_{s_k} lies in
-- the span by induction.  A transposition maps e_t to ± the polytabloid of a column-standard tableau.
--
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §8;
-- G. E. Murphy, J. Algebra 69 (1981), 287-297 (not checked against the text).

module Arithmetic.SeminormalSpan where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation.Components as PC
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Nat.Base using () renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using ([_,_]′)
open import Function.Base using (_∘_)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Arithmetic.ColumnGroup using (ColumnGroup)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirConjFixes using (conj-fixes-colstd; polytabloid-word)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo; -‿homo)
open import Arithmetic.JointEigenvectorProjection
  using (Spanned; spanned-cong; spanned-0; spanned-term; spanned-+; spanned-*; linearCombination)
open import Arithmetic.JucysMurphyAdjacentTransposition using (Extensional)
open import Arithmetic.JucysMurphyCommonEigenvector using (tabloidOf-word)
open import Arithmetic.PolytabloidConjugation using (conj-fixes-step)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf; contentOf)
open import Arithmetic.PolytabloidTriangular using (coef; coef-below; coef-leading)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalVector using
  (rationalJucysMurphy-cong; rationalCombination; RationalLowerTerms; monic; Seminormal;
   seminormal-vector; seminormal-unique)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (transposition)
open import Arithmetic.SignedRepresentation using (module Representation)
open import Arithmetic.StandardContentInjective using (contentOf-injective)
open import Arithmetic.StandardPolytabloidBasis using (polytabloidOf; polytabloid-coordinate; standard-spans; combination)
open import Arithmetic.StandardPolytabloidIndependence using (colstd-rows)
open import Arithmetic.TableauBlocks using (cell-inj)
open import Arithmetic.TableauColumnStandardise using (colstd; colstd-ColumnStandard)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid; _◁_; ◁-cong; ◁-trans; ◁-irrefl)
open import Arithmetic.TabloidDominanceWellFounded using (◁-wellFounded)
import Arithmetic.TabloidModule as TM

private
  isolate : ∀ e z → e ≡ (e ℚ.+ z) ℚ.+ ℚ.- 1ℚ ℚ.* z
  isolate = solve-∀

  minus-one : ∀ x → ℚ.- x ≡ ℚ.- 1ℚ ℚ.* x
  minus-one = solve-∀

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    pos : Tableau → Fin n → Fin ℓ × _
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)

    module T = TM n ℓ

    e : CT → Tabloid ℓ n → ℚ
    e t r = ι (proj₁ (polytabloidOf cs P t) r)

    e-extensional : ∀ t → Extensional (e t)
    e-extensional t h = cong ι (proj₂ (polytabloidOf cs P t) h)

    combination-extensional : ∀ l → Extensional (rationalCombination cs P l)
    combination-extensional []            h = refl
    combination-extensional ((q , s) ∷ l) h =
      cong₂ ℚ._+_ (cong (q ℚ.*_) (e-extensional s h)) (combination-extensional l h)

  monic-extensional : ∀ t l → Extensional (monic cs P t l)
  monic-extensional t l h = cong₂ ℚ._+_ (e-extensional t h) (combination-extensional l h)

  ----------------------------------------------------------------------
  -- Coordinates at {t} and above

  private
    -- rows increase down the columns of t
    columns : ∀ (t : CT) → _
    columns t = colstd-rows (cell cs) rowBound (cell-inj cs) (proj₁ t) (proj₂ t)

    e-support : ∀ t r → ¬ (∀ x → r x ≡ tabloidOf cs P t x) → ¬ (r ◁ tabloidOf cs P t) → e t r ≡ 0ℚ
    e-support t r ne nb = trans (cong ι (polytabloid-coordinate (pos (proj₁ t)) r)) (go (coef (pos (proj₁ t)) r ZP.≟ + 0))
      where
      go : Dec (coef (pos (proj₁ t)) r ≡ + 0) → ι (coef (pos (proj₁ t)) r) ≡ 0ℚ
      go (yes z) = cong ι z
      go (no nz) = ⊥-elim ([ ne , nb ]′ (coef-below (pos (proj₁ t)) (columns t) r nz))

    -- the lower terms vanish at every tabloid that is not strictly below {t}
    lower-support : ∀ t l → RationalLowerTerms cs P t l → ∀ r → ¬ (r ◁ tabloidOf cs P t) →
      rationalCombination cs P l r ≡ 0ℚ
    lower-support t []            _                    r nb = refl
    lower-support t ((q , s) ∷ l) (_ ∷ std , lt ∷ below) r nb = trans
      (cong₂ ℚ._+_
        (trans (cong (q ℚ.*_) (e-support s r
            (λ h → nb (◁-cong (λ x → sym (h x)) (λ _ → refl) lt)) (λ b → nb (◁-trans b lt))))
          (QP.*-zeroʳ q))
        (lower-support t l (std , below) r nb))
      (QP.+-identityˡ 0ℚ)

  monic-support : ∀ t l → RationalLowerTerms cs P t l → ∀ r →
    ¬ (∀ x → r x ≡ tabloidOf cs P t x) → ¬ (r ◁ tabloidOf cs P t) → monic cs P t l r ≡ 0ℚ
  monic-support t l low r ne nb =
    trans (cong₂ ℚ._+_ (e-support t r ne nb) (lower-support t l low r nb)) (QP.+-identityˡ 0ℚ)

  monic-leading : ∀ t l → RationalLowerTerms cs P t l → monic cs P t l (tabloidOf cs P t) ≡ 1ℚ
  monic-leading t l low = trans
    (cong₂ ℚ._+_
      (cong ι (trans (polytabloid-coordinate (pos (proj₁ t)) (tabloidOf cs P t))
        (coef-leading (pos (proj₁ t)) (columns t))))
      (lower-support t l low (tabloidOf cs P t) ◁-irrefl))
    (QP.+-identityʳ 1ℚ)

  ----------------------------------------------------------------------
  -- Tableaux with equal contents

  seminormal-contents : ∀ s t → Standard (proj₁ s) → Standard (proj₁ t) →
    (∀ m → contentOf cs P s m ≡ contentOf cs P t m) → ∀ l k → Seminormal cs P s l → Seminormal cs P t k →
    ∀ r → monic cs P s l r ≡ monic cs P t k r
  seminormal-contents s t ss st same l k ((std , below) , eigen) seminormal r =
    trans (transfer r) (seminormal-unique cs P t st l k moved seminormal r)
    where
    words : word (proj₁ s) ≡ word (proj₁ t)
    words = contentOf-injective cs P s t ss st same
    transfer : ∀ r → monic cs P s l r ≡ monic cs P t l r
    transfer r = cong (λ z → ι z ℚ.+ rationalCombination cs P l r)
      (polytabloid-word cs rowBound T.tabloidModule T.tabloidVectors (proj₁ s) (proj₁ t) words r)
    moved : Seminormal cs P t l
    moved = (std , All.map (◁-cong (λ _ → refl) (tabloidOf-word cs P s t words)) below) ,
      λ m r → trans (sym (rationalJucysMurphy-cong m transfer r))
        (trans (eigen m r) (cong₂ ℚ._*_ (cong ι (same m)) (transfer r)))

  ----------------------------------------------------------------------
  -- The span

  StandardCT : Set
  StandardCT = ∃ λ (t : CT) → Standard (proj₁ t)

  -- the seminormal vector of a standard tableau
  seminormal : StandardCT → Tabloid ℓ n → ℚ
  seminormal (t , st) = monic cs P t (proj₁ (seminormal-vector cs P t st))

  private
    InSpan : (Tabloid ℓ n → ℚ) → Set
    InSpan = Spanned seminormal

    lower-spanned : ∀ t → (∀ s → Standard (proj₁ s) → tabloidOf cs P s ◁ tabloidOf cs P t → InSpan (e s)) →
      ∀ l → RationalLowerTerms cs P t l → InSpan (rationalCombination cs P l)
    lower-spanned t ih []            _                      = spanned-0 seminormal
    lower-spanned t ih ((q , s) ∷ l) (ss ∷ std , lt ∷ below) =
      spanned-+ seminormal (spanned-* seminormal q (ih s ss lt)) (lower-spanned t ih l (std , below))

    standard-spanned : ∀ t → Standard (proj₁ t) → Acc _◁_ (tabloidOf cs P t) → InSpan (e t)
    standard-spanned t st (acc rs) = spanned-cong seminormal (λ r → isolate (e t r) (rationalCombination cs P l r))
      (spanned-+ seminormal (spanned-term seminormal (t , st))
        (spanned-* seminormal (ℚ.- 1ℚ)
          (lower-spanned t (λ s ss lt → standard-spanned s ss (rs lt)) l (proj₁ (proj₂ (seminormal-vector cs P t st))))))
      where
      l : List (ℚ × CT)
      l = proj₁ (seminormal-vector cs P t st)

    integral-spanned : ∀ l → All (λ p → Standard (proj₁ (proj₂ p))) l →
      InSpan (λ r → ι (proj₁ (combination cs P l) r))
    integral-spanned []            []         = spanned-0 seminormal
    integral-spanned ((a , s) ∷ l) (ss ∷ std) = spanned-cong seminormal
      (λ r → trans (+-homo (a ℤ.* proj₁ (polytabloidOf cs P s) r) (proj₁ (combination cs P l) r))
        (cong (ℚ._+ ι (proj₁ (combination cs P l) r)) (*-homo a (proj₁ (polytabloidOf cs P s) r))))
      (spanned-+ seminormal
        (spanned-* seminormal (ι a) (standard-spanned s ss (◁-wellFounded (tabloidOf cs P s))))
        (integral-spanned l std))

  polytabloid-spanned : ∀ t → Spanned seminormal (λ r → ι (proj₁ (polytabloidOf cs P t) r))
  polytabloid-spanned t = expand (standard-spans cs P t)
    where
    expand : _ → InSpan (e t)
    expand (l , std , eq) = spanned-cong seminormal (λ r → cong ι (eq r)) (integral-spanned l std)

  module _ (x y : Fin n) (x≢y : x ≢ y) where
    private
      σ = transposition x y x≢y

      polytabloid-transpose : ∀ t → InSpan (λ r → e t (r ∘ PC.transpose x y))
      polytabloid-transpose t = signed
        (conj-fixes-colstd cs rowBound T.tabloidModule T.tabloidVectors (proj₁ t) σt σ refl)
        where
        σt : Tableau
        σt = TPB.act (cell cs) rowBound (cell-inj cs) σ (proj₁ t)
        u : CT
        u = colstd cs σt , colstd-ColumnStandard cs σt
        by-sign : ∀ b → (∀ r → proj₁ (Representation._·_ T.tabloidModule σ (polytabloidOf cs P t)) r ≡
          proj₁ (Signed.sg T.group b (polytabloidOf cs P u)) r) → InSpan (λ r → e t (r ∘ PC.transpose x y))
        by-sign false h = spanned-cong seminormal (λ r → cong ι (h r)) (polytabloid-spanned u)
        by-sign true  h = spanned-cong seminormal
          (λ r → trans (cong ι (h r)) (trans (-‿homo (proj₁ (polytabloidOf cs P u) r)) (minus-one (e u r))))
          (spanned-* seminormal (ℚ.- 1ℚ) (polytabloid-spanned u))
        signed : _ → InSpan (λ r → e t (r ∘ PC.transpose x y))
        signed (b , fixes) = by-sign b
          (conj-fixes-step T.tabloidModule T.tabloidVectors (pos (proj₁ t)) (ColumnGroup ℕP._≟_ (pos (proj₁ t))) {σ} {b}
            {polytabloidOf cs P u} fixes)

      combination-transpose : ∀ l → InSpan (λ r → rationalCombination cs P l (r ∘ PC.transpose x y))
      combination-transpose []            = spanned-0 seminormal
      combination-transpose ((q , s) ∷ l) =
        spanned-+ seminormal (spanned-* seminormal q (polytabloid-transpose s)) (combination-transpose l)

    monic-transpose-spanned : ∀ t l → Spanned seminormal (λ r → monic cs P t l (r ∘ PC.transpose x y))
    monic-transpose-spanned t l = spanned-+ seminormal (polytabloid-transpose t) (combination-transpose l)

    transpose-spanned : ∀ {f : Tabloid ℓ n → ℚ} → Spanned seminormal f →
      Spanned seminormal (λ r → f (r ∘ PC.transpose x y))
    transpose-spanned {f} (l , h) = spanned-cong seminormal (λ r → h (r ∘ PC.transpose x y)) (terms l)
      where
      terms : ∀ l → InSpan (λ r → linearCombination seminormal l (r ∘ PC.transpose x y))
      terms []            = spanned-0 seminormal
      terms ((q , (t , st)) ∷ l) = spanned-+ seminormal
        (spanned-* seminormal q (monic-transpose-spanned t (proj₁ (seminormal-vector cs P t st)))) (terms l)

  monic-spanned : ∀ t → Standard (proj₁ t) → ∀ l → Seminormal cs P t l → Spanned seminormal (monic cs P t l)
  monic-spanned t st l h = spanned-cong seminormal
    (seminormal-unique cs P t st l (proj₁ (seminormal-vector cs P t st)) h (proj₂ (seminormal-vector cs P t st)))
    (spanned-term seminormal (t , st))
