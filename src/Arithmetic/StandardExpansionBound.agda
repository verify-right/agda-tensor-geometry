{-# OPTIONS --safe --without-K #-}

-- A bound on the support of a combination of standard polytabloids bounds the tableaux in it.
--
-- Let v = Σ_k c_k e_{s_k} be a ℤ-combination of polytabloids of standard tableaux, and let ρ be a
-- tabloid such that every tabloid with nonzero coordinate in v lies strictly below ρ in
-- dominance.  Theorem `standard-expansion-below`: v is the sum of the terms with {s_k} strictly
-- below ρ.
--
-- Proof.  Let u be the sum of the other terms.  At the tabloid {s} of one of them v is 0 by
-- hypothesis, and so is each term with {s_k} below ρ, because the support of e_{s_k} lies weakly
-- below {s_k}.  Hence u vanishes at the tabloids of all its terms, and `vanishes-at-tabloids`
-- gives u = 0: at the tabloid of a maximal term m only the terms with the tableau of m
-- contribute, each with coordinate 1, so their coefficients add up to 0; remove them and repeat.
--
-- The argument extends the independence proof of James, LNM 682, Theorem 8.4
-- (`Arithmetic.StandardPolytabloidIndependence`); the terms need not have distinct tableaux.

module Arithmetic.StandardExpansionBound where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Integer.Base using (ℤ; _+_; _*_; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_; length; filter)
open import Data.List.Properties using (filter-notAll)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s⁻¹) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Vec.Properties as VecP
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (¬?)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirConjFixes using (polytabloid-word)
open import Arithmetic.GarnirTableau using (rowOf)
open import Arithmetic.PolytabloidTriangular using (coef; coef-below; coef-leading; _≈T_)
open import Arithmetic.StandardPolytabloidBasis using (polytabloid-coordinate)
open import Arithmetic.StandardPolytabloidIndependence
  using (module Maximal; Term; comb; colstd-rows; std-tabloid-injective)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid; _◁_; _◁?_; ◁-trans; ◁-irrefl; ◁-cong)
import Arithmetic.TabloidModule as TM

private
  any-mid : ∀ {A : Set} {P : A → Set} {x} (a : List A) {b} → P x → Any P (a ++ x ∷ b)
  any-mid []      p = here p
  any-mid (_ ∷ a) p = there (any-mid a p)

  all-mid : ∀ {A : Set} {P : A → Set} {x} (a : List A) {b} → All P (a ++ x ∷ b) → P x
  all-mid []      (p ∷ _)  = p
  all-mid (_ ∷ a) (_ ∷ ps) = all-mid a ps

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ) where
  open Tableaux (cell cs)

  private
    n = size cs

    pos : Tableau → Fin n → Fin ℓ × ℕ
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)

    Tm : Set
    Tm = Term (cell cs) rowBound (cell-inj cs)

    sumOf : List Tm → Tabloid ℓ n → ℤ
    sumOf = comb (cell cs) rowBound (cell-inj cs)

    -- the tabloid of a term
    tab : Tm → Tabloid ℓ n
    tab p = rowOf (pos (proj₂ p))

    Std : Tm → Set
    Std p = Standard (proj₂ p)

    -- the coordinates of a term without its coefficient
    unit : Tm → Tabloid ℓ n → ℤ
    unit p = coef (pos (proj₂ p))

    unit-word : ∀ p q → word (proj₂ p) ≡ word (proj₂ q) → ∀ r → unit p r ≡ unit q r
    unit-word p q e r =
      trans (sym (polytabloid-coordinate (pos (proj₂ p)) r))
        (trans (polytabloid-word cs rowBound (TM.tabloidModule n ℓ) (TM.tabloidVectors n ℓ) (proj₂ p) (proj₂ q) e r)
          (polytabloid-coordinate (pos (proj₂ q)) r))

    unit-below : ∀ p → Std p → ∀ r → unit p r ≢ + 0 → r ≈T tab p ⊎ r ◁ tab p
    unit-below p st = coef-below (pos (proj₂ p)) (colstd-rows (cell cs) rowBound (cell-inj cs) (proj₂ p) (proj₁ st))

    unit-leading : ∀ p → Std p → unit p (tab p) ≡ + 1
    unit-leading p st = coef-leading (pos (proj₂ p)) (colstd-rows (cell cs) rowBound (cell-inj cs) (proj₂ p) (proj₁ st))

    sum-zero : ∀ r l → All (λ p → unit p r ≡ + 0) l → sumOf l r ≡ + 0
    sum-zero r []            []       = refl
    sum-zero r ((c , t) ∷ l) (z ∷ zs) =
      cong₂ _+_ (trans (cong (c *_) z) (ZP.*-zeroʳ c)) (sum-zero r l zs)

    sum-filter : ∀ {P : Tm → Set} (P? : ∀ p → Dec (P p)) l r →
      sumOf l r ≡ sumOf (filter P? l) r + sumOf (filter (¬? ∘ P?) l) r
    sum-filter P? []      r = refl
    sum-filter P? (p ∷ l) r with P? p
    ... | yes _ = trans (cong (λ z → proj₁ p * unit p r + z) (sum-filter P? l r))
                    (sym (ZP.+-assoc (proj₁ p * unit p r) (sumOf (filter P? l) r) (sumOf (filter (¬? ∘ P?) l) r)))
    ... | no _  = trans (cong (λ z → proj₁ p * unit p r + z)
                          (trans (sum-filter P? l r) (ZP.+-comm (sumOf (filter P? l) r) (sumOf (filter (¬? ∘ P?) l) r))))
                    (trans (sym (ZP.+-assoc (proj₁ p * unit p r) (sumOf (filter (¬? ∘ P?) l) r) (sumOf (filter P? l) r)))
                      (ZP.+-comm (proj₁ p * unit p r + sumOf (filter (¬? ∘ P?) l) r) (sumOf (filter P? l) r)))

    -- the sum of the coefficients
    total : List Tm → ℤ
    total []      = + 0
    total (p ∷ l) = proj₁ p + total l

    -- terms with one tableau
    sum-same : ∀ m l → All (λ p → word (proj₂ p) ≡ word (proj₂ m)) l → ∀ r → sumOf l r ≡ total l * unit m r
    sum-same m []      []       r = sym (ZP.*-zeroˡ (unit m r))
    sum-same m (p ∷ l) (e ∷ es) r =
      trans (cong₂ _+_ (cong (proj₁ p *_) (unit-word p m e r)) (sum-same m l es r))
        (sym (ZP.*-distribʳ-+ (unit m r) (proj₁ p) (total l)))

    Same : Tm → Tm → Set
    Same m p = word (proj₂ p) ≡ word (proj₂ m)

    same? : ∀ m p → Dec (Same m p)
    same? m p = VecP.≡-dec FinP._≟_ (word (proj₂ p)) (word (proj₂ m))

    open Maximal (λ p q → tab p ◁ tab q) ◁-trans ◁-irrefl (λ p q → tab p ◁? tab q)

    -- a term with another tableau does not meet the tabloid of a maximal term m
    other-zero : ∀ m → Std m → ∀ {p} → Std p × ¬ (tab m ◁ tab p) × ¬ Same m p → unit p (tab m) ≡ + 0
    other-zero m sm {p} (sp , not-above , different) = go (unit p (tab m) ZP.≟ + 0)
      where
      go : Dec (unit p (tab m) ≡ + 0) → unit p (tab m) ≡ + 0
      go (yes z) = z
      go (no nz) = ⊥-elim ([ (λ e → different (sym (std-tabloid-injective (cell cs) rowBound (cell-inj cs)
                                 (proj₂ m) (proj₂ p) (proj₂ sm) (proj₂ sp) e)))
                           , not-above ]′ (unit-below p sp (tab m) nz))

  -- a combination that vanishes at the tabloids of its terms is 0
  vanishes-at-tabloids : ∀ l → All Std l → All (λ p → sumOf l (tab p) ≡ + 0) l → ∀ r → sumOf l r ≡ + 0
  vanishes-at-tabloids l₀ = go (length l₀) l₀ ℕP.≤-refl
    where
    go : ∀ k l → length l ≤ k → All Std l → All (λ p → sumOf l (tab p) ≡ + 0) l → ∀ r → sumOf l r ≡ + 0
    remove : ∀ k l → length l ≤ suc k → All Std l → All (λ p → sumOf l (tab p) ≡ + 0) l →
      (∃ λ l₁ → ∃ λ m → ∃ λ l₂ → (l ≡ l₁ ++ m ∷ l₂) × All (λ p → ¬ (tab m ◁ tab p)) l) →
      ∀ r → sumOf l r ≡ + 0

    go k       []      _   _   _ r = refl
    go zero    (_ ∷ _) ()
    go (suc k) (x ∷ l) len std z   = remove k (x ∷ l) len std z (maximal x l)

    remove k l len std z (l₁ , m , l₂ , split , mx) r = trans (only-rest r) (go k rest shorter rest-std rest-zero r)
      where
      same rest : List Tm
      same = filter (same? m) l
      rest = filter (¬? ∘ same? m) l

      sm : Std m
      sm = all-mid l₁ (subst (All Std) split std)

      zm : sumOf l (tab m) ≡ + 0
      zm = all-mid l₁ (subst (All (λ p → sumOf l (tab p) ≡ + 0)) split z)

      rest-std : All Std rest
      rest-std = AllP.filter⁺ (¬? ∘ same? m) std

      same-value : ∀ r → sumOf same r ≡ total same * unit m r
      same-value = sum-same m same (AllP.all-filter (same? m) l)

      rest-at-m : sumOf rest (tab m) ≡ + 0
      rest-at-m = sum-zero (tab m) rest (All.map (λ {p} → other-zero m sm {p})
        (All.zip (rest-std , All.zip (AllP.filter⁺ (¬? ∘ same? m) mx , AllP.all-filter (¬? ∘ same? m) l))))

      total-zero : total same ≡ + 0
      total-zero = trans (sym (trans (cong (total same *_) (unit-leading m sm)) (ZP.*-identityʳ (total same))))
        (trans (sym (same-value (tab m)))
          (trans (sym (trans (cong (λ w → sumOf same (tab m) + w) rest-at-m) (ZP.+-identityʳ (sumOf same (tab m)))))
            (trans (sym (sum-filter (same? m) l (tab m))) zm)))

      only-rest : ∀ r → sumOf l r ≡ sumOf rest r
      only-rest r = trans (sum-filter (same? m) l r)
        (trans (cong (_+ sumOf rest r) (trans (same-value r)
            (trans (cong (_* unit m r) total-zero) (ZP.*-zeroˡ (unit m r)))))
          (ZP.+-identityˡ (sumOf rest r)))

      rest-zero : All (λ p → sumOf rest (tab p) ≡ + 0) rest
      rest-zero = All.map (λ {p} e → trans (sym (only-rest (tab p))) e) (AllP.filter⁺ (¬? ∘ same? m) z)

      shorter : length rest ≤ k
      shorter = s≤s⁻¹ (ℕP.≤-trans (filter-notAll (¬? ∘ same? m) l
        (subst (Any (λ p → ¬ ¬ Same m p)) (sym split) (any-mid l₁ (λ ne → ne refl)))) len)

  module _ (ρ : Tabloid ℓ n) where
    -- the terms whose tabloid is strictly below ρ
    below : List Tm → List Tm
    below = filter (λ p → tab p ◁? ρ)

    below-◁ : ∀ l → All (λ p → rowOf (pos (proj₂ p)) ◁ ρ) (below l)
    below-◁ = AllP.all-filter (λ p → tab p ◁? ρ)

    below-standard : ∀ l → All Std l → All Std (below l)
    below-standard l = AllP.filter⁺ (λ p → tab p ◁? ρ)

    standard-expansion-below : ∀ l → All Std l → (∀ r → sumOf l r ≢ + 0 → r ◁ ρ) →
      ∀ r → sumOf l r ≡ sumOf (below l) r
    standard-expansion-below l std support r =
      trans (sum-filter (λ p → tab p ◁? ρ) l r)
        (trans (cong (λ z → sumOf (below l) r + z) (vanishes-at-tabloids others others-std others-zero r))
          (ZP.+-identityʳ (sumOf (below l) r)))
      where
      others : List Tm
      others = filter (¬? ∘ λ p → tab p ◁? ρ) l

      others-std : All Std others
      others-std = AllP.filter⁺ (¬? ∘ λ p → tab p ◁? ρ) std

      all-zero : ∀ r → ¬ (r ◁ ρ) → sumOf l r ≡ + 0
      all-zero r nb = go (sumOf l r ZP.≟ + 0)
        where
        go : Dec (sumOf l r ≡ + 0) → sumOf l r ≡ + 0
        go (yes z) = z
        go (no nz) = ⊥-elim (nb (support r nz))

      term-zero : ∀ r → ¬ (r ◁ ρ) → ∀ {p} → Std p × tab p ◁ ρ → unit p r ≡ + 0
      term-zero r nb {p} (sp , lt) = go (unit p r ZP.≟ + 0)
        where
        go : Dec (unit p r ≡ + 0) → unit p r ≡ + 0
        go (yes z) = z
        go (no nz) = ⊥-elim (nb ([ (λ e → ◁-cong (λ x → sym (e x)) (λ _ → refl) lt)
                                 , (λ lt′ → ◁-trans lt′ lt) ]′ (unit-below p sp r nz)))

      below-zero : ∀ r → ¬ (r ◁ ρ) → sumOf (below l) r ≡ + 0
      below-zero r nb = sum-zero r (below l)
        (All.map (λ {p} → term-zero r nb {p}) (All.zip (below-standard l std , below-◁ l)))

      others-zero : All (λ p → sumOf others (tab p) ≡ + 0) others
      others-zero = All.map (λ {p} nb → trans (sym (ZP.+-identityˡ (sumOf others (tab p))))
          (trans (cong (_+ sumOf others (tab p)) (sym (below-zero (tab p) nb)))
            (trans (sym (sum-filter (λ p → tab p ◁? ρ) l (tab p))) (all-zero (tab p) nb))))
        (AllP.all-filter (¬? ∘ λ p → tab p ◁? ρ) l)
