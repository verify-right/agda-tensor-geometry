{-# OPTIONS --safe --without-K #-}
-- Converse of `HN.Variational`: a graded flag F with J(F) ≤ J(HN flag) cuts out the same
-- subobjects as the HN flag.
--
-- Generic part (any table m and any non-increasing grades):
--   `zero-rect`   if m vanishes on the two off-diagonal blocks of a p×q cut, the p×q rectangle sum
--                 equals the rectangle sums over all columns and over all rows;
--   `prefix-cut`  for non-increasing grades, the steps of grade ≥ t form a prefix.
-- Lattice part (`Core.Against.cut-equal`, `breakpoint-cut`: every HN breakpoint C_i is ≈ some flag prefix F_q): for each threshold t, the HN prefix C_p and the flag
-- prefix F_q of grade ≥ t are ≈, because `grades-match` makes both blocks vanish and the
-- valuation is strict (`Lattice.JointGrade.Chains.reconstruct`).
-- Rank recovery (`Core.Against.rank-eq`): the flag profile and the HN profile have the same
-- `rankGE t` for every t, by telescoping `val` over each prefix (`HN.TypeRank.tele`).
-- Hence `normalize-pF`: the normal form of the flag profile is the HN profile
-- (`HN.TypeRank.rankGE-injective`).
-- Lean: no direct counterpart found; related polygon statements are in
-- google-deepmind-formal-papers/PaperLib/AlgebraicGeometry/Arakelov/CurveSlopeAsymptotic/HarderNarasimhanPolygon.lean.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.VariationalCharacterization {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as NP using (+-cancelʳ-≡; ≤-refl; ≤-trans; <⇒≤; _≤?_; m≤n⇒m<n∨m≡n)
open import Data.Integer.Base using (ℤ; +_; _+_; 0ℤ) renaming (suc to ℤsuc; _≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ZP using (≤-trans; <-≤-trans; ≤-<-trans) 
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; val-cong)
open import Lattice.JointGrade using (rect)
import Lattice.JointGrade as JG
import Finite.SumN
open import Finite.SumN using (sumN)
import Data.Nat.Solver
import HN.Series L as Ser
import HN.Flag L as FL
import HN.Objective L as Obj
import HN.Variational L as Var
import HN.GradeOrder L as GO
import HN.FlagProfile L as FP
import HN.TypeNormalForm as TN
import HN.TypeRank as TR
open import Data.List.Base using (applyUpTo)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (_∸_)

------------------------------------------------------------------------
-- Generic part

sumN-zero : ∀ n (t : ℕ → ℕ) → (∀ j → j <ₙ n → t j ≡ 0) → sumN n t ≡ 0
sumN-zero zero t z = PE.refl
sumN-zero (suc n) t z = PE.trans (PE.cong (_+ₙ t n) (sumN-zero n t (λ j j<n → z j (<⇒≤ (ℕ.s≤s j<n)))))
                                  (z n ≤-refl)

-- Terms past q vanish: the sum over [0,n) is the sum over [0,q).
sumN-tail : ∀ n q (t : ℕ → ℕ) → q ≤ₙ n → (∀ j → q ≤ₙ j → j <ₙ n → t j ≡ 0) → sumN n t ≡ sumN q t
sumN-tail zero q t q≤n z = PE.cong (λ k → sumN k t) (PE.sym (NP.n≤0⇒n≡0 q≤n))
sumN-tail (suc n) q t q≤n z with q ≤? n
... | yes q≤n′ = PE.trans (PE.cong (sumN n t +ₙ_) (z n q≤n′ ≤-refl))
                   (PE.trans (NP.+-identityʳ _) (sumN-tail n q t q≤n′ (λ j qj jn → z j qj (<⇒≤ (ℕ.s≤s jn)))))
... | no q≰n = PE.cong (λ k → sumN k t) (PE.sym (NP.≤-antisym q≤n (NP.≮⇒≥ (λ n<q → q≰n (ℕ.s≤s⁻¹ n<q)))))

module _ (m : ℕ → ℕ → ℕ) (len nq p q : ℕ) (p≤len : p ≤ₙ len) (q≤nq : q ≤ₙ nq)
         (vanish₁ : ∀ i j → i <ₙ p → q ≤ₙ j → j <ₙ nq → m i j ≡ 0)
         (vanish₂ : ∀ i j → p ≤ₙ i → i <ₙ len → j <ₙ q → m i j ≡ 0) where

  zero-rect : (rect m p nq ≡ rect m p q) × (rect m len q ≡ rect m p q)
  zero-rect = sumN-cong′ , rows
    where
    sumN-cong′ : rect m p nq ≡ rect m p q
    sumN-cong′ = Finite.SumN.sumN-cong p (λ i i<p → sumN-tail nq q (m i) q≤nq (λ j qj jn → vanish₁ i j i<p qj jn))
    rows : rect m len q ≡ rect m p q
    rows = sumN-tail len p (λ i → sumN q (m i)) p≤len
             (λ i pi il → sumN-zero q (m i) (λ j jq → vanish₂ i j pi il jq))

------------------------------------------------------------------------
-- Lattice part: equal cut sums force C p ≈ F q.

module Cut (V : Valuation) (strict : Strict V) (C F : ℕ → A)
           (C↑ : ∀ i → C i ≤ C (suc i)) (F↑ : ∀ j → F j ≤ F (suc j))
           (B : A) (len nq : ℕ)
           (F0≤C0 : F 0 ≤ C 0) (C0≤F : ∀ j → C 0 ≤ F j) (C0≤C : ∀ i → C 0 ≤ C i)
           (C≤B : ∀ i → C i ≤ B) (F≤B : ∀ j → F j ≤ B)
           (B≤Fn : B ≤ F nq) (B≤Cl : B ≤ C len) where
  open Valuation V
  m : ℕ → ℕ → ℕ
  m = JG.Chains.m L V C F C↑ F↑
  r : ℕ → ℕ → ℕ
  r = JG.Chains.r L V C F C↑ F↑
  reconstruct : ∀ p q → rect m p q +ₙ r p 0 +ₙ r 0 q ≡ r p q +ₙ r 0 0
  reconstruct = JG.Chains.reconstruct L V C F C↑ F↑

  meet-≥ : ∀ {x y} → y ≤ x → val (x ∧ y) ≡ val y
  meet-≥ y≤x = NP.≤-antisym (val-mono (x∧y≤y _ _)) (val-mono (∧-greatest y≤x refl))

  meet-≤ : ∀ {x y} → x ≤ y → val (x ∧ y) ≡ val x
  meet-≤ x≤y = NP.≤-antisym (val-mono (x∧y≤x _ _)) (val-mono (∧-greatest refl x≤y))

  -- rect m p q + val (C 0) = val (C p ∧ F q)
  rect-val : ∀ p q → rect m p q +ₙ val (C 0) ≡ val (C p ∧ F q)
  rect-val p q = +-cancelʳ-≡ (val (F 0)) _ _ (PE.trans swap (PE.trans lhs′ (PE.cong (_+ₙ val (F 0)) PE.refl)))
    where
    e₁ : r p 0 ≡ val (F 0)
    e₁ = meet-≥ (trans F0≤C0 (C0≤C p))
    e₂ : r 0 q ≡ val (C 0)
    e₂ = meet-≤ (C0≤F q)
    e₃ : r 0 0 ≡ val (F 0)
    e₃ = meet-≥ F0≤C0
    swap : (rect m p q +ₙ val (C 0)) +ₙ val (F 0) ≡ (rect m p q +ₙ val (F 0)) +ₙ val (C 0)
    swap = Data.Nat.Solver.+-*-Solver.solve 3 (λ x y z → (x :+ y) :+ z := (x :+ z) :+ y) PE.refl (rect m p q) (val (C 0)) (val (F 0))
      where open Data.Nat.Solver.+-*-Solver
    lhs′ : (rect m p q +ₙ val (F 0)) +ₙ val (C 0) ≡ r p q +ₙ val (F 0)
    lhs′ = PE.trans (PE.cong₂ _+ₙ_ (PE.cong (rect m p q +ₙ_) (PE.sym e₁)) (PE.sym e₂))
             (PE.trans (reconstruct p q) (PE.cong (r p q +ₙ_) e₃))

  -- Equal cut sums give C p ≈ F q.
  cut-≈ : ∀ p q → p ≤ₙ len → q ≤ₙ nq → rect m p nq ≡ rect m p q → rect m len q ≡ rect m p q → C p ≈ F q
  cut-≈ p q _ _ z₁ z₂ = Eq.trans (Eq.sym A≈) B≈
    where
    v₁ : val (C p ∧ F q) ≡ val (C p)
    v₁ = PE.trans (PE.sym (rect-val p q)) (PE.trans (PE.sym (PE.cong (_+ₙ val (C 0)) z₁))
           (PE.trans (rect-val p nq) (meet-≤ (trans (C≤B p) B≤Fn))))
    v₂ : val (C p ∧ F q) ≡ val (F q)
    v₂ = PE.trans (PE.sym (rect-val p q)) (PE.trans (PE.sym (PE.cong (_+ₙ val (C 0)) z₂))
           (PE.trans (rect-val len q) (meet-≥ (trans (F≤B q) B≤Cl))))
    A≈ : (C p ∧ F q) ≈ C p
    A≈ = strict (x∧y≤x _ _) v₁
    B≈ : (C p ∧ F q) ≈ F q
    B≈ = strict (x∧y≤y _ _) v₂

-- Non-increasing grades: the steps of grade ≥ t form a prefix.
module _ where
  open import Data.Nat.Base using (z≤n; s≤s)
  open import Data.Integer.Properties using (≤-total; ≤-refl; <⇒≤; ≰⇒>)
  open import Relation.Nullary using (¬_)

  below-first : ∀ (gg : ℕ → ℤ) n → (∀ i → suc i <ₙ n → gg (suc i) ≤ᶻ gg i) →
                ∀ i → i <ₙ n → gg i ≤ᶻ gg 0
  below-first gg n desc zero _ = ZP.≤-refl
  below-first gg (suc n) desc (suc i) (s≤s i<n) =
    ZP.≤-trans (desc i (s≤s i<n)) (below-first gg (suc n) desc i (NP.≤-trans (NP.n≤1+n _) (s≤s i<n)))

  prefix-cut : ∀ (gg : ℕ → ℤ) n → (∀ i → suc i <ₙ n → gg (suc i) ≤ᶻ gg i) → ∀ t →
               Σ ℕ (λ p → p ≤ₙ n × (∀ i → i <ₙ p → t ≤ᶻ gg i) × (∀ i → p ≤ₙ i → i <ₙ n → gg i <ᶻ t))
  prefix-cut gg zero desc t = 0 , z≤n , (λ i ()) , (λ i _ ())
  prefix-cut gg (suc n) desc t with t ZP.≤? gg 0
  ... | no ¬t≤ = 0 , z≤n , (λ i ()) , (λ i _ i<n → ≤-<-trans (below-first gg (suc n) desc i i<n) (ZP.≰⇒> ¬t≤))
  ... | yes t≤ with prefix-cut (λ i → gg (suc i)) n (λ i → desc (suc i) ∘ s≤s) t
    where open import Function.Base using (_∘_)
  ... | p , p≤n , lo , hi = suc p , s≤s p≤n , lo′ , hi′
    where
    lo′ : ∀ i → i <ₙ suc p → t ≤ᶻ gg i
    lo′ zero _ = t≤
    lo′ (suc i) (s≤s i<p) = lo i i<p
    hi′ : ∀ i → suc p ≤ₙ i → i <ₙ suc n → gg i <ᶻ t
    hi′ (suc i) (s≤s p≤i) (s≤s i<n) = hi i p≤i i<n

-- Non-increasing grades are antitone.
anti : ∀ (gg : ℕ → ℤ) n → (∀ i → suc i <ₙ n → gg (suc i) ≤ᶻ gg i) →
       ∀ i j → i ≤ₙ j → j <ₙ n → gg j ≤ᶻ gg i
anti gg n desc zero j _ j<n = below-first gg n desc j j<n
anti gg (suc n) desc (suc i) (suc j) (ℕ.s≤s i≤j) (ℕ.s≤s j<n) =
  anti (λ k → gg (suc k)) n (λ k k<n → desc (suc k) (ℕ.s≤s k<n)) i j i≤j j<n

-- Profiles with antitone grades are non-increasing.
all-le : ∀ (r : ℕ → ℕ) (gg : ℕ → ℤ) n c → (∀ i → i <ₙ n → gg i ≤ᶻ c) →
         All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ c) (applyUpTo (λ i → r i , gg i) n)
all-le r gg zero c h = All.[]
all-le r gg (suc n) c h = h 0 (ℕ.s≤s ℕ.z≤n) All.∷ all-le (λ i → r (suc i)) (λ i → gg (suc i)) n c (λ i i<n → h (suc i) (ℕ.s≤s i<n))

nonInc-up : ∀ (r : ℕ → ℕ) (gg : ℕ → ℤ) n → (∀ i j → i ≤ₙ j → j <ₙ n → gg j ≤ᶻ gg i) →
            TR.NonInc (applyUpTo (λ i → r i , gg i) n)
nonInc-up r gg zero h = TR.[]
nonInc-up r gg (suc n) h =
  all-le (λ i → r (suc i)) (λ i → gg (suc i)) n (gg 0) (λ i i<n → h 0 (suc i) ℕ.z≤n (ℕ.s≤s i<n))
  TR.∷ nonInc-up (λ i → r (suc i)) (λ i → gg (suc i)) n (λ i j i≤j j<n → h (suc i) (suc j) (ℕ.s≤s i≤j) (ℕ.s≤s j<n))

module Core (V : Valuation) (strict : Strict V)
            (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y) (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y))
            {a b : A} where
  open Valuation V
  module S = Ser.Core V strict D D-cong D-super
  module F = FL.Core V strict D D-cong D-super
  module G = GO.Core V strict D D-cong D-super
  module FPc = FP.Core V strict D D-cong D-super
  module Vr = Var.Core V strict D D-cong D-super {a} {b}

  module Against (h : S.HN a b) (Fc : ℕ → A) (Fup : ∀ j → Fc j ≤ Fc (suc j)) (nq : ℕ) (g : ℕ → ℤ)
                 (Flo : ∀ j → a ≤ Fc j) (Fhi : ∀ j → Fc j ≤ b) (F0 : Fc 0 ≤ a) (Fn : b ≤ Fc nq)
                 (desc : ∀ k → g (suc k) ≤ᶻ g k) where
    module VA = Vr.Against h Fc Fup nq g Flo Fhi F0 Fn desc
    open VA using (J; JH)

    -- For every threshold t there are p ≤ len and q ≤ nq such that the HN prefix C_p and the
    -- flag prefix F_q (the steps of grade ≥ t) are equal.
    private
      module K = Cut V strict (F.chainH h) Fc (F.chain-up h) Fup b (F.lenH h) nq F0 Flo (F.chain-lo h)
                     (F.chain-hi h) Fhi Fn (F.chain-end h)

      clash : ∀ (t x y : ℤ) → t ≤ᶻ x → y <ᶻ t → x ≡ y → ⊥
      clash t x .x t≤x y<t PE.refl = ZP.<-irrefl PE.refl (≤-<-trans t≤x y<t)

      cut-at : J ≤ᶻ JH → ∀ t p q → p ≤ₙ F.lenH h → q ≤ₙ nq →
               (∀ i → i <ₙ p → t ≤ᶻ F.gradeH h i) → (∀ i → p ≤ₙ i → i <ₙ F.lenH h → F.gradeH h i <ᶻ t) →
               (∀ j → j <ₙ q → t ≤ᶻ g j) → (∀ j → q ≤ₙ j → j <ₙ nq → g j <ᶻ t) →
               F.chainH h p ≈ Fc q
      cut-at le t p q p≤len q≤nq loH hiH loF hiF = K.cut-≈ p q p≤len q≤nq (proj₁ zr) (proj₂ zr)
        where
        v₁ : ∀ i j → i <ₙ p → q ≤ₙ j → j <ₙ nq → VA.P.mt i j ≡ 0
        v₁ i j i<p q≤j j<nq = [ (λ z → z) , (λ e → ⊥-elim (clash t _ _ (loH i i<p) (hiF j q≤j j<nq) e)) ]′
                                (VA.grades-match le i j (NP.<-≤-trans i<p p≤len) j<nq)
        v₂ : ∀ i j → p ≤ₙ i → i <ₙ F.lenH h → j <ₙ q → VA.P.mt i j ≡ 0
        v₂ i j p≤i i<len j<q = [ (λ z → z) , (λ e → ⊥-elim (clash t _ _ (loF j j<q) (hiH i p≤i i<len) (PE.sym e))) ]′
                                (VA.grades-match le i j i<len (NP.<-≤-trans j<q q≤nq))
        zr : (rect VA.P.mt p nq ≡ rect VA.P.mt p q) × (rect VA.P.mt (F.lenH h) q ≡ rect VA.P.mt p q)
        zr = zero-rect VA.P.mt (F.lenH h) nq p q p≤len q≤nq v₁ v₂

      cut-from : J ≤ᶻ JH → ∀ t →
                 Σ ℕ (λ p → p ≤ₙ F.lenH h × (∀ i → i <ₙ p → t ≤ᶻ F.gradeH h i) × (∀ i → p ≤ₙ i → i <ₙ F.lenH h → F.gradeH h i <ᶻ t)) →
                 Σ ℕ (λ q → q ≤ₙ nq × (∀ j → j <ₙ q → t ≤ᶻ g j) × (∀ j → q ≤ₙ j → j <ₙ nq → g j <ᶻ t)) →
                 Σ ℕ (λ p → Σ ℕ (λ q → p ≤ₙ F.lenH h × q ≤ₙ nq × F.chainH h p ≈ Fc q))
      cut-from le t (p , p≤len , loH , hiH) (q , q≤nq , loF , hiF) =
        p , q , p≤len , q≤nq , cut-at le t p q p≤len q≤nq loH hiH loF hiF

    cut-equal : J ≤ᶻ JH → ∀ t → Σ ℕ (λ p → Σ ℕ (λ q →
                  p ≤ₙ F.lenH h × q ≤ₙ nq × F.chainH h p ≈ Fc q))
    cut-equal le t = cut-from le t (prefix-cut (F.gradeH h) (F.lenH h) (G.grade-desc h) t)
                                   (prefix-cut g nq (λ k _ → desc k) t)

    -- Every HN breakpoint C_i is a flag breakpoint: C_i ≈ F_q for some q.  The HN steps of
    -- grade ≥ gradeH (i-1) are exactly the first i steps, by strict decrease.
    breakpoint-cut : J ≤ᶻ JH → ∀ i → i ≤ₙ F.lenH h → Σ ℕ (λ q → q ≤ₙ nq × F.chainH h i ≈ Fc q)
    breakpoint-cut le zero _ with prefix-cut g nq (λ k _ → desc k) (ℤsuc (F.gradeH h 0))
    ... | q , q≤nq , loF , hiF = q , q≤nq ,
          cut-at le (ℤsuc (F.gradeH h 0)) 0 q ℕ.z≤n q≤nq (λ _ ()) (λ i _ i<len → ≤-<-trans (below-first (F.gradeH h) (F.lenH h) (G.grade-desc h) i i<len) (ZP.suc[i]≤j⇒i<j ZP.≤-refl)) loF hiF
    breakpoint-cut le (suc k) sk≤len with prefix-cut g nq (λ k _ → desc k) (F.gradeH h k)
    ... | q , q≤nq , loF , hiF = q , q≤nq ,
          cut-at le (F.gradeH h k) (suc k) q sk≤len q≤nq
            (λ i i<sk → anti (F.gradeH h) (F.lenH h) (G.grade-desc h) i k (NP.≤-pred i<sk) sk≤len)
            (λ i sk≤i i<len → ≤-<-trans (anti (F.gradeH h) (F.lenH h) (G.grade-desc h) (suc k) i sk≤i i<len)
                                         (FPc.grade-desc< h k (NP.≤-trans (ℕ.s≤s sk≤i) i<len)))
            loF hiF

    -- Step 3 and 4: the flag profile has the HN rank above every threshold, hence
    -- its normal form is the HN profile.
    pF : TN.Profile
    pF = applyUpTo (λ j → val (Fc (suc j)) ∸ val (Fc j) , g j) nq

    private
      rank-eq-from : J ≤ᶻ JH → ∀ t →
        Σ ℕ (λ p → p ≤ₙ F.lenH h × (∀ i → i <ₙ p → t ≤ᶻ F.gradeH h i) × (∀ i → p ≤ₙ i → i <ₙ F.lenH h → F.gradeH h i <ᶻ t)) →
        Σ ℕ (λ q → q ≤ₙ nq × (∀ j → j <ₙ q → t ≤ᶻ g j) × (∀ j → q ≤ₙ j → j <ₙ nq → g j <ᶻ t)) →
        TR.rankGE t pF ≡ TR.rankGE t (FPc.profile h)
      rank-eq-from le t (p , p≤len , loH , hiH) (q , q≤nq , loF , hiF) =
        +-cancelʳ-≡ (val (F.chainH h 0)) (TR.rankGE t pF) (TR.rankGE t (FPc.profile h))
          (PE.trans (PE.cong (λ x → TR.rankGE t pF +ₙ x) (PE.sym z0))
            (PE.trans eqF (PE.trans (PE.sym (val-cong V e)) (PE.sym eqH))))
      -- the explicit lambdas keep `tele` unifying
        where
        e : F.chainH h p ≈ Fc q
        e = cut-at le t p q p≤len q≤nq loH hiH loF hiF
        z0 : val (Fc 0) ≡ val (F.chainH h 0)
        z0 = val-cong V (antisym F0 (Flo 0))
        eqH = TR.tele (F.lenH h) (λ i → val (F.chainH h i)) (F.gradeH h) t p p≤len (λ i → val-mono (F.chain-up h i)) loH hiH
        eqF = TR.tele nq (λ j → val (Fc j)) g t q q≤nq (λ j → val-mono (Fup j)) loF hiF

    rank-eq : J ≤ᶻ JH → ∀ t → TR.rankGE t pF ≡ TR.rankGE t (FPc.profile h)
    rank-eq le t = rank-eq-from le t (prefix-cut (F.gradeH h) (F.lenH h) (G.grade-desc h) t)
                                     (prefix-cut g nq (λ k _ → desc k) t)

    normalize-pF : J ≤ᶻ JH → TN.normalize pF ≡ FPc.profile h
    normalize-pF le = TR.rankGE-injective (TN.normalize-reduced pF)
      (TR.normalize-nonInc (nonInc-up (λ j → val (Fc (suc j)) ∸ val (Fc j)) g nq (anti g nq (λ k _ → desc k))))
      (FPc.flag-profile-reduced h)
      (nonInc-up (F.rankH h) (F.gradeH h) (F.lenH h) (anti (F.gradeH h) (F.lenH h) (G.grade-desc h)))
      (λ t → PE.trans (TR.normalize-rankGE t pF) (rank-eq le t))
