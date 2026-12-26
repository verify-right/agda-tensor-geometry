{-# OPTIONS --safe --without-K #-}
-- The family of saturated sublattices of ℤⁿ as a `SumMeetFamily≈` (hypotheses of `Arithmetic.HNMergeUpTo`).
--
-- Representation. A saturated sublattice F ⊆ ℤⁿ of rank a is presented by a basis matrix B : ℤⁿ × a together with an
-- integral left inverse P (P·B = I). This is the saturation certificate used throughout `Arithmetic.IntersectionBasis`
-- and `Arithmetic.Saturation`: P·B = I holds exactly when the columns of B form a basis of a saturated lattice.
-- Two presentations of the same lattice are different matrices; the family is therefore taken up to mutual span
-- inclusion (`_⊆_`, from `Matrix.SpanSum._⊑_`).
--
-- Operations (functions on presentations).
--   * F ∩ G: the kernel basis W with left inverse M of `Arithmetic.IntersectionBasis.intersection-basis`.
--   * F + G: the saturation of the span of [B_F | B_G], i.e. the basis J of `Arithmetic.Saturation.Split`
--     produced from `Stuhler.IntegerCovolume.supermodular-bases`.
-- Both are saturated by construction (they carry a left inverse).
--
-- Fields proved.
--   * inclusions of F, G into F + G and of F ∩ G into F, G;
--   * `rk-mono`: F ⊆ G ⇒ rank F ≤ rank G (a left inverse of B_F gives one of the coordinate matrix T, with B_F = B_G·T,
--     and `Arithmetic.KernelDimension.independent-≤`);
--   * `rk-add`: rank (F+G) + rank (F∩G) = rank F + rank G. In `Stuhler.IntegerCovolume.supermodular-bases` the bases
--     [W|u], [W|v] have p + q and p + m columns and the saturation of [W|u|v] has p + q + m;
--   * `supermodular`: covol² (F+G) · covol² (F∩G) ≤ covol² F · covol² G (the same theorem, with the rank exposed);
--   * `⊆-rk-eq`: F ⊆ G and rank G ≤ rank F give G ⊆ F. Then B_F = B_G·T with T square and L·T = I for L = P_F·B_G,
--     so T·L = I (`LinearAlgebra.SquareInverse.left⇒right`) and B_G = B_F·L.
-- The remaining field D-pos (covol² B > 0 for a basis B) is the parameter `covol²-pos`.
-- Source: U. Stuhler, Arch. Math. 27 (1976), 604–610; Chen–Yuan, arXiv:2611.28474v2.
module Arithmetic.SaturatedSublattice where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _≤_; _<_; _∸_)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (InSpan; MeetsIn; left-inverse-independent)
open import Matrix.SpanSum ZP.+-*-commutativeRing using (_⊑_; span-product; span-column; span-left; span-right; span-basis; span-join; span-join⁻¹)
open import LinearAlgebra.SquareInverse ZP.+-*-commutativeRing using (left⇒right)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.SumIndependence using (SaturationBasis)
open import Arithmetic.SpanSplit using (split-span)
open import Arithmetic.KernelDimension using (independent-≤)
open import Arithmetic.IntersectionBasis using (IntersectionBasis; intersection-basis; rank-≤)
open import Stuhler.IntegerCovolume using (covol²; supermodular-bases)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Arithmetic.HNMergeUpTo using (SumMeetFamily≈)

------------------------------------------------------------------------
-- Presentations

record Sat (n : ℕ) : Set where
  constructor sat
  field
    rank : ℕ
    B : Matrix n rank
    P : Matrix rank n
    retract : P · B ≋ I

open Sat

infix 4 _⊆_
_⊆_ : ∀ {n} → Sat n → Sat n → Set
F ⊆ G = B F ⊑ B G

covol²ˢ : ∀ {n} → Sat n → ℕ
covol²ˢ F = covol² (B F)

⊆-trans : ∀ {n} {F G H : Sat n} → F ⊆ G → G ⊆ H → F ⊆ H
⊆-trans f g y h = g y (f y h)

------------------------------------------------------------------------
-- Inclusion is a coordinate matrix

-- A ⊑ B: every column of A is an integral combination of the columns of B.
factor : ∀ {n a b} {A : Matrix n a} {B : Matrix n b} → A ⊑ B → ∃ λ (T : Matrix b a) → B · T ≋ A
factor {A = A} {B} h = T , λ i j → proj₂ (col j) i Fin.zero
  where
  col = λ j → h (λ i _ → A i j) (span-column A j)
  T : Matrix _ _
  T k j = proj₁ (col j) k Fin.zero

------------------------------------------------------------------------
-- Rank and equality of rank

rank-⊆ : ∀ {n} {F G : Sat n} → F ⊆ G → rank F ≤ rank G
rank-⊆ {F = F} {G} h with factor {A = B F} {B = B G} h
... | T , e = independent-≤ T (left-inverse-independent {A = T} (P F · B G)
  (≋-trans (·-assoc (P F) (B G) T) (≋-trans (·-cong {A = P F} ≋-refl e) (retract F))))

-- B_J·T = B_F with T square, left inverse L = P_F·B_J: T·L = I, so B_J = B_F·L.
square-back : ∀ {n a b} (BF : Matrix n a) (BJ : Matrix n b) (PF : Matrix a n) (T : Matrix b a) →
  PF · BF ≋ I → BJ · T ≋ BF → b ≤ a → a ≤ b → BJ ⊑ BF
square-back {a = a} {b} BF BJ PF T pf e b≤a a≤b = go (NP.≤-antisym a≤b b≤a)
  where
  go : a ≡ b → BJ ⊑ BF
  go refl = span-product {A = BJ} BF L (≋-trans (≋-sym (·-identityʳ BJ))
    (≋-trans (·-cong {A = BJ} ≋-refl (≋-sym TL)) (≋-trans (≋-sym (·-assoc BJ T L))
      (·-cong {B = L} e ≋-refl))))
    where
    L = PF · BJ
    LT : L · T ≋ I
    LT = ≋-trans (·-assoc PF BJ T) (≋-trans (·-cong {A = PF} ≋-refl e) pf)
    TL : T · L ≋ I
    TL = left⇒right T L LT

⊆-rk-eq : ∀ {n} {F J : Sat n} → F ⊆ J → rank J ≤ rank F → J ⊆ F
⊆-rk-eq {F = F} {J} h le with factor {A = B F} {B = B J} h
... | T , e = square-back (B F) (B J) (P F) T (retract F) e le (rank-⊆ {F = F} {G = J} h)

------------------------------------------------------------------------
-- The saturation of the sum, with its rank

record Join {n a b p} (BU : Matrix n a) (BV : Matrix n b) (W : Matrix n p) : Set where
  field
    r : ℕ
    S : Split (hcat BU BV) r
    rank-eq : r + p ≡ a + b
    super : covol² (Split.J S) * covol² W ≤ covol² BU * covol² BV

join-ranks : ∀ {n a b p} q m → a ≡ p + q → b ≡ p + m →
  (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) → PU · BU ≋ I → PV · BV ≋ I →
  (CU : Matrix a p) (CV : Matrix b p) (W : Matrix n p) (M : Matrix p n) →
  M · W ≋ I → BU · CU ≋ W → BV · CV ≋ W → MeetsIn BU BV W → Join BU BV W
join-ranks {n} {p = p} q m refl refl BU BV PU PV eU eV CU CV W M MW bu bv meet =
  finish (supermodular-bases BU BV CU CV W M MW bu bv
    (left-inverse-independent {A = BU} PU eU) (left-inverse-independent {A = BV} PV eV) meet)
  where
  finish : (∃ λ (u : Matrix n q) → ∃ λ (v : Matrix n m) →
      (∃ λ T → Invertible T × hcat W u ≋ BU · T) × (∃ λ T → Invertible T × hcat W v ≋ BV · T) ×
      ∃ λ (S : SaturationBasis (hcat (hcat W u) v)) →
        covol² (SaturationBasis.J S) * covol² W ≤ covol² BU * covol² BV) →
    Join BU BV W
  finish (u , v , (T , t , eT) , (T′ , t′ , eT′) , S , h) = record
    { r = (p + q) + m
    ; S = split-span
        {A = hcat (hcat W u) v} {B = hcat BU BV}
        (span-join W u v BU BV (span-product {A = hcat W u} BU T eT) (span-product {A = hcat W v} BV T′ eT′))
        (span-join⁻¹ W u v BU BV (span-basis (hcat W u) BU t eT) (span-basis (hcat W v) BV t′ eT′))
        (SaturationBasis.splitting S)
    ; rank-eq = solve 3 (λ p q m → ((p :+ q) :+ m) :+ p := (p :+ q) :+ (p :+ m)) refl p q m
    ; super = h
    }

join : ∀ {n a b} (BU : Matrix n a) (BV : Matrix n b) (PU : Matrix a n) (PV : Matrix b n) →
  PU · BU ≋ I → PV · BV ≋ I → (K : IntersectionBasis BU BV) → Join BU BV (IntersectionBasis.W K)
join {a = a} {b} BU BV PU PV eU eV K = join-ranks (a ∸ kr) (b ∸ kr)
  (sym (NP.m+[n∸m]≡n (rank-≤ BU CU W M kretract factor-U)))
  (sym (NP.m+[n∸m]≡n (rank-≤ BV CV W M kretract factor-V)))
  BU BV PU PV eU eV CU CV W M kretract factor-U factor-V meets
  where open IntersectionBasis K renaming (rank to kr; retract to kretract)

------------------------------------------------------------------------
-- The operations

module Ops {n : ℕ} (F G : Sat n) where
  K : IntersectionBasis (B F) (B G)
  K = intersection-basis (B F) (B G) (P F) (P G) (retract F) (retract G)

  J : Join (B F) (B G) (IntersectionBasis.W K)
  J = join (B F) (B G) (P F) (P G) (retract F) (retract G) K

  join-sat : Sat n
  join-sat = sat (Join.r J) (Split.J (Join.S J)) (Split.P (Join.S J)) (Split.retract (Join.S J))

  meet-sat : Sat n
  meet-sat = sat (IntersectionBasis.rank K) (IntersectionBasis.W K) (IntersectionBasis.M K) (IntersectionBasis.retract K)

  into-sum : B F ⊑ B join-sat × B G ⊑ B join-sat
  into-sum = ⊑-trans′ {X = B F} {Y = hcat (B F) (B G)} {Z = B join-sat} (span-left (B F) (B G)) hcat⊑J
           , ⊑-trans′ {X = B G} {Y = hcat (B F) (B G)} {Z = B join-sat} (span-right (B F) (B G)) hcat⊑J
    where
    ⊑-trans′ : ∀ {p q r′} {X : Matrix n p} {Y : Matrix n q} {Z : Matrix n r′} → X ⊑ Y → Y ⊑ Z → X ⊑ Z
    ⊑-trans′ f g y h = g y (f y h)
    hcat⊑J : hcat (B F) (B G) ⊑ B join-sat
    hcat⊑J = span-product (B join-sat) (Split.F (Join.S J)) (≋-sym (Split.factor (Join.S J)))

  from-meet : B meet-sat ⊑ B F × B meet-sat ⊑ B G
  from-meet = span-product (B F) (IntersectionBasis.CU K) (≋-sym (IntersectionBasis.factor-U K))
            , span-product (B G) (IntersectionBasis.CV K) (≋-sym (IntersectionBasis.factor-V K))

------------------------------------------------------------------------
-- The family

family : ∀ {n} → (∀ (F : Sat n) → 0 < covol²ˢ F) → SumMeetFamily≈ {Sat n} rank covol²ˢ
family {n} pos = record
  { _⊆_ = _⊆_
  ; _+ˢ_ = Ops.join-sat
  ; _∩ˢ_ = Ops.meet-sat
  ; ⊆-trans = λ {F G H} → ⊆-trans {n} {F} {G} {H}
  ; sum-left = λ F G → proj₁ (Ops.into-sum F G)
  ; sum-right = λ F G → proj₂ (Ops.into-sum F G)
  ; meet-left = λ F G → proj₁ (Ops.from-meet F G)
  ; meet-right = λ F G → proj₂ (Ops.from-meet F G)
  ; rk-mono = λ {F G} → rank-⊆ {n} {F} {G}
  ; rk-add = λ F G → Join.rank-eq (Ops.J F G)
  ; D-pos = pos
  ; supermodular = λ F G → Join.super (Ops.J F G)
  ; ⊆-rk-eq = λ {F J} → ⊆-rk-eq {n} {F} {J}
  }
