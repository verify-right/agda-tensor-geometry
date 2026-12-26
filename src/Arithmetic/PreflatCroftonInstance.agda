{-# OPTIONS --safe --without-K #-}

-- An instance of `Arithmetic.Preflat.Over.Preflat` from the finite Crofton price of site lists.
--
--   legs      k + 1 = k′ + 2 ≥ 2, tensors `Arithmetic.PreflatWorld` over ℚ, ordered by restriction
--   Place     Leg → Point: one site of ℚ² per leg, repetitions allowed
--   Hom       Leg → Leg;  y ∘ʰ h = y ∘ h;  push∗ = fibre regrouping (`PreflatPosition.push∗`)
--   Pt        Point
--   carrier   prime-exponent vectors over the fractions of K (`PrimeVecCarrier`), log-cone order
--   price     F y X = ev (price (siteRank y X) (tabulate y)): the Crofton price of the sites of y,
--             where the rank of a prefix of sites is the rank of X across the cut that
--             selects the legs placed on those sites, evaluated by λ(n) (`PrimeVecEvFrac.ev`)
--   wirePlace p q = leg 0 at p, other legs at q;  wireT = ⟨2⟩;
--   len p q   = 0 for p = q, else ‖p − q‖·λ(2), with ‖·‖ the length given by `tl`
--
-- Proved here, with no hypothesis beyond `tl` (total lengths over K):
--   F-zero  `siteRank-zero`, ev of rank-0 terms (`PreflatPriceRank.ev-zero`, λ(0) = 0)
--   mul     `siteRank-⊗`, `ev-mul`  (λ(mn) = λ(m) + λ(n) for m, n ≥ 1)
--   push    `PreflatPricePush.WithTotal.push`  (price deduplication; X nonzero)
--   wire    `PreflatSitePrice.value-dedup`, `CroftonTwoSitePrice.two-site-price-total`
--
-- Proved from the hypothesis `WN : WeightsNonneg`:
--   mono    1 ≤ rank ≤ rank′ termwise (`siteRank-positive`, `siteRank-mono`) and `lam-mono`,
--           which needs every term weight of `price` to satisfy P (nonnegative).
--
-- `WeightsNonneg` is the statement  ∀ sites → All (P ∘ weight) (price (λ _ → 1) sites).
-- It is not proved in this library for arbitrary site lists. It follows from
-- `CroftonWeight.weight-nonneg` once one shows that, for each sector (A , B) of `sectors sites`
-- and consecutive sites p, q of `orderOn (A ⊞ B) sites`, the gap d = q ⊟ p satisfies
-- 0 ≤ ⟨A,d⟩, 0 ≤ ⟨B,d⟩ and 0 < cross A B.
--
-- The rank of a cut of X depends only on the set of sites (`siteRank-set`), which is what
-- `price-dedup` requires. Nonzero tensors are needed by mono, mul and push, as in `Over.Preflat`.
-- This is a model of the Preflat laws over a fixed arity. It is not a theorem about
-- tensor networks: ranks are those of the flattenings of the given tensor.
open import Data.Nat.Base using (ℕ; suc)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (Σ)
import Arithmetic.PreflatPriceRank

module Arithmetic.PreflatCroftonInstance (k′ : ℕ) (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
  (WN : Arithmetic.PreflatPriceRank.WeightsNonneg K E tl) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_; dedupSites)
open import Arithmetic.CroftonSectors using (_⊟_)
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonPrice as CP
open import Arithmetic.FracOrderedGroup using (fracOrdered)
open import Arithmetic.Preflat using (module Over)
open import Arithmetic.PreflatPosition (suc k′)
open import Arithmetic.PreflatPositionLaws (suc k′)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 (suc k′)
  using (world; ⟨_⟩ᵒ; _⊗ᵒ_; _≲ᵒ_; IsZeroᵒ; Obj)
import Arithmetic.PreflatPricePush as PP
import Arithmetic.PreflatSitePrice as SPm
open import Arithmetic.CroftonSectors using (sectors)
open import Data.List.Base using (concatMap)
import Arithmetic.PreflatPriceRank as PR
open import Arithmetic.PreflatSiteRank (suc k′) using (siteRank; member)
import Arithmetic.PrimeVecEv as PEv
open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecCarrier as PC
import Arithmetic.PrimeVecEvFrac as VF
open import Data.Nat.Base using (_*_; _≤_)
open import Data.Product.Base using (_,_; _×_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_; tabulate; filter)
open import Data.List.Properties using (filter-all; filter-none)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.DecPropositional _≟v_ using (_∈?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Nullary.Decidable using (dec-true; dec-false; does; Dec; yes; no)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (_≢_; cong; sym; trans; subst)
import Data.Fin.Base as Fin
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

private
  G = fracOrdered K E
  module V = PV G
  module VC = PC G
  module VM = CommutativeMonoid VC.vecMonoid
  module PPT = PP.WithTotal (suc k′) K E tl
  module RT = PR K E tl
  module SP = SPm.WithTotal (suc k′) K E tl
  module TST = TS.WithTotal K E tl
  fr = CP.fr K E

F : Place Point → Obj → V.Vec
F = PPT.F

F-zero : ∀ y {X} → IsZeroᵒ X → F y X V.≐ V.𝟎
F-zero y {X} z = RT.ev-zero (RT.Tri-price {λ a _ _ → a ≡ 0} (siteRank y X) (siteRank y X) (siteRank y X)
  (λ L → siteRank-zero y L {X} z) (tabulate y))

mul : ∀ y {X Y} → ¬ IsZeroᵒ X → ¬ IsZeroᵒ Y → F y (X ⊗ᵒ Y) V.≐ F y X V.⊕ F y Y
mul y {X} {Y} nx ny = RT.ev-mul (RT.Tri-price {λ a b c → a ≡ b * c × 1 ≤ b × 1 ≤ c}
  (siteRank y (X ⊗ᵒ Y)) (siteRank y X) (siteRank y Y)
  (λ L → siteRank-⊗ y L X Y , siteRank-positive y L {X} nx , siteRank-positive y L {Y} ny) (tabulate y))

mono : ∀ y {X Y} → ¬ IsZeroᵒ X → X ≲ᵒ Y → F y X V.≤v F y Y
mono y {X} {Y} nx r = RT.ev-mono
  (RT.Tri-price {λ a b _ → 1 ≤ a × a ≤ b} (siteRank y X) (siteRank y Y) (siteRank y Y)
    (λ L → siteRank-positive y L {X} nx , siteRank-mono y L {X} {Y} r) (tabulate y))
  (RT.Tri-weights (RT.Tri-price {λ _ _ _ → ⊤} (λ _ → 1) (siteRank y X) (siteRank y X) (λ _ → tt) (tabulate y))
    (WN (tabulate y)))

------------------------------------------------------------------------
-- Wire: leg 0 at p, all other legs at q. The sites are p, q, ..., q.

wirePlace : Point → Point → Place Point
wirePlace p q Fin.zero = p
wirePlace p q (Fin.suc _) = q

wireT : Point → Point → Obj
wireT _ _ = ⟨ 2 ⟩ᵒ

private
  dedup-all : ∀ q xs → All.All (q ≡_) xs → dedupSites (q ∷ xs) ≡ q ∷ []
  dedup-all q [] _ = refl
  dedup-all q (x ∷ xs) (eq All.∷ eqs) = trans
    (cong (λ L → q ∷ filter (λ z → ¬? (q ≟v z)) L) (dedup-all-tail q x xs eq eqs))
    (cong (q ∷_) (filter-none (λ z → ¬? (q ≟v z)) ((λ ne → ne refl) All.∷ All.[])))
    where
    dedup-all-tail : ∀ q x xs → q ≡ x → All.All (q ≡_) xs → dedupSites (x ∷ xs) ≡ q ∷ []
    dedup-all-tail q .q xs refl eqs = dedup-all q xs eqs

  dedup-rep : ∀ n (q : Point) → dedupSites (tabulate {n = suc n} (λ _ → q)) ≡ q ∷ []
  dedup-rep n q = dedup-all q (tabulate {n = n} (λ _ → q)) (AP.tabulate⁺ (λ _ → refl))

  dedup-wire : ∀ {p q} → p ≢ q → dedupSites (tabulate (wirePlace p q)) ≡ p ∷ q ∷ []
  dedup-wire {p} {q} ne = cong (p ∷_) (trans (cong (filter (λ x → ¬? (p ≟v x))) (dedup-rep k′ q))
      (filter-all (λ x → ¬? (p ≟v x)) (ne All.∷ All.[])))

  single-nil : ∀ rk p ss → concatMap (TST.sectorTerms rk (p ∷ [])) ss ≡ []
  single-nil rk p [] = refl
  single-nil rk p (s ∷ ss) = single-nil rk p ss

  price-single : ∀ rk p → TST.price rk (p ∷ []) ≡ []
  price-single rk p = cong (TS.calibrate K E) (single-nil rk p (sectors (p ∷ [])))

-- The geometric length ‖p − q‖ at rank 2 (zero for p = q).
lenD : ∀ p q → Dec (p ≡ q) → V.Vec
lenD p q (yes _) = V.𝟎
lenD p q (no _) = VF.lam K E (fr (proj₁ (tl (p ⊟ q)))) 2

len : Point → Point → V.Vec
len p q = lenD p q (p ≟v q)

private
  member-here : ∀ p → member (p ∷ []) p ≡ true
  member-here p = dec-true (p ∈? (p ∷ [])) (here refl)

  member-other : ∀ {p q} → p ≢ q → member (p ∷ []) q ≡ false
  member-other {p} {q} ne = dec-false (q ∈? (p ∷ [])) λ { (here e) → ne (sym e) ; (there ()) }

  wire-no : ∀ {p q} → (ne : p ≢ q) → F (wirePlace p q) (wireT p q) V.≐ lenD p q (no ne)
  wire-no {p} {q} ne = VM.trans {F y X} {SP.value y X (p ∷ q ∷ [])} {lenD p q (no ne)}
    (subst (λ L → F y X V.≐ SP.value y X L) (dedup-wire ne) (SP.value-dedup y X (tabulate y)))
    (VM.trans {SP.value y X (p ∷ q ∷ [])} {VF.ev K E ((2 , fr ℓ) ∷ [])} {lenD p q (no ne)}
      (VF.ev-≋ K E {TST.price (siteRank y X) (p ∷ q ∷ [])} {(2 , fr ℓ) ∷ []}
        (TST.two-site-price-total (siteRank y X) p q 2 rp rq ne))
      (PEv.ev-singleton G 2 (fr ℓ)))
    where
    y = wirePlace p q
    X = wireT p q
    ℓ = proj₁ (tl (p ⊟ q))
    rp : siteRank y X (p ∷ []) ≡ 2
    rp = siteRank-wire y (p ∷ []) 2 Fin.zero (Fin.suc Fin.zero) (member-here p) (member-other ne)
    rq : siteRank y X (q ∷ []) ≡ 2
    rq = siteRank-wire y (q ∷ []) 2 (Fin.suc Fin.zero) Fin.zero (member-here q) (member-other (λ e → ne (sym e)))

  single-val : ∀ y X p → SP.value y X (p ∷ []) V.≐ V.𝟎
  single-val y X p =
    subst (λ L → PEv.ev G L V.≐ V.𝟎) (sym (price-single (siteRank y X) p)) (VM.refl {V.𝟎})

  wire-yes : ∀ {p q} (e : p ≡ q) → F (wirePlace p q) (wireT p q) V.≐ lenD p q (yes e)
  wire-yes {p} refl = VM.trans {F y X} {SP.value y X (p ∷ [])} {V.𝟎}
    (subst (λ L → F y X V.≐ SP.value y X L) (dedup-all p (tabulate {n = suc k′} (λ _ → p)) (AP.tabulate⁺ (λ _ → refl)))
      (SP.value-dedup y X (tabulate y)))
    (single-val y X p)
    where
    y = wirePlace p p
    X = wireT p p

  wire-dec : ∀ p q (d : Dec (p ≡ q)) → F (wirePlace p q) (wireT p q) V.≐ lenD p q d
  wire-dec p q (yes e) = wire-yes e
  wire-dec p q (no ne) = wire-no ne

wire : ∀ p q → F (wirePlace p q) (wireT p q) V.≐ len p q
wire p q = wire-dec p q (p ≟v q)

------------------------------------------------------------------------
-- The instance

-- Generic in the group, so that the order axioms are applied at a neutral G.
private
  module OverG (G : OrderedAbGroup) where
    open PV G
    open PC G
    module O = Over vecMonoid _≤v_ vec-isPartialOrder ⊕-mono-≤v ⊕-cancelˡ

module O = OverG.O G world (Place Point) Hom Point _∘ʰ_ push∗ wirePlace wireT len

croftonPreflat : O.Preflat
croftonPreflat = record
  { F = F
  ; F-zero = F-zero
  ; mono = mono
  ; mul = mul
  ; push = λ y {X} h nz → PPT.push y {X} h nz
  ; wire = wire
  }
