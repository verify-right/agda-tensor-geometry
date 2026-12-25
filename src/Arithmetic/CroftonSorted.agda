{-# OPTIONS --safe --without-K #-}
-- Sortedness of the ray list of the finite Crofton construction.
--
-- Exports (all for `Arithmetic.CroftonSectors`)
--   sort-sorted : All Upper xs → AllPairs Sorted (sort xs)
--   sort-upper  : All Upper xs → All Upper (sort xs)
--   sort-any    : Any P xs → Any P (sort xs)
--   dedup-sorted: AllPairs Sorted xs → AllPairs Sorted (dedup xs)
--   dedup-all   : All P xs → All P (dedup xs)
--   SE m x, dedup-cover : a ray m covered by a ray x of the list keeps its
--                         sign pattern ⟨cross m ·⟩ after merging parallel rays.
--
-- `Sorted x y` is 0 ≤ cross x y, the counterclockwise order on `Upper`
-- (transitive by Arithmetic.AngularOrder.sorted-trans, total since
-- cross y x = − cross x y). The proofs are generic: the Boolean tests of the
-- construction are split through `Dec` in separate helpers.
module Arithmetic.CroftonSorted where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.CroftonSectors using (insert; sort; dedup; before)
open import Arithmetic.ProjectionChain using (Vec; cross; Upper; Sorted)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (⌊_⌋; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

cross-anti : ∀ x y → cross y x ≡ - cross x y
cross-anti (x₁ , x₂) (y₁ , y₂) = go x₁ x₂ y₁ y₂
  where
  go : ∀ x₁ x₂ y₁ y₂ → y₁ * x₂ - y₂ * x₁ ≡ - (x₁ * y₂ - x₂ * y₁)
  go = solve-∀

0≤neg : ∀ {c} → c ≤ 0ℚ → 0ℚ ≤ - c
0≤neg h = Q.neg-antimono-≤ h

-- ¬ (0 ≤ cross x y) gives Sorted y x.
sorted-flip : ∀ {x y} → (0ℚ ≤ cross x y → ⊥) → Sorted y x
sorted-flip {x} {y} n = subst (0ℚ ≤_) (sym (cross-anti x y)) (0≤neg (Q.<⇒≤ (Q.≰⇒> n)))

------------------------------------------------------------------------
-- Insertion

-- Membership-free helpers: insertion keeps any predicate that holds of the
-- inserted element and of the list.
all-insert : ∀ {P : Vec → Set} {x ys} → P x → All P ys → All P (insert x ys)
all-insert {P} {x} px []         = px ∷ []
all-insert {P} {x} px (py ∷ pys) = go (0ℚ Q.≤? cross x _) py pys
  where
  go : ∀ {y ys} (d : Dec (0ℚ ≤ cross x y)) → P y → All P ys →
       All P (if ⌊ d ⌋ then x ∷ y ∷ ys else y ∷ insert x ys)
  go (yes _) py pys = px ∷ py ∷ pys
  go (no  _) py pys = py ∷ all-insert px pys

any-insert : ∀ {P : Vec → Set} {x ys} → P x ⊎ Any P ys → Any P (insert x ys)
any-insert {P} {x} {[]}     (inj₁ px)        = here px
any-insert {P} {x} {[]}     (inj₂ ())
any-insert {P} {x} {y ∷ ys} h = go (0ℚ Q.≤? cross x y) h
  where
  go : ∀ {y ys} (d : Dec (0ℚ ≤ cross x y)) → P x ⊎ Any P (y ∷ ys) →
       Any P (if ⌊ d ⌋ then x ∷ y ∷ ys else y ∷ insert x ys)
  go (yes _) (inj₁ px)         = here px
  go (yes _) (inj₂ a)          = there a
  go {y} {ys} (no  _) (inj₁ px)         = there (any-insert {P} {x} {ys} (inj₁ px))
  go (no  _) (inj₂ (here py))  = here py
  go {y} {ys} (no  _) (inj₂ (there a))  = there (any-insert {P} {x} {ys} (inj₂ a))

-- Transitivity along a list.
trans-all : ∀ {x y zs} → Upper x → Upper y → All Upper zs → Sorted x y → All (Sorted y) zs → All (Sorted x) zs
trans-all ux uy []         sxy []         = []
trans-all ux uy (uz ∷ uzs) sxy (syz ∷ sys) = sorted-trans ux uy uz sxy syz ∷ trans-all ux uy uzs sxy sys

insert-sorted : ∀ {x ys} → Upper x → All Upper ys → AllPairs Sorted ys → AllPairs Sorted (insert x ys)
insert-sorted ux []          []          = [] ∷ []
insert-sorted {x} ux (uy ∷ uys) (sy ∷ sys) = go (0ℚ Q.≤? cross x _) uy uys sy sys
  where
  go : ∀ {y ys} (d : Dec (0ℚ ≤ cross x y)) → Upper y → All Upper ys →
       All (Sorted y) ys → AllPairs Sorted ys →
       AllPairs Sorted (if ⌊ d ⌋ then x ∷ y ∷ ys else y ∷ insert x ys)
  go {y} (yes h) uy uys sy sys = (h ∷ trans-all ux uy uys h sy) ∷ (sy ∷ sys)
  go {y} {ys} (no  n) uy uys sy sys =
    all-insert {Sorted y} {x} {ys} (sorted-flip {x} {y} n) sy ∷ insert-sorted {x} {ys} ux uys sys

sort-upper : ∀ {xs} → All Upper xs → All Upper (sort xs)
sort-upper []         = []
sort-upper (ux ∷ uxs) = all-insert ux (sort-upper uxs)

sort-sorted : ∀ {xs} → All Upper xs → AllPairs Sorted (sort xs)
sort-sorted []         = []
sort-sorted (ux ∷ uxs) = insert-sorted ux (sort-upper uxs) (sort-sorted uxs)

sort-any : ∀ {P : Vec → Set} {xs} → Any P xs → Any P (sort xs)
sort-any {P} {x ∷ xs} (here px)  = any-insert {P} {x} {sort xs} (inj₁ px)
sort-any {P} {x ∷ xs} (there a)  = any-insert {P} {x} {sort xs} (inj₂ (sort-any a))

------------------------------------------------------------------------
-- Parallel rays have the same sign pattern

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  -- 0 ≤ k·T with k > 0 gives 0 ≤ T.
  pos-cancel : ∀ {k t} → 0ℚ < k → 0ℚ ≤ k * t → 0ℚ ≤ t
  pos-cancel {k} {t} hk h =
    Q.*-cancelˡ-≤-pos k {{positive hk}}
      (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ k)) h)

  idA : ∀ x₁ x₂ y₁ y₂ a₁ a₂ → x₂ * (y₁ * a₂ - y₂ * a₁) ≡ y₂ * (x₁ * a₂ - x₂ * a₁) - a₂ * (x₁ * y₂ - x₂ * y₁)
  idA = solve-∀
  idB : ∀ x₁ x₂ y₁ y₂ a₁ a₂ → x₁ * (y₁ * a₂ - y₂ * a₁) ≡ y₁ * (x₁ * a₂ - x₂ * a₁) - a₁ * (x₁ * y₂ - x₂ * y₁)
  idB = solve-∀

  -- x₁y₂ = x₂y₁ turns the identities into k·T = m·S
  subZ : ∀ {u c} → c ≡ 0ℚ → u - c ≡ u
  subZ refl = Q.+-identityʳ _

  mulZ : ∀ a {c} → c ≡ 0ℚ → a * c ≡ 0ℚ
  mulZ a refl = Q.*-zeroʳ a

  ≥0-sub0 : ∀ {u c} → c ≡ 0ℚ → 0ℚ ≤ u → 0ℚ ≤ u - c
  ≥0-sub0 {u} {c} h p = subst (0ℚ ≤_) (sym (subZ {u} h)) p

  y₂≥0 : ∀ {y} → Upper y → 0ℚ ≤ proj₂ y
  y₂≥0 (inj₁ h)          = Q.<⇒≤ h
  y₂≥0 (inj₂ (refl , _)) = Q.≤-refl

  zeroT : ∀ {c d} → c ≡ 0ℚ → d ≡ 0ℚ → c - d ≡ 0ℚ
  zeroT refl refl = Q.+-inverseʳ 0ℚ

-- Weak sign of cross x · transfers to a parallel upper ray y.
par-sign : ∀ {x y} → Upper x → Upper y → cross x y ≡ 0ℚ → ∀ a → 0ℚ ≤ cross x a → 0ℚ ≤ cross y a
par-sign {x₁ , x₂} {y₁ , y₂} (inj₁ 0<x₂) uy c (a₁ , a₂) hS =
  pos-cancel 0<x₂ (subst (0ℚ ≤_) (sym (trans (idA x₁ x₂ y₁ y₂ a₁ a₂) (subZ {c = a₂ * (x₁ * y₂ - x₂ * y₁)} (mulZ a₂ c)))) (nn* (y₂≥0 uy) hS))
par-sign {x₁ , .0ℚ} {y₁ , y₂} (inj₂ (refl , 0<x₁)) uy c (a₁ , a₂) hS = pos-cancel 0<x₁ (subst (0ℚ ≤_)
  (sym (trans (idB x₁ 0ℚ y₁ y₂ a₁ a₂) (subZ {c = a₁ * (x₁ * y₂ - 0ℚ * y₁)} (mulZ a₁ c))))
  (nn* (y₁≥0 uy) hS))
  where
  y₁≥0 : Upper (y₁ , y₂) → 0ℚ ≤ y₁
  y₁≥0 (inj₂ (_ , h)) = Q.<⇒≤ h
  y₁≥0 (inj₁ 0<y₂)    = ⊥-elim (Q.<-irrefl refl (subst (0ℚ <_) (trans (lem x₁ y₁ y₂) c)
      (Q.positive⁻¹ (x₁ * y₂) {{Q.pos*pos⇒pos x₁ {{positive 0<x₁}} y₂ {{positive 0<y₂}}}})))
    where
    lem : ∀ x₁ y₁ y₂ → x₁ * y₂ ≡ x₁ * y₂ - 0ℚ * y₁
    lem = solve-∀

par-sign≤ : ∀ {x y} → Upper x → Upper y → cross x y ≡ 0ℚ → ∀ a → cross x a ≤ 0ℚ → cross y a ≤ 0ℚ
par-sign≤ {x} {y} ux uy c a h =
  subst (_≤ 0ℚ) (nn (cross y a)) (Q.neg-antimono-≤
    (subst (0ℚ ≤_) (crossNeg y a) (par-sign ux uy c (neg' a) (subst (0ℚ ≤_) (sym (crossNeg x a)) (0≤neg h)))))
  where
  neg' : Vec → Vec
  neg' (a₁ , a₂) = - a₁ , - a₂
  crossNeg : ∀ x a → cross x (neg' a) ≡ - cross x a
  crossNeg (x₁ , x₂) (a₁ , a₂) = lem x₁ x₂ a₁ a₂
    where
    lem : ∀ x₁ x₂ a₁ a₂ → x₁ * (- a₂) - x₂ * (- a₁) ≡ - (x₁ * a₂ - x₂ * a₁)
    lem = solve-∀
  nn : ∀ t → - (- t) ≡ t
  nn t = go t where
    go : ∀ t → - (- t) ≡ t
    go = solve-∀

------------------------------------------------------------------------
-- Merging parallel rays

-- x gives information about m: every sign of cross x · forces the same sign of cross m ·.
SE : Vec → Vec → Set
SE m x = ∀ a → (0ℚ ≤ cross x a → 0ℚ ≤ cross m a) × (cross x a ≤ 0ℚ → cross m a ≤ 0ℚ)

SE-refl : ∀ m → SE m m
SE-refl m a = (λ h → h) , (λ h → h)

SE-trans : ∀ {m x y} → SE m x → SE x y → SE m y
SE-trans sx sy a = (λ h → proj₁ (sx a) (proj₁ (sy a) h)) , (λ h → proj₂ (sx a) (proj₂ (sy a) h))

par-SE : ∀ {x y} → Upper x → Upper y → cross x y ≡ 0ℚ → SE x y
par-SE {x} {y} ux uy c a = par-sign uy ux c′ a , par-sign≤ uy ux c′ a
  where c′ : cross y x ≡ 0ℚ
        c′ = trans (cross-anti x y) (cong -_ c)

dedup-all : ∀ {P : Vec → Set} {xs} → All P xs → All P (dedup xs)
dedup-all []                 = []
dedup-all (px ∷ [])          = px ∷ []
dedup-all {P} {x ∷ y ∷ zs} (px ∷ pt@(py ∷ pzs)) = go {P} {x} {y} {zs} (cross x y Q.≟ 0ℚ) px pt
  where
  go : ∀ {P : Vec → Set} {x y zs} (d : Dec (cross x y ≡ 0ℚ)) → P x → All P (y ∷ zs) →
       All P (if ⌊ d ⌋ then dedup (y ∷ zs) else x ∷ dedup (y ∷ zs))
  go (yes _) px pt = dedup-all pt
  go (no  _) px pt = px ∷ dedup-all pt

dedup-sorted : ∀ {xs} → AllPairs Sorted xs → AllPairs Sorted (dedup xs)
dedup-sorted []                = []
dedup-sorted (sx ∷ [])         = [] ∷ []
dedup-sorted {x ∷ y ∷ zs} (sx ∷ st@(sy ∷ szs)) = go {x} {y} {zs} (cross x y Q.≟ 0ℚ) sx st
  where
  go : ∀ {x y zs} (d : Dec (cross x y ≡ 0ℚ)) → All (Sorted x) (y ∷ zs) →
       AllPairs Sorted (y ∷ zs) → AllPairs Sorted (if ⌊ d ⌋ then dedup (y ∷ zs) else x ∷ dedup (y ∷ zs))
  go (yes _) sx st = dedup-sorted st
  go (no  _) sx st = dedup-all sx ∷ dedup-sorted st

dedup-cover : ∀ {m xs} → All Upper xs → Any (SE m) xs → Any (SE m) (dedup xs)
dedup-cover {xs = []} [] ()
dedup-cover {xs = x ∷ []}     (ux ∷ []) a = a
dedup-cover {m} {x ∷ y ∷ zs} (ux ∷ ut@(uy ∷ uzs)) a = go {m} {x} {y} {zs} (cross x y Q.≟ 0ℚ) ux ut a
  where
  go : ∀ {m x y zs} (d : Dec (cross x y ≡ 0ℚ)) → Upper x → All Upper (y ∷ zs) → Any (SE m) (x ∷ y ∷ zs) →
       Any (SE m) (if ⌊ d ⌋ then dedup (y ∷ zs) else x ∷ dedup (y ∷ zs))
  go {m} {x} {y} {zs} (yes c) ux ut@(uy ∷ _) (here p)  = dedup-cover {m} {y ∷ zs} ut (here (SE-trans {m} {x} {y} p (par-SE {x} {y} ux uy c)))
  go {m} {x} {y} {zs} (yes c) ux ut (there a) = dedup-cover {m} {y ∷ zs} ut a
  go (no  _) ux ut (here p)  = here p
  go {m} {x} {y} {zs} (no  _) ux ut (there a) = there (dedup-cover {m} {y ∷ zs} ut a)
