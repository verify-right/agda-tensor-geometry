{-# OPTIONS --safe --without-K #-}
-- Strict order of the merged rays and non-degeneracy of the sectors of the
-- finite Crofton construction.
--
-- `Strict x y` is 0 < cross x y (Arithmetic.UpperGeometry).
--
-- Theorem `par-scale⁺`.   Upper x, Upper y, cross x y = 0 ⇒ y = c·x with c > 0
--                         (Arithmetic.ParallelMergePer.par-scale, with c ≠ 0).
-- Theorem `dedup-strict`. For a sorted list of Upper rays, `dedup` is strictly
--                         sorted: AllPairs Strict (dedup xs). Merging removes
--                         every pair with cross = 0, and 0 < cross x y,
--                         0 ≤ cross y w give 0 < cross x w (`strict-step`).
-- Theorem `upRays-strict`. AllPairs Strict (upRays sites).
-- Theorem `upRays-two`.   `upRays sites` has two rays x, y with 0 < cross x y:
--                         the axes (1,0), (0,1) are covered by merged rays.
-- Theorem `circle-strict`. Every consecutive pair (A , B) of the closed list
--                         cyc (U ++ −U) has 0 < cross A B.
module Arithmetic.CroftonStrict where

open import Arithmetic.ConvexSplit using (scale)
open import Arithmetic.CroftonCircleList using (lastV; adj-join)
open import Arithmetic.CroftonComplete
  using (cross-self; cross-negˡ; cross-negʳ; cross-neg²; adj-++; mem→SE; mem-++ˡ; rawRays-upper; upRays-upper; upRays-sorted)
open import Arithmetic.CroftonSectors using (adj; cyc; sort; dedup; rawRays; upRays; axes)
open import Arithmetic.CroftonSorted using (SE; dedup-all; dedup-cover; sort-upper; sort-any; dedup-sorted; sort-sorted; cross-anti)
open import Arithmetic.ParallelMergePer using (par-scale)
open import Arithmetic.ProjectionChain using (Vec; cross; neg; Upper; Sorted)
open import Arithmetic.UpperGeometry using (Strict; strict-trans)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; ∃₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (⌊_⌋; Dec; yes; no)
open import Data.Bool.Base using (if_then_else_)

pos* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
pos* {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

------------------------------------------------------------------------
-- Parallel Upper rays differ by a positive factor

private
  not-upper-zero : ∀ a b → Upper (0ℚ * a , 0ℚ * b) → ⊥
  not-upper-zero a b (inj₁ h) = Q.<-irrefl (sym (Q.*-zeroˡ b)) h
  not-upper-zero a b (inj₂ (_ , h)) = Q.<-irrefl (sym (Q.*-zeroˡ a)) h

  go⁺ : ∀ {x y s} → 0ℚ ≤ s → scale s x ≡ y → Upper y → 0ℚ < s
  go⁺ {x₁ , x₂} {y} {s} 0≤s eq uy with Q.<-cmp 0ℚ s
  ... | tri< h _ _ = h
  ... | tri≈ _ z _ = ⊥-elim (not-upper-zero x₁ x₂ (subst (λ t → Upper (t * x₁ , t * x₂)) (sym z) (subst Upper (sym eq) uy)))
  ... | tri> _ _ h = ⊥-elim (Q.≤⇒≯ 0≤s h)

par-scale⁺ : ∀ {x y} → Upper x → Upper y → cross x y ≡ 0ℚ → ∃ λ c → 0ℚ < c × scale c x ≡ y
par-scale⁺ ux uy c = go (par-scale ux uy c) uy
  where
  go : ∀ {x y} → Data.Product.Base.Σ ℚ (λ s → (0ℚ ≤ s) × (scale s x ≡ y)) → Upper y → ∃ λ c → 0ℚ < c × scale c x ≡ y
  go (s , 0≤s , eq) uy = s , go⁺ {s = s} 0≤s eq uy , eq

------------------------------------------------------------------------
-- Strict order

strict-from-sorted : ∀ {c} → 0ℚ ≤ c → c ≢ 0ℚ → 0ℚ < c
strict-from-sorted {c} h n with Q.<-cmp 0ℚ c
... | tri< p _ _ = p
... | tri≈ _ z _ = ⊥-elim (n (sym z))
... | tri> _ _ p = ⊥-elim (Q.≤⇒≯ h p)

private
  cross-scaleʳ : ∀ x s y → cross x (scale s y) ≡ s * cross x y
  cross-scaleʳ (x₁ , x₂) s (y₁ , y₂) = go x₁ x₂ s y₁ y₂
    where go : ∀ x₁ x₂ s y₁ y₂ → x₁ * (s * y₂) - x₂ * (s * y₁) ≡ s * (x₁ * y₂ - x₂ * y₁)
          go = solve-∀

-- 0 < cross x y and 0 ≤ cross y w give 0 < cross x w.
strict-step : ∀ {x y w} → Upper x → Upper y → Upper w → Strict x y → Sorted y w → Strict x w
strict-step {x} {y} {w} ux uy uw sxy syw with Q.<-cmp 0ℚ (cross y w)
... | tri< p _ _ = strict-trans ux uy uw sxy p
... | tri≈ _ z _ = par-case (par-scale⁺ uy uw (sym z))
  where
  par-case : ∃ (λ c → 0ℚ < c × scale c y ≡ w) → Strict x w
  par-case (c , 0<c , eq) = subst (λ v → 0ℚ < cross x v) eq
    (subst (0ℚ <_) (sym (cross-scaleʳ x c y)) (pos* 0<c sxy))
... | tri> _ _ p = ⊥-elim (Q.≤⇒≯ syw p)

lift-strict : ∀ {x y zs} → Upper x → Upper y → All Upper zs → Strict x y → All (Sorted y) zs → All (Strict x) zs
lift-strict ux uy []         sxy []         = []
lift-strict ux uy (uw ∷ uzs) sxy (s ∷ ss)   = strict-step ux uy uw sxy s ∷ lift-strict ux uy uzs sxy ss

dedup-strict : ∀ {xs} → All Upper xs → AllPairs Sorted xs → AllPairs Strict (dedup xs)
dedup-strict []                 []          = []
dedup-strict (ux ∷ []) (_ ∷ [])             = [] ∷ []
dedup-strict {x ∷ y ∷ zs} (ux ∷ ut@(uy ∷ uzs)) (sx ∷ st@(sy ∷ szs)) =
  go {x} {y} {zs} (cross x y Q.≟ 0ℚ) ux ut sx sy st
  where
  go : ∀ {x y zs} (d : Dec (cross x y ≡ 0ℚ)) → Upper x → All Upper (y ∷ zs) →
       All (Sorted x) (y ∷ zs) → All (Sorted y) zs → AllPairs Sorted (y ∷ zs) →
       AllPairs Strict (if ⌊ d ⌋ then dedup (y ∷ zs) else x ∷ dedup (y ∷ zs))
  go {x} {y} {zs} (yes _) ux ut sx sy st = dedup-strict {y ∷ zs} ut st
  go {x} {y} {zs} (no n) ux ut@(uy ∷ uzs) sx@(sxy ∷ _) sy st =
    dedup-all {Strict x} {y ∷ zs} (sxy′ ∷ lift-strict {x} {y} {zs} ux uy uzs sxy′ sy) ∷ dedup-strict {y ∷ zs} ut st
    where sxy′ : Strict x y
          sxy′ = strict-from-sorted sxy n

upRays-strict : ∀ sites → AllPairs Strict (upRays sites)
upRays-strict sites = dedup-strict (sort-upper (rawRays-upper sites)) (sort-sorted (rawRays-upper sites))

------------------------------------------------------------------------
-- Two non-parallel rays: the axes are covered by merged rays

open import Arithmetic.CroftonComplete using (witness)
open import Arithmetic.CroftonSectors using ()

cover-raw : ∀ sites {m : Vec} → m ∈ rawRays sites → ∃ λ m′ → m′ ∈ upRays sites × SE m m′
cover-raw sites {m} mem = witness cov
  where
  cov : Any (SE m) (upRays sites)
  cov = dedup-cover {m} {sort (rawRays sites)} (sort-upper (rawRays-upper sites))
          (sort-any {SE m} {rawRays sites} (mem→SE {m} {rawRays sites} mem))

-- A ray covered by x is parallel to x (evaluate SE at a = x).
se-zero : ∀ {m x} → SE m x → cross m x ≡ 0ℚ
se-zero {m} {x} se = Q.≤-antisym (proj₂ (se x) (Q.≤-reflexive (cross-self x))) (proj₁ (se x) (Q.≤-reflexive (sym (cross-self x))))

private
  two-pos : ∀ x y → Upper x → Upper y → cross (1ℚ , 0ℚ) x ≡ 0ℚ → cross (0ℚ , 1ℚ) y ≡ 0ℚ → Strict x y
  two-pos (x₁ , x₂) (y₁ , y₂) ux uy h₁ h₂ = go x₂≡0 y₁≡0 (pos* (x₁>0 ux) (y₂>0 uy))
    where
    l₁ : ∀ x₁ x₂ → 1ℚ * x₂ - 0ℚ * x₁ ≡ x₂
    l₁ = solve-∀
    l₂ : ∀ y₁ y₂ → y₁ ≡ - (0ℚ * y₂ - 1ℚ * y₁)
    l₂ = solve-∀
    x₂≡0 : x₂ ≡ 0ℚ
    x₂≡0 = trans (sym (l₁ x₁ x₂)) h₁
    y₁≡0 : y₁ ≡ 0ℚ
    y₁≡0 = trans (l₂ y₁ y₂) (cong -_ h₂)
    x₁>0 : Upper (x₁ , x₂) → 0ℚ < x₁
    x₁>0 (inj₁ h)        = ⊥-elim (Q.<-irrefl (sym x₂≡0) h)
    x₁>0 (inj₂ (_ , h))  = h
    y₂>0 : Upper (y₁ , y₂) → 0ℚ < y₂
    y₂>0 (inj₁ h)        = h
    y₂>0 (inj₂ (_ , h))  = ⊥-elim (Q.<-irrefl (sym y₁≡0) h)
    l₃ : ∀ x₁ y₂ x₂ y₁ → x₂ ≡ 0ℚ → y₁ ≡ 0ℚ → 0ℚ < x₁ * y₂ → 0ℚ < x₁ * y₂ - x₂ * y₁
    l₃ x₁ y₂ .0ℚ .0ℚ refl refl p = subst (0ℚ <_) (sym (l₄ x₁ y₂)) p
      where l₄ : ∀ a b → a * b - 0ℚ * 0ℚ ≡ a * b
            l₄ = solve-∀
    go : x₂ ≡ 0ℚ → y₁ ≡ 0ℚ → 0ℚ < x₁ * y₂ → Strict (x₁ , x₂) (y₁ , y₂)
    go a b p = l₃ x₁ y₂ x₂ y₁ a b p

upRays-two : ∀ sites → ∃₂ λ x y → x ∈ upRays sites × y ∈ upRays sites × Strict x y
upRays-two sites = x , y , mx , my , two-pos x y ux uy (se-zero {1ℚ , 0ℚ} {x} sx) (se-zero {0ℚ , 1ℚ} {y} sy)
  where
  cx : ∃ λ m′ → m′ ∈ upRays sites × SE (1ℚ , 0ℚ) m′
  cx = cover-raw sites {1ℚ , 0ℚ} (here refl)
  cy : ∃ λ m′ → m′ ∈ upRays sites × SE (0ℚ , 1ℚ) m′
  cy = cover-raw sites {0ℚ , 1ℚ} (there (here refl))
  x y : Vec
  x = proj₁ cx
  y = proj₁ cy
  mx = proj₁ (proj₂ cx)
  my = proj₁ (proj₂ cy)
  sx = proj₂ (proj₂ cx)
  sy = proj₂ (proj₂ cy)
  ux : Upper x
  ux = All.lookup (upRays-upper sites) mx
  uy : Upper y
  uy = All.lookup (upRays-upper sites) my

------------------------------------------------------------------------
-- Strict sectors of the closed circle list

SP : Vec × Vec → Set
SP p = 0ℚ < cross (proj₁ p) (proj₂ p)

mem-last : ∀ x xs → lastV x xs ∈ (x ∷ xs)
mem-last x []       = here refl
mem-last x (y ∷ ys) = there (mem-last y ys)

-- two non-parallel rays in a strictly sorted list: head and last are strictly ordered
strict-head-last : ∀ f us {x y} → AllPairs Strict (f ∷ us) → x ∈ (f ∷ us) → y ∈ (f ∷ us) → Strict x y →
  Strict f (lastV f us)
strict-head-last f []        {x} {y} _ (here refl) (here refl) s = ⊥-elim (Q.<-irrefl (sym (cross-self x)) s)
strict-head-last f []        _ (here refl) (there ()) _
strict-head-last f []        _ (there ()) _ _
strict-head-last f (u ∷ us) (sf ∷ _) _ _ _ = All.lookup sf (mem-last u us)

strict-snoc : ∀ x xs t → AllPairs Strict (x ∷ xs) → Strict (lastV x xs) t → All SP (adj ((x ∷ xs) ++ t ∷ []))
strict-snoc x []       t _            s = s ∷ []
strict-snoc x (y ∷ ys) t (sx ∷ sxs)   s = All.head sx ∷ strict-snoc y ys t sxs s

lastV-neg : ∀ x xs → lastV (neg x) (map neg xs) ≡ neg (lastV x xs)
lastV-neg x []       = refl
lastV-neg x (y ∷ ys) = lastV-neg y ys

all-neg-strict : ∀ {x ys} → All (Strict x) ys → All (Strict (neg x)) (map neg ys)
all-neg-strict {x} {[]}     []       = []
all-neg-strict {x} {y ∷ ys} (s ∷ ss) = subst (0ℚ <_) (sym (cross-neg² x y)) s ∷ all-neg-strict {x} {ys} ss

ap-neg-strict : ∀ {xs} → AllPairs Strict xs → AllPairs Strict (map neg xs)
ap-neg-strict {[]}     []       = []
ap-neg-strict {x ∷ xs} (a ∷ as) = all-neg-strict {x} {xs} a ∷ ap-neg-strict {xs} as

private
  nn : ∀ c → - (- c) ≡ c
  nn = solve-∀

circle-strict : ∀ f us → AllPairs Strict (f ∷ us) → Strict f (lastV f us) →
  All SP (adj (((f ∷ us) ++ map neg (f ∷ us)) ++ f ∷ []))
circle-strict f us ap s =
  subst (λ L → All SP (adj L)) (sym (++-assoc (f ∷ us) (map neg (f ∷ us)) (f ∷ [])))
    (adj-++ {SP} {f ∷ us} {neg f} {map neg us ++ f ∷ []} part₁ part₂)
  where
  l = lastV f us
  s₁ : Strict l (neg f)
  s₁ = subst (0ℚ <_) (sym (cross-negʳ l f)) s
  s₂ : Strict (lastV (neg f) (map neg us)) f
  s₂ = subst (λ v → 0ℚ < cross v f) (sym (lastV-neg f us))
         (subst (0ℚ <_) (sym (trans (cross-negˡ l f) (trans (cong -_ (cross-anti f l)) (nn (cross f l))))) s)
  part₁ : All SP (adj ((f ∷ us) ++ neg f ∷ []))
  part₁ = strict-snoc f us (neg f) ap s₁
  part₂ : All SP (adj (neg f ∷ (map neg us ++ f ∷ [])))
  part₂ = strict-snoc (neg f) (map neg us) f (ap-neg-strict ap) s₂
