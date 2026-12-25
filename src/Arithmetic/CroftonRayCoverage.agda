{-# OPTIONS --safe --without-K #-}

-- Adding sites preserves all old ray directions. Reversing the order of
-- a pair negates its normal, which gives the same upper direction.
module Arithmetic.CroftonRayCoverage where

open import Arithmetic.CroftonComplete using
  (cross-self; cross-negˡ; cross-negʳ; kn-nz; kn-mem; rawRays-upper; upRays-upper; upRays-sorted)
open import Arithmetic.CroftonDedupOrder using (dedupSites; _≟v_)
open import Arithmetic.CroftonDiagonalFacts using (⊟-self; ⊟-zero)
open import Arithmetic.CroftonRayAlignment using (Covers; align)
open import Arithmetic.CroftonSectors using
  (_⊟_; J; 0v; isZeroᵇ; isUpperᵇ; toUpper; pairDiffs; keepNonzero; axes; rawRays; sort; upRays)
open import Arithmetic.CroftonSiteCompat using (pair-cases)
open import Arithmetic.CroftonSorted using (cross-anti; SE; SE-refl; SE-trans; par-SE; all-insert; dedup-all)
open import Arithmetic.CroftonStrict using (cover-raw; upRays-strict)
open import Arithmetic.CroftonTwoSitePrice using (⊟-flip)
open import Arithmetic.ProjectionChain using (Vec; cross; neg)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; map; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties
  using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻; ∈-deduplicate⁻; ∈-deduplicate⁺)
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; ∃₂)
open import Data.Rational.Base using (0ℚ; -_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; trans; subst; sym)

private
  normal : Vec → Vec
  normal e = toUpper (J e)

  upper-parallel : ∀ a b → cross a b ≡ 0ℚ → cross (toUpper a) (toUpper b) ≡ 0ℚ
  upper-parallel a b h = flip-left (isUpperᵇ a) (toUpper b) (flip-right (isUpperᵇ b))
    where
    flip-right : ∀ c → cross a (if c then b else neg b) ≡ 0ℚ
    flip-right true = h
    flip-right false = trans (cross-negʳ a b)
      (trans (cross-anti a b) (cong -_ h))
    flip-left : ∀ c v → cross a v ≡ 0ℚ → cross (if c then a else neg a) v ≡ 0ℚ
    flip-left true v e = e
    flip-left false v e = trans (cross-negˡ a v) (cong -_ e)

  reverse-normal : ∀ p q → cross (normal (p ⊟ q)) (normal (q ⊟ p)) ≡ 0ℚ
  reverse-normal p q = trans (cong (λ e → cross (normal (p ⊟ q)) (normal e)) (⊟-flip p q))
    (upper-parallel v (neg v) (trans (cross-negʳ v v) (cross-self v)))
    where v = J (p ⊟ q)

  unkeep : ∀ vs {v} → v ∈ keepNonzero vs → v ∈ vs
  unkeep (x ∷ xs) {v} = go (isZeroᵇ x)
    where
    go : ∀ b → v ∈ (if b then keepNonzero xs else x ∷ keepNonzero xs) → v ∈ (x ∷ xs)
    go true m = there (unkeep xs m)
    go false (here h) = here h
    go false (there m) = there (unkeep xs m)

  endpoints : ∀ xs {v} → v ∈ pairDiffs xs → ∃₂ λ p q → p ∈ xs × q ∈ xs × v ≡ p ⊟ q
  endpoints (x ∷ xs) h with ∈-++⁻ (map (x ⊟_) xs) h
  ... | inj₂ m with endpoints xs m
  ...   | p , q , a , b , refl = p , q , there a , there b , refl
  endpoints (x ∷ xs) h | inj₁ m with ∈-map⁻ (x ⊟_) m
  ... | q , b , refl = x , q , here refl , there b , refl

  normal-mem : ∀ ys {e} → e ∈ pairDiffs ys → e ≢ 0v → normal e ∈ rawRays ys
  normal-mem ys h nz = ∈-++⁺ʳ axes (∈-map⁺ normal (kn-mem h nz))

  pair-cover : ∀ ys p q → p ∈ ys → q ∈ ys → p ⊟ q ≢ 0v →
    ∃ λ y → y ∈ rawRays ys × cross (normal (p ⊟ q)) y ≡ 0ℚ
  pair-cover ys p q a b nz with pair-cases ys a b
  ... | inj₁ refl = ⊥-elim (nz (⊟-self p))
  ... | inj₂ (inj₁ m) = normal (p ⊟ q) , normal-mem ys m nz , cross-self (normal (p ⊟ q))
  ... | inj₂ (inj₂ m) = normal (q ⊟ p) , normal-mem ys m
    (λ h → nz (trans (cong (p ⊟_) (⊟-zero q p h)) (⊟-self p))) , reverse-normal p q

  raw-cover : ∀ xs ys → (∀ {x} → x ∈ xs → x ∈ ys) → Covers (rawRays xs) (rawRays ys)
  raw-cover xs ys inc {x} h = from-axis (∈-++⁻ axes h)
    where
    Result = ∃ λ y → y ∈ rawRays ys × SE x y

    finish : (∃ λ y → y ∈ rawRays ys × cross x y ≡ 0ℚ) → Result
    finish (y , n , eq) = y , n , par-SE {x} {y}
      (All.lookup (rawRays-upper xs) h) (All.lookup (rawRays-upper ys) n) eq

    by-pair : ∀ e → e ≢ 0v → x ≡ normal e →
      (∃₂ λ p q → p ∈ xs × q ∈ xs × e ≡ p ⊟ q) → Result
    by-pair .(p ⊟ q) nz eq (p , q , a , b , refl) =
      finish (subst (λ v → ∃ λ y → y ∈ rawRays ys × cross v y ≡ 0ℚ)
        (sym eq) (pair-cover ys p q (inc a) (inc b) nz))

    from-map : (∃ λ e → e ∈ keepNonzero (pairDiffs xs) × x ≡ normal e) → Result
    from-map (e , m , eq) = by-pair e (All.lookup (kn-nz (pairDiffs xs)) m) eq
      (endpoints xs (unkeep (pairDiffs xs) m))

    from-axis : x ∈ axes ⊎ x ∈ map normal (keepNonzero (pairDiffs xs)) → Result
    from-axis (inj₁ a) = x , ∈-++⁺ˡ a , SE-refl x
    from-axis (inj₂ b) = from-map (∈-map⁻ normal b)

  sort-all : ∀ {P : Vec → Set} {xs} → All P xs → All P (sort xs)
  sort-all [] = []
  sort-all (p ∷ ps) = all-insert p (sort-all ps)

  original : ∀ xs {x} → x ∈ upRays xs → x ∈ rawRays xs
  original xs = All.lookup (dedup-all (sort-all members))
    where
    members : All (_∈ rawRays xs) (rawRays xs)
    members = All.tabulate (λ h → h)

  compose : ∀ {xs ys zs} → Covers xs ys → Covers ys zs → Covers xs zs
  compose f g {x} m with f m
  ... | y , n , xy with g n
  ...   | z , o , yz = z , o , SE-trans {x} {y} {z} xy yz

directions-mono : ∀ xs ys → (∀ {x} → x ∈ xs → x ∈ ys) → Covers (upRays xs) (upRays ys)
directions-mono xs ys inc m =
  compose (raw-cover xs ys inc) (cover-raw ys) (original xs m)


dedup-directions : ∀ xs → Pointwise SE (upRays xs) (upRays (dedupSites xs))
dedup-directions xs = align (upRays-upper xs) (upRays-upper ds)
  (upRays-sorted xs) (upRays-sorted ds) (upRays-strict xs) (upRays-strict ds)
  (directions-mono xs ds (∈-deduplicate⁺ _≟v_))
  (directions-mono ds xs (∈-deduplicate⁻ _≟v_ xs))
  where ds = dedupSites xs
