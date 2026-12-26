{-# OPTIONS --safe --without-K #-}

-- A finer angular grid may use different representatives for the old
-- directions. Select the matching subsequence in the order of the old grid.
module Arithmetic.CroftonRaySelection where

open import Arithmetic.CroftonComplete using (cross-self; ≤0-of-sorted; upRays-upper; upRays-sorted; head-mem)
open import Arithmetic.CroftonRayAlignment using (Covers)
open import Arithmetic.CroftonRayCoverage using (directions-mono)
open import Arithmetic.CroftonSectors using (upRays)
open import Arithmetic.CroftonSorted using (SE; par-SE; cross-anti)
open import Arithmetic.CroftonStrict using (cover-raw; upRays-strict; se-zero)
open import Arithmetic.ProjectionChain using (Vec; cross; Upper; Sorted)
open import Arithmetic.UpperGeometry using (Strict)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; ∃₂; proj₁; proj₂)
open import Data.Rational.Base using (0ℚ; 1ℚ; _≤_; _-_; _*_; -_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong₂)

data Select : List Vec → List Vec → Set where
  done : ∀ {ys} → Select [] ys
  next : ∀ {x xs ys} cs → Select xs ys → Select (x ∷ xs) (cs ++ x ∷ ys)

private
  -- A later coarse direction z cannot match a ray before or at the
  -- representative y of x. Otherwise z ≤ y and x < z contradict x ∥ y.
  after : ∀ {x y z ys} cs → Strict x z → SE x y →
    AllPairs Sorted (cs ++ y ∷ ys) →
    (∃ λ w → w ∈ (cs ++ y ∷ ys) × SE z w) → ∃ λ w → w ∈ ys × SE z w
  after {x} {y} {z} {ys} cs lt xy sorted (w , m , zw) = go cs sorted m
    where
    conflict : Sorted w y → ⊥
    conflict wy = Q.<-irrefl refl (Q.<-≤-trans lt
      (proj₂ (xy z) (≤0-of-sorted {z} {y} (proj₁ (zw y) wy))))
    go : ∀ ps → AllPairs Sorted (ps ++ y ∷ ys) → w ∈ (ps ++ y ∷ ys) →
      ∃ λ v → v ∈ ys × SE z v
    go [] _ (there h) = w , h , zw
    go [] _ (here refl) = ⊥-elim (conflict (Q.≤-reflexive (sym (cross-self y))))
    go (u ∷ us) (s ∷ ss) (there h) = go us ss h
    go (u ∷ us) (s ∷ ss) (here refl) = ⊥-elim (conflict (All.lookup s (∈-++⁺ʳ us (here refl))))

  suffix : ∀ {y ys} cs → AllPairs Sorted (cs ++ y ∷ ys) → AllPairs Sorted ys
  suffix [] (_ ∷ ss) = ss
  suffix (_ ∷ cs) (_ ∷ ss) = suffix cs ss

  choose : ∀ xs ys → AllPairs Strict xs → AllPairs Sorted ys → Covers xs ys →
    ∃ λ zs → Select zs ys × Pointwise SE xs zs
  choose [] ys _ _ _ = [] , done , []
  choose (x ∷ xs) ys (lt ∷ rest) sy f with f (here refl)
  ... | y , m , xy with ∈-∃++ m
  ...   | cs , tail , refl with choose xs tail rest (suffix {y} {tail} cs sy)
          (λ {z} h → after {x} {y} {z} {tail} cs (All.lookup lt h) xy sy (f (there h)))
  ...     | zs , sel , pw = y ∷ zs , next cs sel , xy ∷ pw

  east : Vec
  east = 1ℚ , 0ℚ

  minimum : ∀ {x} → Upper x → Sorted east x
  minimum {x , y} u = subst (0ℚ ≤_) (sym eq) (nonneg u)
    where
    eq : 1ℚ * y - 0ℚ * x ≡ y
    eq = trans (cong₂ _-_ (Q.*-identityˡ y) (Q.*-zeroˡ x)) (Q.+-identityʳ y)
    nonneg : Upper (x , y) → 0ℚ ≤ y
    nonneg (inj₁ p) = Q.<⇒≤ p
    nonneg (inj₂ (e , _)) = Q.≤-reflexive (sym e)

  Starts : List Vec → Set
  Starts xs = ∃ λ y → y ∈ xs × SE east y

  initial : ∀ {x xs} → Upper x → AllPairs Sorted (x ∷ xs) → Starts (x ∷ xs) → SE east x
  initial {x} {xs} ux sx (y , m , ey) = par-SE {east} {x} (inj₂ (refl , Q.positive⁻¹ _)) ux
    (Q.≤-antisym (proj₂ (ey x) (≤0-of-sorted {x} {y} (head-mem {x} {xs} {y} sx m))) (minimum {x} ux))

  heads : ∀ {x y} → Upper x → Upper y → SE east x → SE east y → SE x y
  heads {x} {y} ux uy ex ey = par-SE {x} {y} ux uy
    (Q.≤-antisym (proj₂ (xe y) (Q.≤-reflexive eq)) (proj₁ (xe y) (Q.≤-reflexive (sym eq))))
    where
    eq = se-zero {east} {y} ey
    xe : SE x east
    xe = par-SE {x} {east} ux (inj₂ (refl , Q.positive⁻¹ _))
      (trans (cross-anti east x) (Relation.Binary.PropositionalEquality.cong -_ (se-zero {east} {x} ex)))

Selection : List Vec → List Vec → Set
Selection xs ys = ∃₂ λ f fs → ∃ λ us → ys ≡ f ∷ fs × Select us fs × Pointwise SE xs (f ∷ us)

select-grid : ∀ xs ys → Starts xs → Starts ys → All Upper xs → All Upper ys →
  AllPairs Sorted xs → AllPairs Sorted ys → AllPairs Strict xs → Covers xs ys → Selection xs ys
select-grid [] _ (_ , () , _) _ _ _ _ _ _ _
select-grid _ [] _ (_ , () , _) _ _ _ _ _ _
select-grid (x ∷ xs) (y ∷ ys) a b (u ∷ _) (v ∷ _) sx sy@(_ ∷ ss) (lt ∷ rest) f =
  finish (choose xs ys rest ss
    (λ {z} h → after {x} {y} {z} {ys} [] (All.lookup lt h) xy sy (f (there h))))
  where
  xy : SE x y
  xy = heads {x} {y} u v (initial u sx a) (initial v sy b)
  finish : (∃ λ zs → Select zs ys × Pointwise SE xs zs) → Selection (x ∷ xs) (y ∷ ys)
  finish (zs , sel , pw) = y , ys , zs , refl , sel , xy ∷ pw

select-sites : ∀ xs ys → (∀ {x} → x ∈ xs → x ∈ ys) → Selection (upRays xs) (upRays ys)
select-sites xs ys inc = select-grid (upRays xs) (upRays ys)
  (cover-raw xs {east} (here refl)) (cover-raw ys {east} (here refl))
  (upRays-upper xs) (upRays-upper ys) (upRays-sorted xs) (upRays-sorted ys)
  (upRays-strict xs) (directions-mono xs ys inc)
