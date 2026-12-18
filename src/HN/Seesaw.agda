{-# OPTIONS --safe --without-K #-}
-- The seesaw trichotomy for payoffs on a chain x < y < z.
--
-- Write l = μ(x,y), t = μ(x,z), r = μ(y,z) in a decidable total order. Chen–Jeannin call μ
-- slope-like if the four alternatives `Slope4` hold for every chain, and show this is equivalent to
-- the seesaw `Seesaw`: l < t < r, or l > t > r, or l = t = r (`isSlopeLike-iff-seesaw`).
-- Consequences (`HN.Game` uses the case at ⊤): the three comparisons l<t, t<r agree
-- (`total<right⇔left<total`), as do t<l and r<t, and l ≈ t ⇔ t ≈ r.
-- Source: Chen & Jeannin, *Harder–Narasimhan Games*; `PayoffFunction/SlopeLike.lean`,
-- `isSlopeLike_iff_seesaw` and `IsSlopeLike.seesaw_*_iff`. Constructive counterpart: the Lean proof
-- uses `by_cases`; here decidability of ≤ supplies the case split.
open import Relation.Binary.Bundles using (DecTotalOrder)
module HN.Seesaw {c ℓ₁ ℓ₂} (D : DecTotalOrder c ℓ₁ ℓ₂) where

open DecTotalOrder D renaming (Carrier to V)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Level using (_⊔_)

infix 4 _<ᵛ_
_<ᵛ_ : V → V → Set ℓ₂
a <ᵛ b = a ≤ b × ¬ (b ≤ a)

module _ (l t r : V) where

  Slope4 : Set ℓ₂
  Slope4 = ((l ≤ t) ⊎ (r <ᵛ t)) × ((l <ᵛ t) ⊎ (r ≤ t)) × ((t <ᵛ l) ⊎ (t ≤ r)) × ((t ≤ l) ⊎ (t <ᵛ r))
  Seesaw : Set (ℓ₁ ⊔ ℓ₂)
  Seesaw = ((l <ᵛ t) × (t <ᵛ r)) ⊎ (((t <ᵛ l) × (r <ᵛ t)) ⊎ ((l ≈ t) × (t ≈ r)))

  seesaw⇒slope4 : Seesaw → Slope4
  seesaw⇒slope4 (inj₁ (lt , tr)) = inj₁ (proj₁ lt) , inj₁ lt , inj₂ (proj₁ tr) , inj₂ tr
  seesaw⇒slope4 (inj₂ (inj₁ (tl , rt))) = inj₂ rt , inj₂ (proj₁ rt) , inj₁ tl , inj₁ (proj₁ tl)
  seesaw⇒slope4 (inj₂ (inj₂ (le , te))) = inj₁ (reflexive le) , inj₂ (reflexive (Eq.sym te)) , inj₂ (reflexive te) , inj₁ (reflexive (Eq.sym le))

  slope4⇒seesaw : Slope4 → Seesaw
  slope4⇒seesaw (s₁ , s₂ , s₃ , s₄) with l ≤? t | t ≤? l
  ... | yes lt | no ¬tl = inj₁ ((lt , ¬tl) , (case₄ s₄ ¬tl))
    where case₄ : (t ≤ l) ⊎ (t <ᵛ r) → ¬ (t ≤ l) → t <ᵛ r
          case₄ (inj₁ x) n = ⊥-elim (n x)
          case₄ (inj₂ y) _ = y
  ... | no ¬lt | yes tl = inj₂ (inj₁ ((tl , ¬lt) , case₁ s₁ ¬lt))
    where case₁ : (l ≤ t) ⊎ (r <ᵛ t) → ¬ (l ≤ t) → r <ᵛ t
          case₁ (inj₁ x) n = ⊥-elim (n x)
          case₁ (inj₂ y) _ = y
  ... | yes lt | yes tl = inj₂ (inj₂ (antisym lt tl , antisym (t≤r s₃) (r≤t s₂)))
    where r≤t : (l <ᵛ t) ⊎ (r ≤ t) → r ≤ t
          r≤t (inj₁ (_ , n)) = ⊥-elim (n tl)
          r≤t (inj₂ y) = y
          t≤r : (t <ᵛ l) ⊎ (t ≤ r) → t ≤ r
          t≤r (inj₁ (_ , n)) = ⊥-elim (n lt)
          t≤r (inj₂ y) = y
  ... | no ¬lt | no ¬tl with total l t
  ...   | inj₁ x = ⊥-elim (¬lt x)
  ...   | inj₂ y = ⊥-elim (¬tl y)

  isSlopeLike-iff-seesaw : (Slope4 → Seesaw) × (Seesaw → Slope4)
  isSlopeLike-iff-seesaw = slope4⇒seesaw , seesaw⇒slope4

  -- comparison laws under the seesaw
  total<right⇔left<total : Seesaw → (t <ᵛ r → l <ᵛ t) × (l <ᵛ t → t <ᵛ r)
  total<right⇔left<total (inj₁ (lt , tr)) = (λ _ → lt) , (λ _ → tr)
  total<right⇔left<total (inj₂ (inj₁ (tl , rt))) = (λ tr → ⊥-elim (proj₂ rt (proj₁ tr))) , (λ lt → ⊥-elim (proj₂ tl (proj₁ lt)))
  total<right⇔left<total (inj₂ (inj₂ (le , te))) = (λ tr → ⊥-elim (proj₂ tr (reflexive (Eq.sym te)))) , (λ lt → ⊥-elim (proj₂ lt (reflexive (Eq.sym le))))

  -- the weak slope-like condition used by `HN.Game.FirstMover.slope`
  weak-slope : Slope4 → (l ≤ t) ⊎ (r ≤ t)
  weak-slope (inj₁ x , _) = inj₁ x
  weak-slope (inj₂ y , _) = inj₂ (proj₁ y)
