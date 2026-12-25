{-# OPTIONS --safe --without-K #-}
-- Cut terms of a sorted list when only two points x ≠ y matter.
--
-- Let L = L₁ ++ x ∷ L₂ ++ y ∷ L₃ where no element of L₁, L₂, L₃ is x or y, and
-- let a rank function satisfy, for every list S of points,
--
--   rk S = d   if x ∈ S and y ∉ S      (the cut S separates x from y)
--   rk S = 1   otherwise               (x, y on the same side)
--
-- with d ≠ 1. The cuts of L are the prefixes of L. Among their terms
-- (rk prefix , w (next − last)) (Arithmetic.CroftonPrice.cutTerms) exactly those
-- of the prefixes x, x ∷ L₂ … up to the one before y have rank d, so
--
--   spectator-cuts   filterD (cutTerms rk w sub [] L) ≡ tag d (gaps x (L₂ ++ [y]))
--
-- where `filterD` keeps the terms of rank d and `gaps x (L₂ ++ [y])` lists the
-- weights of the consecutive gaps from x to y. The proof has three phases
-- (A: before x, rank 1; B: from x to y, rank d; C: from y on, rank 1).
module Arithmetic.CroftonSpectatorCuts where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonPrice using (cutTerms)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Membership.Propositional.Properties as MP
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

module _ {W : Set} (d : ℕ) where

  -- the terms of rank d
  keep : (r : ℕ) → W → List (ℕ × W) → Dec (r ≡ d) → List (ℕ × W)
  keep r g rest (yes _) = (r , g) ∷ rest
  keep r g rest (no _)  = rest

  filterD : List (ℕ × W) → List (ℕ × W)
  filterD []              = []
  filterD ((r , g) ∷ ts) = keep r g (filterD ts) (r ℕP.≟ d)

  tag : List W → List (ℕ × W)
  tag = map (λ g → d , g)

  fd-keep : ∀ r g ts → r ≡ d → filterD ((r , g) ∷ ts) ≡ (d , g) ∷ filterD ts
  fd-keep r g ts e = go (r ℕP.≟ d)
    where
    go : (t : Dec (r ≡ d)) → keep r g (filterD ts) t ≡ (d , g) ∷ filterD ts
    go (yes _) = cong (λ q → (q , g) ∷ filterD ts) e
    go (no n)  = ⊥-elim (n e)

  fd-drop : d ≢ 1 → ∀ r g ts → r ≡ 1 → filterD ((r , g) ∷ ts) ≡ filterD ts
  fd-drop d≢1 r g ts e = go (r ℕP.≟ d)
    where
    go : (t : Dec (r ≡ d)) → keep r g (filterD ts) t ≡ filterD ts
    go (yes h) = ⊥-elim (d≢1 (trans (sym h) e))
    go (no _)  = refl

-- weights of the consecutive gaps of a ∷ bs
gaps : ∀ {W : Set} → (Point → W) → (Point → Point → Point) → Point → List Point → List W
gaps w sub a []       = []
gaps w sub a (b ∷ bs) = w (sub b a) ∷ gaps w sub b bs

private
  notIn : ∀ {x : Point} {L} → All (_≢ x) L → x ∉ L
  notIn (h ∷ _) (here e)   = h (sym e)
  notIn (_ ∷ t) (there m) = notIn t m

  ∉-snoc : ∀ {x p : Point} {pre} → x ∉ pre → p ≢ x → x ∉ (pre ++ p ∷ [])
  ∉-snoc {pre = pre} n h m with MP.∈-++⁻ pre m
  ... | inj₁ i = n i
  ... | inj₂ (here e) = h (sym e)

  ∈-snoc : ∀ {x : Point} {pre} p → x ∈ pre → x ∈ (pre ++ p ∷ [])
  ∈-snoc p m = MP.∈-++⁺ˡ m

module _ {W : Set} (rk : List Point → ℕ) (w : Point → W) (sub : Point → Point → Point)
         (d : ℕ) (x y : Point) (d≢1 : d ≢ 1) (x≢y : x ≢ y)
         (sep  : ∀ S → x ∈ S → y ∉ S → rk S ≡ d)
         (neu  : ∀ S → x ∉ S → y ∉ S → rk S ≡ 1)
         (both : ∀ S → x ∈ S → y ∈ S → rk S ≡ 1) where

  private
    N : Point → Set
    N p = (p ≢ x) × (p ≢ y)

    CT = cutTerms rk w sub

    drop-head : ∀ pre p q ps → rk (pre ++ p ∷ []) ≡ 1 →
      filterD d (CT pre (p ∷ q ∷ ps)) ≡ filterD d (CT (pre ++ p ∷ []) (q ∷ ps))
    drop-head pre p q ps h = fd-drop d d≢1 (rk (pre ++ p ∷ [])) (w (sub q p)) (CT (pre ++ p ∷ []) (q ∷ ps)) h

    keep-head : ∀ pre p q ps → rk (pre ++ p ∷ []) ≡ d →
      filterD d (CT pre (p ∷ q ∷ ps)) ≡ (d , w (sub q p)) ∷ filterD d (CT (pre ++ p ∷ []) (q ∷ ps))
    keep-head pre p q ps h = fd-keep d (rk (pre ++ p ∷ [])) (w (sub q p)) (CT (pre ++ p ∷ []) (q ∷ ps)) h

    -- Phase C: x and y both in the prefix.
    C : ∀ M pre → x ∈ pre → y ∈ pre → filterD d (CT pre M) ≡ []
    C []            pre xp yp = refl
    C (p ∷ [])      pre xp yp = refl
    C (p ∷ q ∷ ps) pre xp yp =
      trans (drop-head pre p q ps (both (pre ++ p ∷ []) (∈-snoc p xp) (∈-snoc p yp)))
            (C (q ∷ ps) (pre ++ p ∷ []) (∈-snoc p xp) (∈-snoc p yp))

    -- the cut at y itself already contains both
    Cy : ∀ L₃ pre → x ∈ pre → filterD d (CT pre (y ∷ L₃)) ≡ []
    Cy []        pre xp = refl
    Cy (q ∷ L₃) pre xp =
      trans (drop-head pre y q L₃ (both (pre ++ y ∷ []) (∈-snoc y xp) (MP.∈-++⁺ʳ pre (here refl))))
            (C (q ∷ L₃) (pre ++ y ∷ []) (∈-snoc y xp) (MP.∈-++⁺ʳ pre (here refl)))

    -- Phase B: from x to y the prefixes separate x from y.
    B : ∀ pre a L₂ L₃ → x ∈ (pre ++ a ∷ []) → y ∉ pre → a ≢ y → All (_≢ y) L₂ →
      filterD d (CT pre (a ∷ L₂ ++ y ∷ L₃))
      ≡ tag d (gaps w sub a (L₂ ++ y ∷ [])) ++ filterD d (CT (pre ++ a ∷ L₂) (y ∷ L₃))
    B pre a []        L₃ xp yp ay [] =
      keep-head pre a y L₃ (sep (pre ++ a ∷ []) xp (∉-snoc yp ay))
    B pre a (b ∷ L₂) L₃ xp yp ay (by ∷ aL₂) =
      trans (keep-head pre a b (L₂ ++ y ∷ L₃) (sep (pre ++ a ∷ []) xp (∉-snoc yp ay)))
        (cong ((d , w (sub b a)) ∷_)
          (trans (B (pre ++ a ∷ []) b L₂ L₃ (∈-snoc b xp) (∉-snoc yp ay) by aL₂)
                 (cong (λ S → tag d (gaps w sub b (L₂ ++ y ∷ [])) ++ filterD d (CT S (y ∷ L₃)))
                       (++-assoc pre (a ∷ []) (b ∷ L₂)))))

    -- Phase A: the cuts before x have rank 1.
    A : ∀ L₁ pre z M → All N pre → All N L₁ →
      filterD d (CT pre (L₁ ++ z ∷ M)) ≡ filterD d (CT (pre ++ L₁) (z ∷ M))
    A [] pre z M np nl = cong (λ S → filterD d (CT S (z ∷ M))) (sym (++-identityʳ pre))
    A (p ∷ []) pre z M np (pn ∷ _) =
      drop-head pre p z M (neu (pre ++ p ∷ []) (notIn (All.map proj₁ np′)) (notIn (All.map proj₂ np′)))
      where np′ = AP.++⁺ np (pn ∷ [])
    A (p ∷ q ∷ L₁) pre z M np (pn ∷ nl) =
      trans (drop-head pre p q (L₁ ++ z ∷ M) (neu (pre ++ p ∷ []) (notIn (All.map proj₁ np′)) (notIn (All.map proj₂ np′))))
        (trans (A (q ∷ L₁) (pre ++ p ∷ []) z M np′ nl)
               (cong (λ S → filterD d (CT S (z ∷ M))) (++-assoc pre (p ∷ []) (q ∷ L₁))))
      where np′ = AP.++⁺ np (pn ∷ [])

  spectator-cuts : ∀ L₁ L₂ L₃ → All N L₁ → All (_≢ y) L₂ →
    filterD d (CT [] (L₁ ++ x ∷ L₂ ++ y ∷ L₃)) ≡ tag d (gaps w sub x (L₂ ++ y ∷ []))
  spectator-cuts L₁ L₂ L₃ n₁ n₂ =
    trans (A L₁ [] x (L₂ ++ y ∷ L₃) [] n₁)
      (trans (B L₁ x L₂ L₃ (MP.∈-++⁺ʳ L₁ (here refl)) (notIn (All.map proj₂ n₁)) x≢y n₂)
        (trans (cong (tag d (gaps w sub x (L₂ ++ y ∷ [])) ++_)
                  (Cy L₃ (L₁ ++ x ∷ L₂) (MP.∈-++⁺ʳ L₁ (here refl))))
               (++-identityʳ _)))
