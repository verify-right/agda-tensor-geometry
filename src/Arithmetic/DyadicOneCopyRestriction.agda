{-# OPTIONS --safe --without-K #-}
-- One copy per output index: the restriction of `copies m T` to ρ(enc j) · T s.
--
-- Let dec : Fin m → Index (d ∷ ds) number the output indices (enc is its inverse), let s be a pivot index of T and
-- ρ : Fin m → ℚ a weight per copy.  Copy c writes its pivot entry T s, multiplied by ρ c, to the output index
-- dec c.  The first leg carries the weight ρ, every other leg is a plain selection.  Then
--     one-copy-restriction     act (oneCopyMaps dec s ρ) (copies m T) j = ρ (enc j) · T s .
-- This is `Arithmetic.DyadicWeightedSelection.weighted-act` with a single surviving copy.  If every ρ c has
-- height ≤ b, the maps have height ≤ b (`oneCopyMaps-Ht`).
module Arithmetic.DyadicOneCopyRestriction where

open import Data.Nat.Base as ℕ using (ℕ; z≤n) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies)
open import Arithmetic.DyadicWeightedSelection
open import Tensor.Finite CS
open import Matrix.IdentityBlocks (CommutativeSemiring.semiring CS) using (I-same; I-off)

------------------------------------------------------------------------
-- Which copies write to the output index j

-- copy c has its row on every leg equal to j
Match : ∀ {m ds} → LegData m ds → Fin m → Index ds → Set
Match nil c tt = ⊤
Match (cons r u₀ w ld) c (j , js) = r c ≡ j × Match ld c js

-- the product of the weights of copy c
wt : ∀ {m ds} → LegData m ds → Fin m → ℚ
wt nil c = 1ℚ
wt (cons r u₀ w ld) c = w c ℚ.* wt ld c

κ-zero : ∀ {m ds} (ld : LegData m ds) c j → ¬ Match ld c j → κ ld c j ≡ 0ℚ
κ-zero nil c tt ¬m = ⊥-elim (¬m tt)
κ-zero (cons r u₀ w ld) c (j , js) ¬m with r c FP.≟ j
... | yes p = trans (cong (λ x → I (r c) j ℚ.* (w c ℚ.* x)) (κ-zero ld c js (λ q → ¬m (p , q))))
    (trans (cong (I (r c) j ℚ.*_) (QP.*-zeroʳ (w c))) (QP.*-zeroʳ (I (r c) j)))
... | no ¬p = trans (cong (ℚ._* (w c ℚ.* κ ld c js)) (I-off (r c) j ¬p)) (QP.*-zeroˡ (w c ℚ.* κ ld c js))

κ-match : ∀ {m ds} (ld : LegData m ds) c j → Match ld c j → κ ld c j ≡ wt ld c
κ-match nil c tt _ = refl
κ-match (cons r u₀ w ld) c (.(r c) , js) (refl , q) =
  trans (cong (ℚ._* (w c ℚ.* κ ld c js)) (I-same (r c)))
    (trans (QP.*-identityˡ _) (cong (w c ℚ.*_) (κ-match ld c js q)))

-- If the first leg-rows determine the copy, exactly one copy contributes.
weighted-act-unique : ∀ {m d ds} (ld : LegData m (d ∷ ds)) (T : Tensor (d ∷ ds)) j (e : Fin m) →
  (∀ c → Match ld c j → c ≡ e) →
  act (wmaps ld) (copies m T) j ≡ κ ld e j ℚ.* T (piv ld)
weighted-act-unique {m} ld T j e uniq = trans (weighted-act ld T j)
  (sum-at {m} e (λ c → κ ld c j ℚ.* T (piv ld)) off)
  where
  off : ∀ c → ¬ (c ≡ e) → κ ld c j ℚ.* T (piv ld) ≡ 0ℚ
  off c ne = trans (cong (ℚ._* T (piv ld)) (κ-zero ld c j (λ q → ne (uniq c q)))) (QP.*-zeroˡ (T (piv ld)))

------------------------------------------------------------------------
-- Rows given by a numbering of the output indices

-- unit weights on every leg
unitLD : ∀ {m} ds → (Fin m → Index ds) → Index ds → LegData m ds
unitLD []       dec tt = nil
unitLD (d ∷ ds) dec (u , us) = cons (λ c → proj₁ (dec c)) u (λ _ → 1ℚ) (unitLD ds (λ c → proj₂ (dec c)) us)

-- weight ρ on the first leg, unit weights elsewhere
oneCopyLD : ∀ {m d ds} → (Fin m → Index (d ∷ ds)) → Index (d ∷ ds) → (Fin m → ℚ) → LegData m (d ∷ ds)
oneCopyLD dec (u , us) ρ = cons (λ c → proj₁ (dec c)) u ρ (unitLD _ (λ c → proj₂ (dec c)) us)

oneCopyMaps : ∀ {m d ds} → (Fin m → Index (d ∷ ds)) → Index (d ∷ ds) → (Fin m → ℚ) → Maps (d ∷ ds) (map (m ×ₙ_) (d ∷ ds))
oneCopyMaps dec s ρ = wmaps (oneCopyLD dec s ρ)

match→dec : ∀ {m} ds (dec : Fin m → Index ds) s c j → Match (unitLD ds dec s) c j → dec c ≡ j
match→dec []       dec tt c tt _ = refl
match→dec (d ∷ ds) dec (u , us) c (j , js) (p , q) = cong₂ _,_ p (match→dec ds _ us c js q)

dec→match : ∀ {m} ds (dec : Fin m → Index ds) s c j → dec c ≡ j → Match (unitLD ds dec s) c j
dec→match []       dec tt c tt _ = tt
dec→match (d ∷ ds) dec (u , us) c .(dec c) refl = refl , dec→match ds _ us c _ refl

wt-unit : ∀ {m} ds (dec : Fin m → Index ds) s c → wt (unitLD ds dec s) c ≡ 1ℚ
wt-unit []       dec tt c = refl
wt-unit (d ∷ ds) dec (u , us) c = trans (QP.*-identityˡ _) (wt-unit ds _ us c)

piv-unit : ∀ {m} ds (dec : Fin m → Index ds) s → piv (unitLD ds dec s) ≡ s
piv-unit []       dec tt = refl
piv-unit (d ∷ ds) dec (u , us) = cong (u ,_) (piv-unit ds _ us)

------------------------------------------------------------------------
-- The restriction

one-copy-restriction : ∀ {m d ds} (dec : Fin m → Index (d ∷ ds)) (enc : Index (d ∷ ds) → Fin m) →
  (∀ j → dec (enc j) ≡ j) → (∀ c → enc (dec c) ≡ c) →
  (s : Index (d ∷ ds)) (ρ : Fin m → ℚ) (T : Tensor (d ∷ ds)) →
  ∀ j → act (oneCopyMaps dec s ρ) (copies m T) j ≡ ρ (enc j) ℚ.* T s
one-copy-restriction {m} {d} {ds} dec enc dec-enc enc-dec (u , us) ρ T (j , js) =
  trans (weighted-act-unique ld T (j , js) (enc (j , js)) uniq)
    (cong₂ ℚ._*_ κe (cong T (cong (u ,_) (piv-unit ds _ us))))
  where
  ld : LegData m (d ∷ ds)
  ld = oneCopyLD dec (u , us) ρ
  uniq : ∀ c → Match ld c (j , js) → c ≡ enc (j , js)
  uniq c (p , q) = trans (sym (enc-dec c)) (cong enc (cong₂ _,_ p (match→dec ds _ us c js q)))
  κe : κ ld (enc (j , js)) (j , js) ≡ ρ (enc (j , js))
  κe = trans (κ-match ld (enc (j , js)) (j , js) (cong proj₁ (dec-enc (j , js)) , dec→match ds _ us _ js (cong proj₂ (dec-enc (j , js)))))
         (trans (cong (ρ _ ℚ.*_) (wt-unit ds _ us _)) (QP.*-identityʳ _))

------------------------------------------------------------------------
-- Height of the maps

oneCopyMaps-Ht : ∀ {m d ds b} (dec : Fin m → Index (d ∷ ds)) (s : Index (d ∷ ds)) (ρ : Fin m → ℚ) →
  (∀ c → Ht b (ρ c)) → HtMaps b (oneCopyMaps dec s ρ)
oneCopyMaps-Ht {m} {d} {ds} {b} dec (u , us) ρ hρ = first ∷ unitHt ds (λ c → proj₂ (dec c)) us
  where
  entryHt : ∀ {d′ b′} (r : Fin m → Fin d′) (u₀ : Fin d′) (w : Fin m → ℚ) → (∀ c → Ht b′ (w c)) →
    HtMat b′ (wmat d′ r u₀ w)
  entryHt {d′} {b′} r u₀ w hw j i = pt (remQuot {m} d′ i)
    where
    pt : ∀ p → Ht b′ (wentry r u₀ w j p)
    pt (c , u) = Ht-mono (NP.≤-reflexive (NP.+-identityʳ b′)) (Ht-* (HtMat-I (r c) j) (Ht-* (hw c) (HtMat-I u₀ u)))
  first : HtMat b (wmat d (λ c → proj₁ (dec c)) u ρ)
  first = entryHt {d} {b} (λ c → proj₁ (dec c)) u ρ hρ
  unitHt : ∀ ds′ (dec′ : Fin m → Index ds′) (s′ : Index ds′) → HtMaps b (wmaps (unitLD ds′ dec′ s′))
  unitHt []        dec′ tt = []
  unitHt (d′ ∷ ds′) dec′ (u′ , us′) = entryHt {d′} {b} (λ c → proj₁ (dec′ c)) u′ (λ _ → 1ℚ) (λ _ → Ht-mono z≤n Ht-1) ∷ unitHt ds′ _ us′
