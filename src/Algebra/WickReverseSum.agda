{-# OPTIONS --safe --without-K #-}
-- The Wick sum over the matchings of l with r, reindexed by the interchange of
-- the two words.
--
--   splits-expand : the matchings of r with x ∷ l are those of r with l, with
--                   a new unmatched column x, or x joined to a field of r;
--   sum-revP      : Σ_{e ∈ splits r l} g e ≈ Σ_{e ∈ splits l r} g (revP e);
--   wickSumS-reverse : the Lean `wickSum_reverse`.
--
-- The reindexing is proved by induction on the two recursions that define
-- `splits`, with the sum over a list in a commutative monoid. It needs
-- neither completeness of the enumeration nor uniqueness of its elements.
--
-- Source: Lean `Fermion.wickSum_reverse` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversalTerms.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversalTerms.lean),
-- which reindexes a `Finset.sum` by `Matching.reverseEquiv`.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Algebra.Wick using (CentralEmbedding; module Algebra; module Deletion)
open import Algebra.WickReverse using (module Reverse)
open import Algebra.WickReverseEnum using (module Enumeration)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Product.Base as Σ
open Σ using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

module Algebra.WickReverseSum {c ℓ d m} (K : CommutativeRing c ℓ) (E : Ring d m)
                        (S : CentralEmbedding K E) {a} {α : Set a}
                        (C A : α → Ring.Carrier E)
                        (hcc : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (C x) (C y)) (Ring._*_ E (C y) (C x))) (Ring.0# E))
                        (haa : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (A x) (A y)) (Ring._*_ E (A y) (A x))) (Ring.0# E))
                        where

private module K = CommutativeRing K
open Ring E
open CentralEmbedding S
open Algebra K E S
open Fields {α = α} C A
open Deletion {a} {α}
open Reverse {a} {α}
open Enumeration {a} {α}
open import Algebra.WickReverseWeight K E S C A hcc haa
import Algebra.Solver.CommutativeMonoid +-commutativeMonoid as CMS
open import Relation.Binary.Reasoning.Setoid setoid

private
  Σ = sumBy

  sumBy-zero : ∀ {X : Set a} (xs : List X) → sumBy (λ _ → 0#) xs ≈ 0#
  sumBy-zero []       = refl
  sumBy-zero (x ∷ xs) = trans (+-identityˡ _) (sumBy-zero xs)

  sumBy-swap : ∀ {X Y : Set a} (g : X → Y → Carrier) xs ys →
               sumBy (λ x → sumBy (g x) ys) xs ≈ sumBy (λ y → sumBy (λ x → g x y) xs) ys
  sumBy-swap g []       ys = sym (sumBy-zero ys)
  sumBy-swap g (x ∷ xs) ys =
    trans (+-congˡ (sumBy-swap g xs ys)) (sym (sumBy-+ (g x) (λ y → sumBy (λ x' → g x' y) xs) ys))

  -- the first column of the left word is unmatched or matched
  splits-sum : ∀ y r l (f : SplitP (y ∷ r) l → Carrier) →
    Σ f (splits (y ∷ r) l)
      ≈ Σ (λ e → f (skipS y e)) (splits r l)
        + Σ (λ q → Σ (λ e → f (pairS y q e)) (splits r (Pick.rest q))) (dels l)
  splits-sum y r l f =
    trans (sumBy-++ f (map (skipS y) (splits r l)) (concatMap (λ q → map (pairS y q) (splits r (Pick.rest q))) (dels l)))
      (+-cong (reflexive (sumBy-map f (skipS y) (splits r l)))
        (trans (sumBy-concatMap f (λ q → map (pairS y q) (splits r (Pick.rest q))) (dels l))
          (sumBy-cong (λ q → reflexive (sumBy-map f (pairS y q) (splits r (Pick.rest q)))) (dels l))))

  dels-sum : ∀ z r (h : Pick (z ∷ r) → Carrier) →
    Σ h (dels (z ∷ r)) ≈ h (pick z r here) + Σ (λ p → h (liftPick z p)) (dels r)
  dels-sum z r h = +-congˡ (reflexive (sumBy-map h (liftPick z) (dels r)))

------------------------------------------------------------------------
-- Adding a column on the right

splits-expand : ∀ x l r (f : SplitP r (x ∷ l) → Carrier) →
  Σ f (splits r (x ∷ l))
    ≈ Σ (λ e → f (skipC x e)) (splits r l)
      + Σ (λ p → Σ (λ e → f (pairA x p e)) (splits (Pick.rest p) l)) (dels r)
splits-expand x l []       f = sym (+-identityʳ _)
splits-expand x l (y ∷ r') f = begin
  Σ f (splits (y ∷ r') (x ∷ l))
    ≈⟨ splits-sum y r' (x ∷ l) f ⟩
  Σ (λ e → f (skipS y e)) (splits r' (x ∷ l))
    + Σ (λ q → Σ (λ e → f (pairS y q e)) (splits r' (Pick.rest q))) (dels (x ∷ l))
    ≈⟨ +-cong (splits-expand x l r' (λ e → f (skipS y e))) (dels-sum x l _) ⟩
  (L1a + L1b) + (L2a + Σ L2b (dels l))
    ≈⟨ +-cong refl (+-congˡ (trans (sumBy-cong (λ q → splits-expand x (Pick.rest q) r' (λ e → f (pairS y (liftPick x q) e))) (dels l))
                              (sumBy-+ (λ q → Σ (λ e → f (pairS y (liftPick x q) (skipC x e))) (splits r' (Pick.rest q)))
                                       (λ q → Σ (λ p → Σ (λ e → f (pairS y (liftPick x q) (pairA x p e))) (splits (Pick.rest p) (Pick.rest q))) (dels r')) (dels l)))) ⟩
  (L1a + L1b) + (L2a + (L2b1 + L2b2))
    ≈⟨ CMS.solve 5 (λ a b c d e → ((a CMS.⊕ b) CMS.⊕ (c CMS.⊕ (d CMS.⊕ e))) , ((a CMS.⊕ d) CMS.⊕ ((c CMS.⊕ b) CMS.⊕ e))) refl L1a L1b L2a L2b1 L2b2 ⟩
  (L1a + L2b1) + ((L2a + L1b) + L2b2)
    ≈⟨ sym rhs ⟩
  Σ (λ e → f (skipC x e)) (splits (y ∷ r') l)
      + Σ (λ p → Σ (λ e → f (pairA x p e)) (splits (Pick.rest p) l)) (dels (y ∷ r')) ∎
  where
    L1a  = Σ (λ e → f (skipS y (skipC x e))) (splits r' l)
    L1b  = Σ (λ p → Σ (λ e → f (skipS y (pairA x p e))) (splits (Pick.rest p) l)) (dels r')
    L2a  = Σ (λ e → f (pairS y (pick x l here) e)) (splits r' l)
    L2b  = λ q → Σ (λ e → f (pairS y (liftPick x q) e)) (splits r' (x ∷ Pick.rest q))
    L2b1 = Σ (λ q → Σ (λ e → f (pairS y (liftPick x q) (skipC x e))) (splits r' (Pick.rest q))) (dels l)
    L2b2 = Σ (λ q → Σ (λ p → Σ (λ e → f (pairS y (liftPick x q) (pairA x p e))) (splits (Pick.rest p) (Pick.rest q))) (dels r')) (dels l)

    rhs : Σ (λ e → f (skipC x e)) (splits (y ∷ r') l)
            + Σ (λ p → Σ (λ e → f (pairA x p e)) (splits (Pick.rest p) l)) (dels (y ∷ r'))
          ≈ (L1a + L2b1) + ((L2a + L1b) + L2b2)
    rhs = begin
      Σ (λ e → f (skipC x e)) (splits (y ∷ r') l)
        + Σ (λ p → Σ (λ e → f (pairA x p e)) (splits (Pick.rest p) l)) (dels (y ∷ r'))
        ≈⟨ +-cong (splits-sum y r' l (λ e → f (skipC x e)))
                  (dels-sum y r' (λ p → Σ (λ e → f (pairA x p e)) (splits (Pick.rest p) l))) ⟩
      (L1a + L2b1) + (L2a + Σ (λ p → Σ (λ e → f (pairA x (liftPick y p) e)) (splits (y ∷ Pick.rest p) l)) (dels r'))
        ≈⟨ +-cong refl (+-congˡ (trans (sumBy-cong (λ p → splits-sum y (Pick.rest p) l (λ e → f (pairA x (liftPick y p) e))) (dels r'))
                                  (sumBy-+ (λ p → Σ (λ e → f (pairA x (liftPick y p) (skipS y e))) (splits (Pick.rest p) l))
                                           (λ p → Σ (λ q → Σ (λ e → f (pairA x (liftPick y p) (pairS y q e))) (splits (Pick.rest p) (Pick.rest q))) (dels l)) (dels r')))) ⟩
      (L1a + L2b1) + (L2a + (L1b + Σ (λ p → Σ (λ q → Σ (λ e → f (pairA x (liftPick y p) (pairS y q e))) (splits (Pick.rest p) (Pick.rest q))) (dels l)) (dels r')))
        ≈⟨ +-cong refl (+-congˡ (+-congˡ (sumBy-swap (λ p q → Σ (λ e → f (pairA x (liftPick y p) (pairS y q e))) (splits (Pick.rest p) (Pick.rest q))) (dels r') (dels l)))) ⟩
      (L1a + L2b1) + (L2a + (L1b + L2b2))
        ≈⟨ +-cong refl (CMS.solve 3 (λ a b c → (a CMS.⊕ (b CMS.⊕ c)) , ((a CMS.⊕ b) CMS.⊕ c)) refl L2a L1b L2b2) ⟩
      (L1a + L2b1) + ((L2a + L1b) + L2b2) ∎


------------------------------------------------------------------------
-- The interchange commutes with adding a column

revP-revP : ∀ {l r} (e : SplitP l r) → revP (revP e) ≡ e
revP-revP (u , v , S) = P.cong (λ T → u , v , T) (reverse-reverse S)

revP-skipS : ∀ x {l r} (e : SplitP l r) → revP (skipS x e) ≡ skipC x (revP e)
revP-skipS x e =
  P.trans (P.sym (P.cong (λ t → revP (skipS x t)) (revP-revP e)))
    (P.trans (P.sym (P.cong revP (revP-skipC x (revP e)))) (revP-revP (skipC x (revP e))))

revP-pairS : ∀ x {l r} (p : Pick r) (e : SplitP l (Pick.rest p)) → revP (pairS x p e) ≡ pairA x p (revP e)
revP-pairS x p e =
  P.trans (P.sym (P.cong (λ t → revP (pairS x p t)) (revP-revP e)))
    (P.trans (P.sym (P.cong revP (revP-pairA x p (revP e)))) (revP-revP (pairA x p (revP e))))

------------------------------------------------------------------------
-- Sums are invariant under the interchange

sum-revP : ∀ l r (g : SplitP r l → Carrier) →
           Σ g (splits r l) ≈ Σ (λ e → g (revP e)) (splits l r)
sum-revP []      r g = trans (reflexive (P.cong (Σ g) (splits-nil r))) refl
sum-revP (x ∷ l) r g = begin
  Σ g (splits r (x ∷ l))
    ≈⟨ splits-expand x l r g ⟩
  Σ (λ e → g (skipC x e)) (splits r l)
    + Σ (λ p → Σ (λ e → g (pairA x p e)) (splits (Pick.rest p) l)) (dels r)
    ≈⟨ +-cong (sum-revP l r (λ e → g (skipC x e)))
              (sumBy-cong (λ p → sum-revP l (Pick.rest p) (λ e → g (pairA x p e))) (dels r)) ⟩
  Σ (λ e → g (skipC x (revP e))) (splits l r)
    + Σ (λ p → Σ (λ e → g (pairA x p (revP e))) (splits l (Pick.rest p))) (dels r)
    ≈⟨ +-cong (sumBy-cong (λ e → reflexive (P.sym (P.cong g (revP-skipS x e)))) (splits l r))
              (sumBy-cong (λ p → sumBy-cong (λ e → reflexive (P.sym (P.cong g (revP-pairS x p e)))) (splits l (Pick.rest p))) (dels r)) ⟩
  Σ (λ e → g (revP (skipS x e))) (splits l r)
    + Σ (λ p → Σ (λ e → g (revP (pairS x p e))) (splits l (Pick.rest p))) (dels r)
    ≈⟨ sym (splits-sum x l r (λ e → g (revP e))) ⟩
  Σ (λ e → g (revP e)) (splits (x ∷ l) r) ∎

------------------------------------------------------------------------
-- The Wick sum over `splits`

-- The term of a matching with unmatched parts u and v.
termS : (α → α → K.Carrier) → ∀ {l r} → SplitP l r → Carrier
termS κ (u , v , S) = wS κ S • normal (u ++ v)

-- Σ over all matchings S of wS κ S • normal (residual S): the Wick sum of
-- `Algebra.Wick`, with the weight `wS` (`wickSumS-wickSum`).
wickSumS : (α → α → K.Carrier) → List α → List α → Carrier
wickSumS κ l r = Σ (termS κ) (splits l r)

-- Lean `Fermion.wickSum_reverse`:
--   wickSum (fun x y ↦ -κ y x) normal r l = (-1)^(|l||r|) • wickSum κ normal l r.
wickSumS-reverse : ∀ κ l r →
  wickSumS (κᵀ κ) r l ≈ sp (length l ℕ.* length r) • wickSumS κ l r
wickSumS-reverse κ l r = begin
  Σ (termS (κᵀ κ)) (splits r l)
    ≈⟨ sum-revP l r (termS (κᵀ κ)) ⟩
  Σ (λ e → termS (κᵀ κ) (revP e)) (splits l r)
    ≈⟨ sumBy-cong (λ { (u , v , S) → term-reverse κ S }) (splits l r) ⟩
  Σ (λ e → sp (length l ℕ.* length r) • termS κ e) (splits l r)
    ≈⟨ sumBy-• _ (termS κ) (splits l r) ⟩
  sp (length l ℕ.* length r) • Σ (termS κ) (splits l r) ∎

------------------------------------------------------------------------
-- Dependence on the kernel

wS-cong : ∀ {κ κ' : α → α → K.Carrier} → (∀ x y → κ x y K.≈ κ' x y) →
          ∀ {l r u v} (S : Split l r u v) → wS κ S K.≈ wS κ' S
wS-cong h nil        = K.refl
wS-cong h (skip S)   = wS-cong h S
wS-cong h (pair d S) = K.*-cong (K.*-cong K.refl (K.*-cong K.refl (h _ _))) (wS-cong h S)

termS-cong : ∀ {κ κ' : α → α → K.Carrier} → (∀ x y → κ x y K.≈ κ' x y) →
             ∀ {l r} (e : SplitP l r) → termS κ e ≈ termS κ' e
termS-cong h (u , v , S) = •-cong (wS-cong h S) refl

wickSumS-cong : ∀ {κ κ' : α → α → K.Carrier} → (∀ x y → κ x y K.≈ κ' x y) →
                ∀ l r → wickSumS κ l r ≈ wickSumS κ' l r
wickSumS-cong h l r = sumBy-cong (termS-cong h) (splits l r)

-- The reverse formula in the other direction: the kernel κ itself is the
-- transpose of its transpose.
κᵀᵀ : ∀ κ x y → κᵀ (κᵀ κ) x y K.≈ κ x y
κᵀᵀ κ x y = KR.-‿involutive (κ x y)
  where import Algebra.Properties.Ring K.ring as KR

wickSumS-reverse′ : ∀ κ l r →
  wickSumS κ r l ≈ sp (length l ℕ.* length r) • wickSumS (κᵀ κ) l r
wickSumS-reverse′ κ l r =
  trans (sym (wickSumS-cong (κᵀᵀ κ) r l)) (wickSumS-reverse (κᵀ κ) l r)

------------------------------------------------------------------------
-- Agreement with the Wick sum of `Algebra.Wick`

module Bridge (κ : α → α → K.Carrier)
              (hac : ∀ x y → A x * C y + C y * A x ≈ κ x y • 1#) where

  open Contraction κ hac haa using (weight; wickSum; Tm; normal-mul-normal)

  weight-forget : ∀ {l r u v} (S : Split l r u v) → weight (forget S) K.≈ wS κ S
  weight-forget nil        = K.refl
  weight-forget (skip S)   = weight-forget S
  weight-forget (pair d S) = K.*-cong K.refl (weight-forget S)

  wickSumS-wickSum : ∀ l r → wickSum normal l r ≈ wickSumS κ l r
  wickSumS-wickSum l r =
    trans (reflexive (P.cong (sumBy (Tm normal)) (P.sym (matchings-splits l r))))
      (trans (reflexive (sumBy-map (Tm normal) toPacked (splits l r)))
        (sumBy-cong (λ { (u , v , S) → •-cong (weight-forget S) refl }) (splits l r)))

  ----------------------------------------------------------------------
  -- The supercommutator as one sum over matchings

  sp-sq : ∀ (k : ℕ) (e : Carrier) → sp k • (sp k • e) ≈ e
  sp-sq k e = begin
    sp k • (sp k • e) ≈⟨ sym (•-* (sp k) (sp k) e) ⟩
    (sp k K.* sp k) • e ≈⟨ •-cong (sp-sp k) refl ⟩
    K.1# • e ≈⟨ 1-• e ⟩
    e ∎

  -- Lean `Fermion.supercommutator_apply_eq_sum` (WickCommutator.lean):
  --   normal l * normal r - (-1)^(|l||r|) • (normal r * normal l)
  --     = Σ_S (weight κ S - weight κᵀ S) • normal (residual S).
  supercommutator-sum : ∀ l r →
    normal l * normal r - sp (length l ℕ.* length r) • (normal r * normal l)
      ≈ Σ (λ e → (wS κ (Σ.proj₂ (Σ.proj₂ e)) K.+ K.- wS (κᵀ κ) (Σ.proj₂ (Σ.proj₂ e)))
                   • normal (Σ.proj₁ e ++ Σ.proj₁ (Σ.proj₂ e))) (splits l r)
  supercommutator-sum l r = begin
    normal l * normal r - sp (length l ℕ.* length r) • (normal r * normal l)
      ≈⟨ +-cong (trans (normal-mul-normal l r) (wickSumS-wickSum l r))
                (-‿cong (•-cong K.refl (trans (normal-mul-normal r l) (trans (wickSumS-wickSum r l) (wickSumS-reverse′ κ l r))))) ⟩
    wickSumS κ l r - sp (length l ℕ.* length r) • (sp (length l ℕ.* length r) • wickSumS (κᵀ κ) l r)
      ≈⟨ +-cong refl (-‿cong (sp-sq (length l ℕ.* length r) _)) ⟩
    wickSumS κ l r - wickSumS (κᵀ κ) l r
      ≈⟨ +-cong refl (sym (sumBy-neg (termS (κᵀ κ)) (splits l r))) ⟩
    Σ (termS κ) (splits l r) + Σ (λ e → - termS (κᵀ κ) e) (splits l r)
      ≈⟨ sym (sumBy-+ (termS κ) (λ e → - termS (κᵀ κ) e) (splits l r)) ⟩
    Σ (λ e → termS κ e + - termS (κᵀ κ) e) (splits l r)
      ≈⟨ sumBy-cong (λ { (u , v , S) → sym (trans (•-+ˡ (wS κ S) (K.- wS (κᵀ κ) S) (normal (u ++ v)))
                                        (+-cong refl (neg-• (wS (κᵀ κ) S) (normal (u ++ v))))) }) (splits l r) ⟩
    _ ∎
