{-# OPTIONS --safe --without-K #-}
-- Complete contractions of two words of equal length are a signed determinant.
--
-- For a kernel κ : α → α → K and words l, r let
--
--   fullSum κ l r = Σ { wS κ S : S : Split l r [] [] }
--
-- be the sum of the Wick weights (`Algebra.WickReverseWeight.wS`) over the
-- matchings that leave no field unmatched (`Algebra.WickReverseEnum.splits`
-- enumerates them with their residuals; the others contribute 0). Then
--
--   full-cons : fullSum κ (x ∷ l) r
--                 = Σ_{p ∈ dels r} (-1)^|l| (-1)^pos(p) κ(x, y_p) · fullSum κ l (r without p)
--   full-det  : fullSum κ (word l) (word r)
--                 = (-1)^{tri n} · det [κ (l i) (r j)]_{i,j < n},   tri n = n(n-1)/2.
--
-- `full-cons` is the definition of `splits` read through the weight of a pair;
-- the left word is peeled one field at a time, so the right-column recursion
-- `splits-expand` of `Algebra.WickReverseSum` is not needed. The sum over the
-- deletions `dels (word r)` is reindexed by `Fin n` (`dels-word`), and
-- `Matrix.LaplaceFirstRow.det-first-row` expands the determinant along the
-- first row; the induction step is a termwise equality of the two sums.
--
-- Source: Lean `Fermion.fullContractions_cons` and `Fermion.fullContractions_eq_det`
-- (openai_math `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickDeterminant.lean`,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickDeterminant.lean).
-- Differences: Lean sums over the `Fintype` `Matching l r` with residual test
-- `p.residual.isEmpty`; here the sum is over the enumeration `splits l r`,
-- keeping the summands whose unmatched parts are both `[]`. The exponent
-- `n.choose 2` is `tri n` with `tri (suc n) = n + tri n` (Pascal's rule
-- C(n+1,2) = C(n,1) + C(n,2)). Words `List.ofFn l` are `word l`. The matrix
-- is a function `Fin n → Fin n → K`; the determinant is that of
-- `Matrix.Determinant` (Leibniz sum over words with the sign ε).
-- The kernel is arbitrary: no operator algebra is involved (the operators
-- of `Algebra.Wick` are replaced by 0 only to instantiate the weight).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Wick using (CentralEmbedding; module Algebra; module Deletion)
open import Algebra.WickReverse using (module Reverse)
open import Algebra.WickReverseEnum using (module Enumeration)
open import Data.Fin.Base as Fin using (Fin; punchIn; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Product.Base as Σ
open Σ using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

module Algebra.WickFullContraction {c ℓ} (K : CommutativeRing c ℓ) {a} {α : Set a} where

private module K = CommutativeRing K

-- K acting on itself: ι = id.
private
  S : CentralEmbedding K K.ring
  S = record { ι = λ s → s ; ι-cong = λ e → e ; ι-+ = λ _ _ → K.refl ; ι-* = λ _ _ → K.refl
             ; ι-0 = K.refl ; ι-1 = K.refl ; central = λ s e → K.*-comm s e }
  Z : α → K.Carrier
  Z _ = K.0#
  hZ : ∀ x y → (Z x K.* Z y K.+ Z y K.* Z x) K.≈ K.0#
  hZ x y = K.trans (K.+-cong (K.zeroˡ _) (K.zeroˡ _)) (K.+-identityˡ _)

open CommutativeRing K using (Carrier; _+_; _*_; 0#; 1#; _≈_; refl; sym; trans; +-cong; *-cong)
open Algebra K K.ring S using (sp; sumBy; sumBy-cong; sumBy-++; sumBy-map; sumBy-concatMap; sumBy-*ˡ; module Fields)
open Fields {α = α} Z Z using (sgnΔ)
open Deletion {a} {α}
open Reverse {a} {α}
open Enumeration {a} {α}
open import Algebra.WickReverseWeight K K.ring S Z Z hZ hZ using (wS)
open import Algebra.WickSkew K K.ring S Z Z hZ hZ using (sp-+)
open import Matrix.LaplaceFirstRow K using (ep; det-first-row; minor)
open import Matrix.Determinant K using (det)
open import Algebra.Properties.CommutativeMonoid.Sum K.+-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum K.semiring using (*-distribˡ-sum)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; _:*_)
open import Relation.Binary.Reasoning.Setoid K.setoid

------------------------------------------------------------------------
-- Complete matchings

-- The weight of a matching with unmatched parts u and v, if both are empty.
fullTerm : (α → α → Carrier) → ∀ {l r} → SplitP l r → Carrier
fullTerm κ (u , v , S) = go u v S
  where
  go : ∀ {l r} u v → Split l r u v → Carrier
  go []      []      S = wS κ S
  go []      (_ ∷ _) S = 0#
  go (_ ∷ _) v       S = 0#

fullSum : (α → α → Carrier) → List α → List α → Carrier
fullSum κ l r = sumBy (fullTerm κ) (splits l r)

private
  sumBy-zero : ∀ {X : Set a} (xs : List X) → sumBy (λ _ → 0#) xs ≈ 0#
  sumBy-zero []       = refl
  sumBy-zero (x ∷ xs) = trans (K.+-identityˡ _) (sumBy-zero xs)

-- Adding a pair multiplies the weight of a complete matching.
fullTerm-pair : ∀ κ x {l r} (p : Pick r) (e : SplitP l (Pick.rest p)) →
  fullTerm κ (pairS x p e) ≈ ((sp (length l) * (sgnΔ (Pick.del p) * κ x (Pick.y p))) * fullTerm κ e)
fullTerm-pair κ x p (u , v , S) = go u v S (Pick.del p)
  where
  go : ∀ {l r r'} u v (S : Split l r' u v) {y} (d : Del y r r') →
       fullTerm κ (u , v , pair {x} d S) ≈ ((sp (length l) * (sgnΔ d * κ x y)) * fullTerm κ (u , v , S))
  go [] [] S d = refl
  go [] (_ ∷ _) S d = sym (K.zeroʳ _)
  go (_ ∷ _) v S d = sym (K.zeroʳ _)

-- The head of the left word is matched.
full-cons : ∀ κ x l r → fullSum κ (x ∷ l) r ≈
  sumBy (λ p → (sp (length l) * (sgnΔ (Pick.del p) * κ x (Pick.y p))) * fullSum κ l (Pick.rest p)) (dels r)
full-cons κ x l r = begin
  sumBy f (map (skipS x) (splits l r) ++ concatMap (λ p → map (pairS x p) (splits l (Pick.rest p))) (dels r))
    ≈⟨ sumBy-++ f (map (skipS x) (splits l r)) _ ⟩
  sumBy f (map (skipS x) (splits l r)) + sumBy f (concatMap (λ p → map (pairS x p) (splits l (Pick.rest p))) (dels r))
    ≈⟨ +-cong (trans (K.reflexive (sumBy-map f (skipS x) (splits l r))) (sumBy-zero (splits l r)))
              (trans (sumBy-concatMap f _ (dels r))
                (sumBy-cong (λ p → K.reflexive (sumBy-map f (pairS x p) (splits l (Pick.rest p)))) (dels r))) ⟩
  0# + sumBy (λ p → sumBy (λ e → f (pairS x p e)) (splits l (Pick.rest p))) (dels r)
    ≈⟨ K.+-identityˡ _ ⟩
  sumBy (λ p → sumBy (λ e → f (pairS x p e)) (splits l (Pick.rest p))) (dels r)
    ≈⟨ sumBy-cong (λ p → trans (sumBy-cong (fullTerm-pair κ x p) (splits l (Pick.rest p)))
                               (sumBy-*ˡ _ (fullTerm κ) (splits l (Pick.rest p)))) (dels r) ⟩
  sumBy (λ p → (sp (length l) * (sgnΔ (Pick.del p) * κ x (Pick.y p))) * fullSum κ l (Pick.rest p)) (dels r) ∎
  where f = fullTerm κ

------------------------------------------------------------------------
-- Words given by functions on Fin n

word : ∀ {n} → (Fin n → α) → List α
word {zero}  f = []
word {suc n} f = f Fin.zero ∷ word (λ i → f (Fin.suc i))

length-word : ∀ {n} (f : Fin n → α) → length (word f) ≡ n
length-word {zero}  f = P.refl
length-word {suc n} f = P.cong suc (length-word (λ i → f (Fin.suc i)))

-- Deleting the j-th field.
pickAt : ∀ {n} (f : Fin n → α) → Fin n → Pick (word f)
pickAt f Fin.zero    = pick (f Fin.zero) (word (λ i → f (Fin.suc i))) here
pickAt f (Fin.suc j) = liftPick (f Fin.zero) (pickAt (λ i → f (Fin.suc i)) j)

pickAt-y : ∀ {n} (f : Fin n → α) j → Pick.y (pickAt f j) ≡ f j
pickAt-y f Fin.zero    = P.refl
pickAt-y f (Fin.suc j) = pickAt-y (λ i → f (Fin.suc i)) j

pickAt-rest : ∀ {n} (f : Fin (suc n) → α) (j : Fin (suc n)) → Pick.rest (pickAt f j) ≡ word (λ i → f (punchIn j i))
pickAt-rest f Fin.zero    = P.refl
pickAt-rest {suc n} f (Fin.suc j) = P.cong (f Fin.zero ∷_) (pickAt-rest (λ i → f (Fin.suc i)) j)

pickAt-sgn : ∀ {n} (f : Fin n → α) j → sgnΔ (Pick.del (pickAt f j)) ≈ sp (toℕ j)
pickAt-sgn f Fin.zero    = refl
pickAt-sgn f (Fin.suc j) = K.-‿cong (pickAt-sgn (λ i → f (Fin.suc i)) j)

-- A sum over the deletions of a word is a sum over positions.
dels-word : ∀ {n} (f : Fin n → α) (h : Pick (word f) → Carrier) →
            sumBy h (dels (word f)) ≈ sum (λ j → h (pickAt f j))
dels-word {zero}  f h = refl
dels-word {suc n} f h =
  +-cong refl (trans (K.reflexive (sumBy-map h (liftPick (f Fin.zero)) (dels (word (λ i → f (Fin.suc i))))))
                     (dels-word (λ i → f (Fin.suc i)) (λ p → h (liftPick (f Fin.zero) p))))

------------------------------------------------------------------------
-- The determinant

-- n(n-1)/2 = C(n,2)
tri : ℕ → ℕ
tri zero    = 0
tri (suc n) = n ℕ.+ tri n

ep-sp : ∀ k → ep k ≈ sp k
ep-sp zero    = refl
ep-sp (suc k) = K.-‿cong (ep-sp k)

full-det : ∀ n (κ : α → α → Carrier) (l r : Fin n → α) →
  fullSum κ (word l) (word r) ≈ sp (tri n) * det (λ i j → κ (l i) (r j))
full-det zero κ l r = trans (K.+-identityʳ _) (sym (trans (K.*-identityˡ _) (K.*-identityˡ _)))
full-det (suc n) κ l r = begin
  fullSum κ (word l) (word r)
    ≈⟨ full-cons κ (l Fin.zero) (word l′) (word r) ⟩
  sumBy (λ p → (sp (length (word l′)) * (sgnΔ (Pick.del p) * κ (l Fin.zero) (Pick.y p))) * fullSum κ (word l′) (Pick.rest p)) (dels (word r))
    ≈⟨ dels-word r _ ⟩
  sum (λ j → (sp (length (word l′)) * (sgnΔ (Pick.del (pickAt r j)) * κ (l Fin.zero) (Pick.y (pickAt r j))))
             * fullSum κ (word l′) (Pick.rest (pickAt r j)))
    ≈⟨ sum-cong-≋ term ⟩
  sum (λ j → sp (n ℕ.+ tri n) * (sp (toℕ j) * (κ (l Fin.zero) (r j) * det (minor j A)))) 
    ≈⟨ sym (*-distribˡ-sum (sp (n ℕ.+ tri n)) (λ j → sp (toℕ j) * (κ (l Fin.zero) (r j) * det (minor j A)))) ⟩
  sp (n ℕ.+ tri n) * sum (λ j → sp (toℕ j) * (κ (l Fin.zero) (r j) * det (minor j A)))
    ≈⟨ K.*-congˡ (sym laplace) ⟩
  sp (n ℕ.+ tri n) * det A ∎
  where
  l′ : Fin n → α
  l′ i = l (Fin.suc i)
  A : Fin (suc n) → Fin (suc n) → Carrier
  A i j = κ (l i) (r j)
  laplace : det A ≈ sum (λ j → sp (toℕ j) * (κ (l Fin.zero) (r j) * det (minor j A)))
  ep→sp : ∀ j → ep (toℕ j) * (A Fin.zero j * det (minor j A)) ≈ sp (toℕ j) * (A Fin.zero j * det (minor j A))
  ep→sp j = K.*-congʳ (ep-sp (toℕ j))
  laplace = trans (det-first-row A) (sum-cong-≋ ep→sp)
  term : ∀ j → (sp (length (word l′)) * (sgnΔ (Pick.del (pickAt r j)) * κ (l Fin.zero) (Pick.y (pickAt r j))))
               * fullSum κ (word l′) (Pick.rest (pickAt r j))
             ≈ sp (n ℕ.+ tri n) * (sp (toℕ j) * (κ (l Fin.zero) (r j) * det (minor j A)))
  term j = trans
    (*-cong (*-cong (K.reflexive (P.cong sp (length-word l′)))
                    (*-cong (pickAt-sgn r j) (K.reflexive (P.cong (κ (l Fin.zero)) (pickAt-y r j)))))
            (trans (K.reflexive (P.cong (fullSum κ (word l′)) (pickAt-rest r j)))
                   (full-det n κ l′ (λ i → r (punchIn j i)))))
    (trans (solve 5 (λ sn sj k st d → (sn :* (sj :* k)) :* (st :* d) := (sn :* st) :* (sj :* (k :* d))) refl
                    (sp n) (sp (toℕ j)) (κ (l Fin.zero) (r j)) (sp (tri n)) (det (minor j A)))
           (K.*-congʳ (sym (sp-+ n (tri n)))))
