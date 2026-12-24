{-# OPTIONS --safe --without-K #-}
-- Open parts of a point list cut by a sign function (Arithmetic.PointCutTree.part):
-- they distribute over concatenation, and points on the line belong to no open part.
-- Hence adding seam points E on the line to Z does not change the pieces Y± = open± ++ E.
module Arithmetic.PointCutParts where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (⊕; 0s; ⊖; Sign)
open import Arithmetic.PointCutTree using (part; ins; open⁺; open⁻)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

ins-++ : ∀ s t x R B → ins s t x (R ++ B) ≡ ins s t x R ++ B
ins-++ ⊕ ⊕ x R B = refl
ins-++ ⊕ 0s x R B = refl
ins-++ ⊕ ⊖ x R B = refl
ins-++ 0s ⊕ x R B = refl
ins-++ 0s 0s x R B = refl
ins-++ 0s ⊖ x R B = refl
ins-++ ⊖ ⊕ x R B = refl
ins-++ ⊖ 0s x R B = refl
ins-++ ⊖ ⊖ x R B = refl

part-++ : ∀ s (sg : Point → Sign) A B → part s sg (A ++ B) ≡ part s sg A ++ part s sg B
part-++ s sg [] B = refl
part-++ s sg (x ∷ A) B = trans (cong (ins s (sg x) x) (part-++ s sg A B)) (ins-++ s (sg x) x (part s sg A) (part s sg B))

open⁺-line : ∀ (sg : Point → Sign) E → All (λ e → sg e ≡ 0s) E → open⁺ sg E ≡ []
open⁺-line sg [] _ = refl
open⁺-line sg (x ∷ E) (h ∷ hs) = trans (cong (λ t → ins ⊕ t x (open⁺ sg E)) h) (open⁺-line sg E hs)

open⁻-line : ∀ (sg : Point → Sign) E → All (λ e → sg e ≡ 0s) E → open⁻ sg E ≡ []
open⁻-line sg [] _ = refl
open⁻-line sg (x ∷ E) (h ∷ hs) = trans (cong (λ t → ins ⊖ t x (open⁻ sg E)) h) (open⁻-line sg E hs)

-- Y± of Z ++ E equal Y± of Z.
Y⁺-++ : ∀ (sg : Point → Sign) Z E → All (λ e → sg e ≡ 0s) E → open⁺ sg (Z ++ E) ++ E ≡ open⁺ sg Z ++ E
Y⁺-++ sg Z E l = cong (_++ E) (trans (part-++ ⊕ sg Z E) (trans (cong (open⁺ sg Z ++_) (open⁺-line sg E l)) (++-identityʳ _)))

Y⁻-++ : ∀ (sg : Point → Sign) Z E → All (λ e → sg e ≡ 0s) E → open⁻ sg (Z ++ E) ++ E ≡ open⁻ sg Z ++ E
Y⁻-++ sg Z E l = cong (_++ E) (trans (part-++ ⊖ sg Z E) (trans (cong (open⁻ sg Z ++_) (open⁻-line sg E l)) (++-identityʳ _)))
