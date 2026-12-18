{-# OPTIONS --safe --without-K #-}
-- The graded rank profile of an HN series is reduced.
--
-- Profile entries (rankH h i, gradeH h i) for i < lenH h. Ranks are positive (each step is semistable, so
-- val a < val m) and consecutive integer grades are strictly decreasing (`grade-desc<`, the strict form of
-- `HN.GradeOrder.grade-desc`), in particular distinct. Hence the profile is `HN.TypeNormalForm.Reduced`
-- (`flag-profile-reduced`) and `HN.TypeNormalForm.normalize` fixes it: no merging or rank-0 removal is
-- ever needed for an HN flag.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.FlagProfile {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_*_ to _*ₙ_; _<_ to _<ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; applyUpTo)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ℤP using (<-irrefl; pos-*; *-monoˡ-<-pos)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW
import HN.Flag L as FL
open import HN.TypeNormalForm using (Profile; Reduced; normalize; normalize-id; _∷_; [_]; [])

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open CW.Core V strict D D-cong D-super
  open FL.Core V strict D D-cong D-super

  pos⇒suc : ∀ {x} → 0 <ₙ x → ∃ λ k → x ≡ suc k
  pos⇒suc {suc k} _ = k , PE.refl

  rk-pos : ∀ {a m} → Semistable a m → ∃ λ k → rk a m ≡ suc k
  rk-pos sem = pos⇒suc (ℕP.m<n⇒0<n∸m (proj₂ (proj₁ sem)))

  denom-pos : ∀ {p q a b} (h : HNFrom p q a b) → ∃ λ n → denom h ≡ suc n
  denom-pos (nilF _) = 0 , PE.refl
  denom-pos (stepF {a} {m} sem _ _ rest) with rk-pos sem | denom-pos rest
  ... | k , ek | n , en = (n ℕ.+ k *ₙ suc n) , PE.cong₂ _*ₙ_ ek en

  denom-gt0 : ∀ {p q a b} (h : HNFrom p q a b) → 0 <ₙ denom h
  denom-gt0 h with denom-pos h
  ... | n , e = PE.subst (0 <ₙ_) (PE.sym e) (s≤s z≤n)

  rank-pos : ∀ {p q a b} (h : HNFrom p q a b) i → suc i ≤ₙ lenH h → ∃ λ k → rankH h i ≡ suc k
  rank-pos (nilF _) i ()
  rank-pos (stepF sem _ _ rest) zero _ = rk-pos sem
  rank-pos (stepF sem _ _ rest) (suc i) (s≤s le) = rank-pos rest i le

  grade-step< : ∀ (k r n : ℕ) (dd d₂ : ℤ) → 0 <ₙ n → (d₂ * (+ k)) <ᶻ (dd * (+ r)) →
                (+ k) * ((+ n) * d₂) <ᶻ (+ (r *ₙ n)) * dd
  grade-step< k r n dd d₂ n>0 lt with pos⇒suc n>0
  ... | n′ , PE.refl = PE.subst₂ _<ᶻ_ (re₁ (+ k) (+ suc n′) d₂)
        (PE.trans (re₂ (+ suc n′) dd (+ r)) (PE.cong (λ t → t * dd) (PE.sym (pos-* r (suc n′)))))
        (*-monoˡ-<-pos (+ suc n′) lt)
    where re₁ : ∀ k n d → n * (d * k) ≡ k * (n * d)
          re₁ = solve-∀
          re₂ : ∀ n dd r → n * (dd * r) ≡ (r * n) * dd
          re₂ = solve-∀

  grade-desc< : ∀ {p q a b} (h : HNFrom p q a b) i → suc (suc i) ≤ₙ lenH h → gradeH h (suc i) <ᶻ gradeH h i
  grade-desc< (nilF _) i ()
  grade-desc< (stepF _ _ _ (nilF _)) i (s≤s ())
  grade-desc< {a = a} (stepF {m = m} sem _ _ rest@(stepF {m = m′} sem′ _ ok′ rest′)) zero _ =
    grade-step< (rk a m) (rk m m′) (denom rest′) (dg a m) (D m′ - D m) (denom-gt0 rest′) lt
    where
    lt : (D m′ - D m) * (+ rk a m) <ᶻ dg a m * (+ rk m m′)
    lt = PE.subst (λ t → (D m′ - D m) * (+ rk a m) <ᶻ dg a m * t) (PE.sym (cast (proj₁ (proj₁ sem′)))) ok′
  grade-desc< {a = a} (stepF {m = m} sem _ _ rest@(stepF _ _ _ _)) (suc i) (s≤s le) with rk-pos sem
  ... | k , ek = PE.subst (λ t → (+ t) * gradeH rest (suc i) <ᶻ (+ t) * gradeH rest i) (PE.sym ek)
                   (*-monoˡ-<-pos (+ suc k) (grade-desc< rest i le))

  ------------------------------------------------------------------
  -- Reducedness from pointwise positivity and distinctness.

  private
    step : ∀ {r g r′ g′ ps} → (∃ λ k → r ≡ suc k) → ¬ (g ≡ g′) → Reduced ((r′ , g′) ∷ ps) → Reduced ((r , g) ∷ (r′ , g′) ∷ ps)
    step (k , PE.refl) ne [_] = ne ∷ [_]
    step (k , PE.refl) ne (ne′ ∷ rd) = ne ∷ (ne′ ∷ rd)

    single : ∀ {r g} → (∃ λ k → r ≡ suc k) → Reduced ((r , g) ∷ [])
    single (k , PE.refl) = [_]

    reduced-up : ∀ n (f : ℕ → ℕ × ℤ) → (∀ i → suc i ≤ₙ n → ∃ λ k → proj₁ (f i) ≡ suc k) →
                 (∀ i → suc (suc i) ≤ₙ n → ¬ (proj₂ (f i) ≡ proj₂ (f (suc i)))) → Reduced (applyUpTo f n)
    reduced-up zero f hp ha = []
    reduced-up (suc zero) f hp ha = single (hp zero (s≤s z≤n))
    reduced-up (suc (suc n)) f hp ha =
      step (hp zero (s≤s z≤n)) (ha zero (s≤s (s≤s z≤n)))
        (reduced-up (suc n) (λ i → f (suc i)) (λ i le → hp (suc i) (s≤s le)) (λ i le → ha (suc i) (s≤s le)))

  profile : ∀ {p q a b} → HNFrom p q a b → Profile
  profile h = applyUpTo (λ i → rankH h i , gradeH h i) (lenH h)

  flag-profile-reduced : ∀ {p q a b} (h : HNFrom p q a b) → Reduced (profile h)
  flag-profile-reduced h = reduced-up (lenH h) (λ i → rankH h i , gradeH h i) (rank-pos h)
    (λ i le eq → <-irrefl (PE.sym eq) (grade-desc< h i le))

  flag-profile-canonical : ∀ {p q a b} (h : HNFrom p q a b) → normalize (profile h) ≡ profile h
  flag-profile-canonical h = normalize-id (flag-profile-reduced h)
