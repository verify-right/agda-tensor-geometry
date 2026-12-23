{-# OPTIONS --safe --without-K #-}
-- Matroid intersection min–max theorem, constructively for finite matroids with decidable
-- independence.
--
-- Sources: J. Edmonds, "Submodular functions, matroids, and certain polyhedra" (1970);
-- A. Schrijver, A Course in Combinatorial Optimization, §10.5, Thm 10.9
-- (https://homepages.cwi.nl/~lex/files/dict.pdf); Combinatorial Optimization, Thm 41.1–41.2.
-- The arc convention is that of §10.5; the shortest-path swap lemma is Schrijver, Combinatorial
-- Optimization, Cor. 39.12a.  Here the proof uses only the independence axioms.
--
--   max { |I| : I independent in M₁ and M₂ } = min_A  r₁(A) + r₂(E∖A).
--
-- `weak-duality` : every common independent J and every A satisfy |J| ≤ r₁(A) + r₂(E∖A),
--                  for any rank certificates r₁(A) = k₁ and r₂(E∖A) = k₂.
-- `optimise`     : from a common independent set, repeated shortest-path augmentation
--                  returns a common independent set I and a set A with |I| = r₁(A) + r₂(E∖A).
-- Ranks are the relational certificates `IsRank`.
module Combinatorics.MatroidIntersection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-comm; +-suc; ≤-<-connex; <-irrefl; +-mono-≤)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet
open import Combinatorics.FinCount using (cnt-true)
open import Combinatorics.Matroid
open import Combinatorics.MatroidAugment

compl : ∀ {n} → Mask n → Mask n
compl A x = not (A x)

cnt≤n : ∀ {n} (S : Mask n) → cnt S ≤ n
cnt≤n {n} S = subst (cnt S ≤_) (cnt-true n) (cnt-mono {A = S} {B = λ _ → true} (λ x _ → refl))

∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} {true} _ = refl , refl

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-intro refl refl = refl

not-not : ∀ b → not (not b) ≡ b
not-not true = refl
not-not false = refl

not-true : ∀ {b} → not b ≡ true → b ≡ false
not-true {false} _ = refl

not-false : ∀ {b} → b ≡ false → not b ≡ true
not-false refl = refl

-- Weak duality (the easy direction).
weak-duality : ∀ {n} (M₁ M₂ : Matroid n) (J A : Mask n) {k₁ k₂}
  → Matroid.Ind M₁ J → Matroid.Ind M₂ J → IsRank M₁ A k₁ → IsRank M₂ (compl A) k₂ → cnt J ≤ k₁ + k₂
weak-duality M₁ M₂ J A {k₁} {k₂} j₁ j₂ (_ , b₁) (_ , b₂) =
  subst (_≤ k₁ + k₂) (sym (cnt-split J A)) (+-mono-≤ c₁ c₂)
  where
  c₁ : cnt (λ x → J x ∧ A x) ≤ k₁
  c₁ = b₁ _ (λ x p → proj₂ (∧-true p)) (Matroid.hered M₁ (λ x p → proj₁ (∧-true p)) j₁)
  c₂ : cnt (λ x → J x ∧ not (A x)) ≤ k₂
  c₂ = b₂ _ (λ x p → proj₂ (∧-true p)) (Matroid.hered M₂ (λ x p → proj₁ (∧-true p)) j₂)

∧-false : ∀ {a b} → a ≡ true → a ∧ b ≡ false → b ≡ false
∧-false refl p = p

not-false' : ∀ {b} → not b ≡ false → b ≡ true
not-false' {true} _ = refl

cnt-empty : ∀ n → cnt {n} (λ _ → false) ≡ 0
cnt-empty zero = refl
cnt-empty (suc n) = cnt-empty n

record Optimal {n : ℕ} (M₁ M₂ : Matroid n) : Set where
  field
    I : Mask n
    ind₁ : Matroid.Ind M₁ I
    ind₂ : Matroid.Ind M₂ I
    A : Mask n
    k₁ k₂ : ℕ
    rank₁ : IsRank M₁ A k₁
    rank₂ : IsRank M₂ (compl A) k₂
    total : cnt I ≡ k₁ + k₂

------------------------------------------------------------------------
-- The dual certificate of a closed search level

module Certificate {n : ℕ} (M₁ M₂ : Matroid n) (I : Mask n) (h₁ : Matroid.Ind M₁ I) (h₂ : Matroid.Ind M₂ I) where
  open Exchange2 M₁ M₂ I h₁ h₂
  module E1 = Exchange M₁
  module E2 = Exchange M₂

  module _ (k : ℕ) (ns : NoSink k) (cl : Closed k) where
    outR inR : Mask n
    outR x = I x ∧ not (R k x)
    inR x = I x ∧ R k x

    outR⊆I : outR ⊆ I
    outR⊆I x p = proj₁ (∧-true p)

    inR⊆I : inR ⊆ I
    inR⊆I x p = proj₁ (∧-true p)

    contra₁ : ∀ (J : Mask n) (x : Fin n) → J x ≡ true → R k x ≡ false → outR x ≡ false → A1.Ind (add outR x) → ⊥
    contra₁ J x jx rx ox ind = go (I x) refl
      where
      go : ∀ b → I x ≡ b → ⊥
      go true ix = false≢true (trans (sym ox) (∧-intro ix (not-false rx)))
      go false ix = step
        where
        nsrc : ¬ A1.Ind (add I x)
        nsrc i = false≢true (trans (sym rx) (R-⇐ k x (reach-≤ {0} {k} x z≤n (ix , i))))
        step : ⊥
        step with E1.exchange h₁ ix nsrc outR⊆I ind
        ... | y , iy , oy , indy = false≢true (trans (sym rx) (R-⇐ k x (cl y x (R-true k y ry) (inj₁ (iy , ix , indy)))))
          where ry : R k y ≡ true
                ry = not-false' (∧-false iy oy)

    bound₁ : ∀ (J : Mask n) → (∀ x → J x ≡ true → R k x ≡ false) → A1.Ind J → cnt J ≤ cnt outR
    bound₁ J jR hJ with ≤-<-connex (cnt J) (cnt outR)
    ... | inj₁ le = le
    ... | inj₂ lt with A1.augment (A1.hered outR⊆I h₁) hJ lt
    ...   | x , jx , ox , ind = ⊥-elim (contra₁ J x jx (jR x jx) ox ind)

    contra₂ : ∀ (J : Mask n) (x : Fin n) → J x ≡ true → R k x ≡ true → inR x ≡ false → A2.Ind (add inR x) → ⊥
    contra₂ J x jx rx ox ind = go (I x) refl
      where
      go : ∀ b → I x ≡ b → ⊥
      go true ix = false≢true (trans (sym ox) (∧-intro ix rx))
      go false ix = step
        where
        nsnk : ¬ A2.Ind (add I x)
        nsnk i = ns x (ix , i) (R-true k x rx)
        step : ⊥
        step with E2.exchange h₂ ix nsnk inR⊆I ind
        ... | y , iy , oy , indy = false≢true (trans (sym ry) (R-⇐ k y (cl x y (R-true k x rx) (inj₂ (ix , iy , indy)))))
          where ry : R k y ≡ false
                ry = ∧-false iy oy

    bound₂ : ∀ (J : Mask n) → J ⊆ R k → A2.Ind J → cnt J ≤ cnt inR
    bound₂ J jR hJ with ≤-<-connex (cnt J) (cnt inR)
    ... | inj₁ le = le
    ... | inj₂ lt with A2.augment (A2.hered inR⊆I h₂) hJ lt
    ...   | x , jx , ox , ind = ⊥-elim (contra₂ J x jx (jR x jx) ox ind)

    certificate : Optimal M₁ M₂
    certificate = record
      { I = I ; ind₁ = h₁ ; ind₂ = h₂ ; A = compl (R k) ; k₁ = cnt outR ; k₂ = cnt inR
      ; rank₁ = (outR , (λ x p → proj₂ (∧-true p)) , A1.hered outR⊆I h₁ , refl)
              , (λ J jA hJ → bound₁ J (λ x jx → not-true (jA x jx)) hJ)
      ; rank₂ = (inR , (λ x p → trans (not-not (R k x)) (proj₂ (∧-true p))) , A2.hered inR⊆I h₂ , refl)
              , (λ J jA hJ → bound₂ J (λ x jx → trans (sym (not-not (R k x))) (jA x jx)) hJ)
      ; total = trans (cnt-split I (R k)) (+-comm (cnt inR) (cnt outR)) }

------------------------------------------------------------------------
-- The optimiser

module Optimise {n : ℕ} (M₁ M₂ : Matroid n) where
  open Matroid using (Ind)

  mutual
    optimise : ∀ f I (h₁ : Ind M₁ I) (h₂ : Ind M₂ I) → n ≤ cnt I + f → Optimal M₁ M₂
    optimise f I h₁ h₂ fuel = process f I h₁ h₂ fuel (Exchange2.start M₁ M₂ I h₁ h₂)

    process : ∀ f I (h₁ : Ind M₁ I) (h₂ : Ind M₂ I) → n ≤ cnt I + f → Exchange2.Result M₁ M₂ I h₁ h₂ → Optimal M₁ M₂
    process f I h₁ h₂ fuel (Exchange2.closed k ns cl) = Certificate.certificate M₁ M₂ I h₁ h₂ k ns cl
    process f I h₁ h₂ fuel (Exchange2.found k t sn r acc) =
      grow f I h₁ h₂ fuel (Augment.augment M₁ M₂ I h₁ h₂ (Exchange2.back M₁ M₂ I h₁ h₂ k t (r , λ i lt → acc i lt t sn)) acc sn)

    grow : ∀ f I (h₁ : Ind M₁ I) (h₂ : Ind M₂ I) → n ≤ cnt I + f
         → (Σ (Mask n) λ F → Ind M₁ F × Ind M₂ F × cnt F ≡ suc (cnt I)) → Optimal M₁ M₂
    grow zero I h₁ h₂ fuel (F , i₁ , i₂ , c) =
      ⊥-elim (<-irrefl refl (≤-trans (subst (_≤ n) c (cnt≤n F)) (subst (n ≤_) (+-identityʳ' (cnt I)) fuel)))
      where +-identityʳ' : ∀ m → m + 0 ≡ m
            +-identityʳ' zero = refl
            +-identityʳ' (suc m) = cong suc (+-identityʳ' m)
    grow (suc f) I h₁ h₂ fuel (F , i₁ , i₂ , c) =
      optimise f F i₁ i₂ (subst (λ q → n ≤ q + f) (sym c) (subst (n ≤_) (+-suc (cnt I) f) fuel))

  -- Start from the empty set.
  maximum : Optimal M₁ M₂
  maximum = optimise n (λ _ → false) (Matroid.empty M₁) (Matroid.empty M₂)
              (subst (λ q → n ≤ q + n) (sym (cnt-empty n)) ≤-refl)

  -- The optimum bounds every common independent set.
  optimal-bound : (O : Optimal M₁ M₂) → ∀ J → Ind M₁ J → Ind M₂ J → cnt J ≤ cnt (Optimal.I O)
  optimal-bound O J j₁ j₂ =
    subst (cnt J ≤_) (sym (Optimal.total O)) (weak-duality M₁ M₂ J (Optimal.A O) j₁ j₂ (Optimal.rank₁ O) (Optimal.rank₂ O))
