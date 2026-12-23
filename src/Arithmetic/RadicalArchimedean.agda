{-# OPTIONS --safe --without-K #-}
-- The Archimedean comparison of Arithmetic.LinearOverhead for ordered domains
-- with ℚ embedded.
--
-- Let K be an ordered domain with an embedding ι : ℚ → K such that every
-- element is bounded above by some ι M (`Bounded`) and K has no infinitesimals
-- (`NoInfinitesimals` of the additive group). Then, in the additive monoid of K,
--
--   (∀ i → (i+1)·a ≤ (i+1)·b + d)  ⇒  a ≤ b.
--
-- Proof. Put c = a − b. Then (i+1)c ≤ d ≤ ι D for all i. By NoInfinitesimals
-- it suffices to show c ≤ ι q for every q > 0. Since ≤ is total, assume
-- ι q ≤ c and choose n with D + q ≤ (n+1) q (Arithmetic.RationalArchimedean).
-- Then ι (D + q) ≤ (n+1)·ι q ≤ (n+1)c ≤ ι D, so q ≤ 0, a contradiction.
-- No division in K and no existence of a rational lower bound is used.
--
-- Instances: every level of the radical tower (`tower-archimedean`).
module Arithmetic.RadicalArchimedean where

open import Algebra.Properties.CommutativeMonoid.Mult using ()
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.NoInfinitesimalsTower using (Bounded; radical-noinf; radical-bounded)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Good; tower; Level)
open import Arithmetic.RationalArchimedean using (ℚ-arch)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using () renaming (solve-∀ to solveℚ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module Over (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_)
  G : OrderedAbelianGroup _ _
  G = Lengths.group K E
  open import Algebra.Properties.CommutativeMonoid.Mult (OrderedAbelianGroup.commutativeMonoid G)
    using (_×_; ×-distrib-+)

  -- LinearOverhead.Archimedean for the additive monoid of K
  open import Arithmetic.LinearOverhead (OrderedAbelianGroup.commutativeMonoid G) _≤_
    ≤-reflexive ≤-trans +-mono-≤ public using (Archimedean)

  ----------------------------------------------------------------
  -- Elementary facts about ι

  ι-neg : ∀ y → ι (ℚ.- y) ≡ - ι y
  ι-neg y = +-cancelʳ (ι y) (trans (sym (ι-+ (ℚ.- y) y)) (trans (cong ι (Q.+-inverseˡ y))
    (trans ι-0 (sym (trans (+-comm (- ι y) (ι y)) (+-inverseʳ (ι y)))))))

  ι-inj : ∀ {x y} → ι x ≡ ι y → x ≡ y
  ι-inj {x} {y} e = trans (sym (Q.+-identityʳ x)) (trans (cong (x +ℚ_) (sym (Q.+-inverseˡ y)))
    (trans (sym (Q.+-assoc x (ℚ.- y) y)) (trans (cong (_+ℚ y) (z x y e)) (Q.+-identityˡ y))))
    where
    z : ∀ x y → ι x ≡ ι y → x +ℚ ℚ.- y ≡ 0ℚ
    z x y e = ι-inj0 (trans (ι-+ x (ℚ.- y)) (trans (cong₂′ e (ι-neg y)) (+-inverseʳ (ι y))))
      where cong₂′ : ∀ {u v s t} → u ≡ v → s ≡ t → u + s ≡ v + t
            cong₂′ refl refl = refl

  ι-reflect : ∀ {x y} → ι x ≤ ι y → x ≤ℚ y
  ι-reflect {x} {y} h with Q.≤-total y x
  ... | inj₁ y≤x = Q.≤-reflexive (ι-inj (≤-antisym h (ι-≤ y≤x)))
  ... | inj₂ x≤y = x≤y

  ----------------------------------------------------------------
  -- Repeated addition

  ×-mono : ∀ n {x y} → x ≤ y → (n × x) ≤ (n × y)
  ×-mono zero h = ≤-refl
  ×-mono (suc n) h = +-mono-≤ h (×-mono n h)

  ×-ι : ∀ n q → (n × ι q) ≡ ι (ℕ→ℚ n *ℚ q)
  ×-ι zero q = sym (trans (cong ι (Q.*-zeroˡ q)) ι-0)
  ×-ι (suc n) q = trans (cong (ι q +_) (×-ι n q))
    (trans (sym (ι-+ q (ℕ→ℚ n *ℚ q))) (cong ι (sym (sid (ℕ→ℚ n) q))))
    where
    sid : ∀ x q → (1ℚ +ℚ x) *ℚ q ≡ q +ℚ x *ℚ q
    sid = solveℚ

  ----------------------------------------------------------------
  -- Main lemma

  -- If 0 < q, ι q ≤ c and (i+1) c ≤ ι D for all i, then False.
  gap : ∀ q D c → 0ℚ <ℚ q → ι q ≤ c → (∀ i → (suc i × c) ≤ ι D) → ⊥
  gap q D c 0<q ιq≤c bound = Q.≤⇒≯ q≤0 0<q
    where
    N : ℕ → ℚ
    N n = ℕ→ℚ (suc n) *ℚ q
    n = proj₁ (ℚ-arch q (D +ℚ q) 0<q)
    hn : D +ℚ q ≤ℚ N n
    hn = proj₂ (ℚ-arch q (D +ℚ q) 0<q)
    Nq≤D : N n ≤ℚ D
    Nq≤D = ι-reflect (≤-trans (≤-reflexive (sym (×-ι (suc n) q)))
      (≤-trans (×-mono (suc n) ιq≤c) (bound n)))
    q≤0 : q ≤ℚ 0ℚ
    q≤0 = Q.≤-trans (Q.≤-reflexive (solveℚ' D q))
      (Q.≤-trans (Q.+-monoˡ-≤ (ℚ.- D) (Q.≤-trans hn Nq≤D)) (Q.≤-reflexive (Q.+-inverseʳ D)))
      where
      solveℚ' : ∀ x y → y ≡ (x +ℚ y) +ℚ ℚ.- x
      solveℚ' = solveℚ

  archimedean : Bounded K ι → NoInfinitesimals G ι → Archimedean
  archimedean Bd NI a b d h = a≤b
    where
    D = proj₁ (Bd d)
    d≤D = proj₂ (Bd d)
    c = a + - b
    a≡ : a ≡ c + b
    a≡ = solve 2 (λ a b → a := ((a :+ (:- b)) :+ b)) refl a b
    step : ∀ i → (suc i × c) ≤ d
    step i = OrderedAbelianGroup.cancelʳ G {suc i × c} {d} {suc i × b}
      (≤-trans (≤-reflexive (sym (×-distrib-+ c b (suc i))))
        (≤-trans (≤-reflexive (cong (suc i ×_) (sym a≡)))
          (≤-trans (h i) (≤-reflexive (+-comm (suc i × b) d)))))
    c≤ιq : ∀ q → 0ℚ <ℚ q → c ≤ ι q
    c≤ιq q 0<q with ≤-total c (ι q)
    ... | inj₁ c≤ = c≤
    ... | inj₂ ιq≤c = ⊥-elim (gap q D c 0<q ιq≤c (λ i → ≤-trans (step i) d≤D))
    a≤b : a ≤ b
    a≤b = OrderedAbelianGroup.cancelʳ G {a} {b} {k = - b}
      (≤-trans (NI c c≤ιq) (≤-reflexive (sym (+-inverseʳ b))))

-- Every level of the radical tower is Archimedean.
tower-archimedean : ∀ ps (G : Good ps) →
  let L = tower ps G in Over.Archimedean (Level.K L) (Level.embedding L)
tower-archimedean ps G = Over.archimedean K embedding (radical-bounded ps G) (radical-noinf ps G)
  where open Level (tower ps G)
