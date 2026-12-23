{-# OPTIONS --safe --without-K #-}
-- Directional support values of finite lists of rational points, and the pointwise
-- inequalities behind monotonicity and submodularity of mean-width-like prices.
--
-- For a direction u, `IsMax u A m` says that m = max_{x ∈ A} ⟨u,x⟩ (relationally, so
-- no empty maximum is needed). With h A u the support value of conv A:
--   support-union   h(A ++ B) = max (h A) (h B)
--   support-mono    A ⊆ B ⇒ h A ≤ h B
--   support-inter   I ⊆ A, I ⊆ B, I nonempty ⇒ h I ≤ h A and h I ≤ h B
--   support-sub     h(A ++ B) + h I ≤ h A + h B        (I nonempty, I ⊆ A, I ⊆ B)
-- Nonemptiness of I is necessary: `IsMax-[]` shows h [] does not exist, and for
-- I = [] the inequality is false (A = [(-5,0)], B = [(-7,0)], u = (1,0): -5 ≤ -12 fails).
-- The pointwise statement uses the support function of the hull of the lists; no integral
-- is involved. Support values of the hull equal those of the list since ⟨u,·⟩ is linear.
module Arithmetic.SupportFunction where

open import Arithmetic.ConvexSplit using (Point)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _+_; _*_; _≤_; _⊔_)
import Data.Rational.Properties as Q
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

dot : Point → Point → ℚ
dot (u₁ , u₂) (x , y) = u₁ * x + u₂ * y

-- m is the maximum of ⟨u,·⟩ over A.
record IsMax (u : Point) (A : List Point) (m : ℚ) : Set where
  constructor ismax
  field
    attained : ∃ λ p → p ∈ A × dot u p ≡ m
    bound    : ∀ {p} → p ∈ A → dot u p ≤ m

IsMax-[] : ∀ {u m} → IsMax u [] m → ⊥
IsMax-[] m with IsMax.attained m
... | _ , () , _

-- A nonempty list has a maximum (by folding _⊔_ over the list).
max-exists : ∀ u x A → ∃ λ m → IsMax u (x ∷ A) m
max-exists u x [] = dot u x , ismax (x , here' , refl) (λ { {p} (here refl) → Q.≤-refl })
  where here' = here refl
max-exists u x (y ∷ A) with max-exists u y A
... | m , M = dot u x ⊔ m , ismax att bd
  where
  att : ∃ λ p → p ∈ (x ∷ y ∷ A) × dot u p ≡ dot u x ⊔ m
  att with Q.⊔-sel (dot u x) m
  ... | inj₁ eq = x , here refl , sym eq
  ... | inj₂ eq with IsMax.attained M
  ...   | p , p∈ , e = p , there p∈ , trans e (sym eq)
  bd : ∀ {p} → p ∈ (x ∷ y ∷ A) → dot u p ≤ dot u x ⊔ m
  bd (here refl) = Q.p≤p⊔q _ _
  bd (there q) = Q.≤-trans (IsMax.bound M q) (Q.p≤q⊔p (dot u x) m)

-- Union: the support value of A ++ B is the larger of the two.
support-union : ∀ {u A B a b} → IsMax u A a → IsMax u B b → IsMax u (A ++ B) (a ⊔ b)
support-union {u} {A} {B} {a} {b} MA MB = ismax att bd
  where
  att : ∃ λ p → p ∈ (A ++ B) × dot u p ≡ a ⊔ b
  att with Q.⊔-sel a b
  ... | inj₁ eq with IsMax.attained MA
  ...   | p , p∈ , e = p , ∈-++⁺ˡ p∈ , trans e (sym eq)
  att | inj₂ eq with IsMax.attained MB
  ...   | p , p∈ , e = p , ∈-++⁺ʳ A p∈ , trans e (sym eq)
  bd : ∀ {p} → p ∈ (A ++ B) → dot u p ≤ a ⊔ b
  bd {p} m with ∈-++⁻ A m
  ... | inj₁ q = Q.≤-trans (IsMax.bound MA q) (Q.p≤p⊔q a b)
  ... | inj₂ q = Q.≤-trans (IsMax.bound MB q) (Q.p≤q⊔p a b)

-- Monotonicity under inclusion of lists.
support-mono : ∀ {u A B a b} → IsMax u A a → IsMax u B b → (∀ {p} → p ∈ A → p ∈ B) → a ≤ b
support-mono MA MB sub with IsMax.attained MA
... | p , p∈ , e = subst (λ t → t ≤ _) e (IsMax.bound MB (sub p∈))

-- A sublist has a smaller support value (this gives h I ≤ h A and h I ≤ h B).
support-inter-≤ : ∀ {u A B I a b i} → IsMax u A a → IsMax u B b → IsMax u I i →
  (∀ {p} → p ∈ I → p ∈ A) → (∀ {p} → p ∈ I → p ∈ B) → i ≤ a × i ≤ b
support-inter-≤ MA MB MI IA IB = support-mono MI MA IA , support-mono MI MB IB

-- Pointwise submodularity: h(A ++ B) + h I ≤ h A + h B.
support-sub : ∀ {u A B I a b i} → IsMax u A a → IsMax u B b → IsMax u I i →
  (∀ {p} → p ∈ I → p ∈ A) → (∀ {p} → p ∈ I → p ∈ B) → (a ⊔ b) + i ≤ a + b
support-sub {a = a} {b} {i} MA MB MI IA IB with Q.⊔-sel a b | support-inter-≤ MA MB MI IA IB
... | inj₁ eq | _ , ib = Q.≤-trans (Q.+-monoˡ-≤ i (Q.≤-reflexive eq)) (Q.+-monoʳ-≤ a ib)
... | inj₂ eq | ia , _ = Q.≤-trans (Q.+-monoˡ-≤ i (Q.≤-reflexive eq)) (Q.≤-trans (Q.+-monoʳ-≤ b ia) (Q.≤-reflexive (Q.+-comm b a)))
