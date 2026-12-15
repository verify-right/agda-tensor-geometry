{-# OPTIONS --safe --without-K #-}
-- Subgroup code-cut: a subgroup C ≤ A × B of finite abelian groups is a difunctional relation, and its
-- classes are cosets of K_A × K_B.
--
-- C is given by a Boolean table on Fin a × Fin b (the groups are on Fin a, Fin b) that contains (0,0) and is
-- closed under subtraction. Then
--   (a,b), (a′,b), (a′,b′) ∈ C  ⇒  (a,b′) ∈ C       via  (a,b) − (a′,b) + (a′,b′),
-- so `Relation.Difunctional.classes` applies. For the class k with representatives (uₖ, vₖ) ∈ C:
--   π x = k   ⇔  (x − uₖ, 0) ∈ C        (left fibre = uₖ + K_A),
--   ρ y = k   ⇔  (0, y − vₖ) ∈ C        (right fibre = vₖ + K_B).
-- No quotient group is constructed. Counting is in `Group.CodeCutCount`.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Algebra.Structures using (IsAbelianGroup)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; sym; trans; cong; cong₂; subst)
module Group.CodeCut {a b : ℕ}
  (_+ᴬ_ : Fin a → Fin a → Fin a) (-ᴬ_ : Fin a → Fin a) (0ᴬ : Fin a) (isA : IsAbelianGroup _≡_ _+ᴬ_ 0ᴬ -ᴬ_)
  (_+ᴮ_ : Fin b → Fin b → Fin b) (-ᴮ_ : Fin b → Fin b) (0ᴮ : Fin b) (isB : IsAbelianGroup _≡_ _+ᴮ_ 0ᴮ -ᴮ_)
  (C : Fin a → Fin b → Bool)
  (C0 : C 0ᴬ 0ᴮ ≡ true)
  (Csub : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true → C (x +ᴬ (-ᴬ x′)) (y +ᴮ (-ᴮ y′)) ≡ true) where

open import Finite.Partition
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe.Base using (is-just)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does)
open import Data.Nat.Base using (_+_; _*_; suc; zero)
import Data.Nat.Properties as ℕP
open import Finite.Partition using (sum-product)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Permutation using (permutation)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; sum-permute)
open import Relation.Difunctional using (Difunctional; Classes; classes)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.Group as GroupP

private
  GA : AbelianGroup _ _
  GA = record { Carrier = Fin a ; _≈_ = _≡_ ; _∙_ = _+ᴬ_ ; ε = 0ᴬ ; _⁻¹ = -ᴬ_ ; isAbelianGroup = isA }
  GB : AbelianGroup _ _
  GB = record { Carrier = Fin b ; _≈_ = _≡_ ; _∙_ = _+ᴮ_ ; ε = 0ᴮ ; _⁻¹ = -ᴮ_ ; isAbelianGroup = isB }
  module A = AbelianGroup GA
  module B = AbelianGroup GB
  module PA = GroupP A.group
  module PB = GroupP B.group

-- Group identities used below, in additive notation.
sub-add-ᴬ : ∀ x y → ((x +ᴬ (-ᴬ y)) +ᴬ y) ≡ x
sub-add-ᴬ x y = trans (A.assoc x (-ᴬ y) y) (trans (cong (x +ᴬ_) (A.inverseˡ y)) (A.identityʳ x))

sub-add-ᴮ : ∀ x y → ((x +ᴮ (-ᴮ y)) +ᴮ y) ≡ x
sub-add-ᴮ x y = trans (B.assoc x (-ᴮ y) y) (trans (cong (x +ᴮ_) (B.inverseˡ y)) (B.identityʳ x))

-- Closure under negation and addition.
Cneg : ∀ {x y} → C x y ≡ true → C (-ᴬ x) (-ᴮ y) ≡ true
Cneg h = subst₂′ (Csub C0 h)
  where subst₂′ = λ p → subst (λ t → C t _ ≡ true) (A.identityˡ _) (subst (λ t → C _ t ≡ true) (B.identityˡ _) p)

Cadd : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true → C (x +ᴬ x′) (y +ᴮ y′) ≡ true
Cadd h h′ = subst (λ t → C t _ ≡ true) (cong (_ +ᴬ_) (PA.⁻¹-involutive _))
  (subst (λ t → C _ t ≡ true) (cong (_ +ᴮ_) (PB.⁻¹-involutive _)) (Csub h (Cneg h′)))

-- Subgroups are difunctional.
difunctional : Difunctional C
difunctional {x} {x′} {y} {y′} h₁ h₂ h₃ =
  subst (λ t → C t _ ≡ true) (sub-add-ᴬ x x′)
    (subst (λ t → C _ t ≡ true) (trans (cong (_+ᴮ y′) (B.inverseʳ y)) (B.identityˡ y′)) (Cadd (Csub h₁ h₂) h₃))

------------------------------------------------------------------------
-- Classes are cosets.

-- Classes are opaque: any class structure for C works (`classes C difunctional` provides one).
module Fibres (cl : Classes C) where
  open Classes cl


  just-inj : ∀ {n} {k l : Fin n} → just k ≡ just l → k ≡ l
  just-inj refl = refl

  uv-in : ∀ k → C (u k) (v k) ≡ true
  uv-in k = ⇐iff (πu k) (ρv k)

  -- Left fibre of a class: π x = k ⇔ (x − uₖ, 0) ∈ C.
  left⇒ : ∀ {x k} → π x ≡ just k → C (x +ᴬ (-ᴬ u k)) 0ᴮ ≡ true
  left⇒ {x} {k} px = subst (λ t → C _ t ≡ true) (B.inverseʳ (v k)) (Csub (⇐iff px (ρv k)) (uv-in k))

  left⇐ : ∀ {x k} → C (x +ᴬ (-ᴬ u k)) 0ᴮ ≡ true → π x ≡ just k
  left⇐ {x} {k} h with iff⇒ (PE.subst₂ (λ s t → C s t ≡ true) (sub-add-ᴬ x (u k)) (B.identityˡ (v k)) (Cadd h (uv-in k)))
  ... | k′ , px , ry = subst (λ t → π x ≡ just t) (just-inj (trans (sym ry) (ρv k))) px

  -- Right fibre of a class: ρ y = k ⇔ (0, y − vₖ) ∈ C.
  right⇒ : ∀ {y k} → ρ y ≡ just k → C 0ᴬ (y +ᴮ (-ᴮ v k)) ≡ true
  right⇒ {y} {k} ry = subst (λ t → C t _ ≡ true) (A.inverseʳ (u k)) (Csub (⇐iff (πu k) ry) (uv-in k))

  right⇐ : ∀ {y k} → C 0ᴬ (y +ᴮ (-ᴮ v k)) ≡ true → ρ y ≡ just k
  right⇐ {y} {k} h with iff⇒ (fix (Cadd (uv-in k) h))
    where
    fix = λ p → subst (λ t → C t _ ≡ true) (A.identityʳ (u k))
            (subst (λ t → C _ t ≡ true) (trans (B.comm (v k) (y +ᴮ (-ᴮ v k))) (sub-add-ᴮ y (v k))) p)
  ... | k′ , px , ry = subst (λ t → ρ y ≡ just t) (just-inj (trans (sym px) (πu k))) ry


  ----------------------------------------------------------------------
  -- Counting

  KA : ℕ
  KA = sum {a} (λ x → ind (C x 0ᴮ))

  KB : ℕ
  KB = sum {b} (λ y → ind (C 0ᴬ y))

  add-sub-ᴬ : ∀ x t → ((x +ᴬ t) +ᴬ (-ᴬ t)) ≡ x
  add-sub-ᴬ x t = trans (A.assoc x t (-ᴬ t)) (trans (cong (x +ᴬ_) (A.inverseʳ t)) (A.identityʳ x))

  add-sub-ᴮ : ∀ x t → ((x +ᴮ t) +ᴮ (-ᴮ t)) ≡ x
  add-sub-ᴮ x t = trans (B.assoc x t (-ᴮ t)) (trans (cong (x +ᴮ_) (B.inverseʳ t)) (B.identityʳ x))

  -- Translation permutes the elements.
  translate-ᴬ : ∀ (f : Fin a → ℕ) t → sum {a} f ≡ sum {a} (λ x → f (x +ᴬ t))
  translate-ᴬ f t = sum-permute f (permutation (_+ᴬ t) (_+ᴬ (-ᴬ t)) (λ x → sub-add-ᴬ x t) (λ x → add-sub-ᴬ x t))

  translate-ᴮ : ∀ (f : Fin b → ℕ) t → sum {b} f ≡ sum {b} (λ y → f (y +ᴮ t))
  translate-ᴮ f t = sum-permute f (permutation (_+ᴮ t) (_+ᴮ (-ᴮ t)) (λ x → sub-add-ᴮ x t) (λ x → add-sub-ᴮ x t))

  left-count : ∀ k → sum {a} (λ x → ind (C (x +ᴬ (-ᴬ u k)) 0ᴮ)) ≡ KA
  left-count k = sym (translate-ᴬ (λ x → ind (C x 0ᴮ)) (-ᴬ u k))

  right-count : ∀ k → sum {b} (λ y → ind (C 0ᴬ (y +ᴮ (-ᴮ v k)))) ≡ KB
  right-count k = sym (translate-ᴮ (λ y → ind (C 0ᴬ y)) (-ᴮ v k))

  true≢false : ∀ {A : Set} → true ≡ false → A
  true≢false ()

  nothing≢just : ∀ {A : Set} {n} {k : Fin n} → nothing ≡ just k → A
  nothing≢just ()

  left-ind : ∀ x k → isk (π x) k ≡ ind (C (x +ᴬ (-ᴬ u k)) 0ᴮ)
  left-ind x k with π x in px | C (x +ᴬ (-ᴬ u k)) 0ᴮ in ck
  ... | nothing | true  = nothing≢just (trans (sym px) (left⇐ ck))
  ... | nothing | false = refl
  ... | just j  | true  with j ≟ k
  ...   | yes refl = refl
  ...   | no j≢k = ⊥-elim (j≢k (just-inj (trans (sym px) (left⇐ ck))))
  left-ind x k | just j | false with j ≟ k
  ...   | yes refl = true≢false (trans (sym (left⇒ px)) ck)
  ...   | no _ = refl

  right-ind : ∀ y k → isk (ρ y) k ≡ ind (C 0ᴬ (y +ᴮ (-ᴮ v k)))
  right-ind y k with ρ y in ry | C 0ᴬ (y +ᴮ (-ᴮ v k)) in ck
  ... | nothing | true  = nothing≢just (trans (sym ry) (right⇐ ck))
  ... | nothing | false = refl
  ... | just j  | true  with j ≟ k
  ...   | yes refl = refl
  ...   | no j≢k = ⊥-elim (j≢k (just-inj (trans (sym ry) (right⇐ ck))))
  right-ind y k | just j | false with j ≟ k
  ...   | yes refl = true≢false (trans (sym (right⇒ ry)) ck)
  ...   | no _ = refl

  sum-const : ∀ m c → sum {m} (λ _ → c) ≡ m * c
  sum-const zero c = refl
  sum-const (suc m) c = cong (c +_) (sum-const m c)

  -- |X| = n |K_A|, |Y| = n |K_B|
  X-count : sum {a} (λ x → ind (is-just (π x))) ≡ n * KA
  X-count = trans (partition π) (trans (sum-cong-≋ {n} (λ k → trans (sum-cong-≋ {a} (λ x → left-ind x k)) (left-count k))) (sum-const n KA))

  Y-count : sum {b} (λ y → ind (is-just (ρ y))) ≡ n * KB
  Y-count = trans (partition ρ) (trans (sum-cong-≋ {n} (λ k → trans (sum-cong-≋ {b} (λ y → right-ind y k)) (right-count k))) (sum-const n KB))

  ind-square : ∀ bo → ind bo * ind bo ≡ ind bo
  ind-square true = refl
  ind-square false = refl

  -- A pair outside C is never matched by a class.
  zero-term : ∀ x y k → C x y ≡ false → isk (π x) k * isk (ρ y) k ≡ 0
  zero-term x y k ck with π x in px | ρ y in ry
  ... | nothing | _ = refl
  ... | just j | nothing = ℕP.*-zeroʳ (isk (just j) k)
  ... | just j | just l with j ≟ k | l ≟ k
  ...   | yes refl | yes refl = true≢false (trans (sym (⇐iff px ry)) ck)
  ...   | no _ | _ = refl
  ...   | yes refl | no _ = ℕP.*-zeroʳ 1

  class-sum : ∀ x y → ind (C x y) ≡ sum {n} (λ k → isk (π x) k * isk (ρ y) k)
  class-sum x y with C x y in ck
  ... | false = sym (trans (sum-cong-≋ {n} (λ k → zero-term x y k ck)) (zeros-n n))
    where zeros-n : ∀ m → sum {m} (λ _ → 0) ≡ 0
          zeros-n m = trans (sum-const m 0) (ℕP.*-zeroʳ m)
  ... | true with iff⇒ ck
  ...   | k₀ , px , ry = sym (trans (cong₂ (λ p q → sum {n} (λ k → isk p k * isk q k)) px ry)
                              (trans (sum-cong-≋ {n} (λ k → ind-square (does (k₀ ≟ k)))) (one-hit k₀)))

  -- |C| = n |K_A| |K_B|
  C-count : sum {a} (λ x → sum {b} (λ y → ind (C x y))) ≡ n * (KA * KB)
  C-count = trans (sum-cong-≋ {a} (λ x → sum-cong-≋ {b} (λ y → class-sum x y)))
    (trans (sum-cong-≋ {a} (λ x → ∑-comm (λ y k → isk (π x) k * isk (ρ y) k)))
      (trans (∑-comm (λ x k → sum {b} (λ y → isk (π x) k * isk (ρ y) k)))
        (trans (sum-cong-≋ {n} (λ k → sum-product (λ x → isk (π x) k) (λ y → isk (ρ y) k)))
          (trans (sum-cong-≋ {n} (λ k → cong₂ _*_
                    (trans (sum-cong-≋ {a} (λ x → left-ind x k)) (left-count k))
                    (trans (sum-cong-≋ {b} (λ y → right-ind y k)) (right-count k))))
            (sum-const n (KA * KB))))))

  -- n · |C| = |X| · |Y|
  code-cut : n * sum {a} (λ x → sum {b} (λ y → ind (C x y)))
           ≡ sum {a} (λ x → ind (is-just (π x))) * sum {b} (λ y → ind (is-just (ρ y)))
  code-cut = trans (cong (n *_) C-count) (trans (solve 3 (λ n ka kb → n :* (n :* (ka :* kb)) := (n :* ka) :* (n :* kb)) refl n KA KB)
    (sym (cong₂ _*_ X-count Y-count)))
    where open +-*-Solver
