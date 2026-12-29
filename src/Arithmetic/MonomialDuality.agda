{-# OPTIONS --safe --without-K #-}
-- Pure monomial comparisons, including a finite disjunction of targets.
module Arithmetic.MonomialDuality where

open import Arithmetic.MonomialCone
open import Arithmetic.FarkasComplete using (Sat; dot; dot-+)
open import Algebra.RationalAMGM using (ν; ν-+; ν-mono)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; z≤n; s≤s)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; -_; _*_) renaming (_+_ to _+q_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

private variable d : ℕ

-- The least translation-invariant preorder containing the rules.
data Le (S : List (Rule d)) : Word d → Word d → Set where
  id : ∀ {p} → Le S p p
  rule : ∀ {p q} → (p , q) ∈ S → Le S p q
  chain : ∀ {p q r} → Le S p q → Le S q r → Le S p r
  product : ∀ {p q r s} → Le S p q → Le S r s → Le S (p ∙ r) (q ∙ s)

replay : ∀ {S : List (Rule d)} {k p q} → Batch S k p q → Le S p q
replay none = id
replay (single m) = rule m
replay (both a b) = product (replay a) (replay b)

power : ℕ → Word d → Word d
power zero x = unit
power (suc n) x = x ∙ power n x

power-add : ∀ i j (x : Word d) → power (i + j) x ≡ power i x ∙ power j x
power-add zero j x = sym (unitˡ (power j x))
power-add (suc i) j x = trans (cong (x ∙_) (power-add i j x)) (sym (assoc x (power i x) (power j x)))

-- A witness records the exponent minus one and an actual derivation.
Catalytic : List (Rule d) → Word d → Word d → Set
Catalytic S u v = ∃ λ k → ∃ λ w → Le S (w ∙ power (suc k) u) (w ∙ power (suc k) v)

catalyse : ∀ {S T : List (Rule d)} (b : Balance S T) →
  Le S (Balance.P b ∙ Balance.U b) (Balance.P b ∙ Balance.V′ b)
catalyse {S = S} (balance _ _ p q u v h _ eq) =
  subst (Le S (p ∙ u)) (sym eq) (product (replay h) id)

private
  same : ∀ {u v : Word d} {k p q} → Batch ((u , v) ∷ []) k p q → p ≡ power k u × q ≡ power k v
  same none = refl , refl
  same {u = u} {v} (single (here refl)) = sym (unitʳ u) , sym (unitʳ v)
  same (single (there ()))
  same {u = u} {v} (both {i} {j} a b) with same a | same b
  ... | e , f | g , h = trans (cong₂ _∙_ e g) (sym (power-add i j u)) ,
                         trans (cong₂ _∙_ f h) (sym (power-add i j v))

extract : ∀ {S : List (Rule d)} {u v} → Balance S ((u , v) ∷ []) → Catalytic S u v
extract {S = S} b with same (Balance.targets b)
... | e , f = Balance.k b , Balance.P b ,
  subst₂ (Le S) (cong (Balance.P b ∙_) e) (cong (Balance.P b ∙_) f) (catalyse b)

price : Vec ℚ d → Word d → ℚ
price [] [] = 0ℚ
price (t ∷ ts) (x ∷ xs) = ν x * t +q price ts xs

price-∙ : (t : Vec ℚ d) (p q : Word d) → price t (p ∙ q) ≡ price t p +q price t q
price-∙ [] [] [] = refl
price-∙ (t ∷ ts) (x ∷ xs) (y ∷ ys) = trans
  (cong₂ _+q_ (cong (_* t) (ν-+ x y)) (price-∙ ts xs ys))
  (collect (ν x) (ν y) t (price ts xs) (price ts ys))
  where
  collect : ∀ a b t c e → (a +q b) * t +q (c +q e) ≡ (a * t +q c) +q (b * t +q e)
  collect = solve-∀

private
  restore : (t : Vec ℚ d) (p q : Word d) → dot (diff p q) t +q price t q ≡ price t p
  restore [] [] [] = refl
  restore (t ∷ ts) (x ∷ xs) (y ∷ ys) = trans
    (move (ν x) (ν y) t (dot (diff xs ys) ts) (price ts ys))
    (cong (ν x * t +q_) (restore ts xs ys))
    where
    move : ∀ a b t z w → ((a +q (- b)) * t +q z) +q (b * t +q w) ≡ a * t +q (z +q w)
    move = solve-∀

Valid : List (Rule d) → Vec ℚ d → Set
Valid S t = ∀ {p q} → (p , q) ∈ S → price t p ≤ price t q

Reject : List (Rule d) → Vec ℚ d → Set
Reject T t = ∀ {u v} → (u , v) ∈ T → price t v < price t u

sound : ∀ {S : List (Rule d)} {t p q} → Valid S t → Le S p q → price t p ≤ price t q
sound h id = Q.≤-refl
sound h (rule m) = h m
sound {t = t} h (chain a b) = Q.≤-trans (sound {t = t} h a) (sound {t = t} h b)
sound {t = t} h (product {p} {q} {r} {s} a b) =
  subst₂ _≤_ (sym (price-∙ t p r)) (sym (price-∙ t q s)) (Q.+-mono-≤ (sound {t = t} h a) (sound {t = t} h b))

private
  plus-strict : (t : Vec ℚ d) {p q r s : Word d} → price t p < price t q → price t r ≤ price t s →
    price t (p ∙ r) < price t (q ∙ s)
  plus-strict t {p} {q} {r} {s} a b =
    subst₂ _<_ (sym (price-∙ t p r)) (sym (price-∙ t q s)) (Q.+-mono-<-≤ a b)

  grow : (t : Vec ℚ d) (x y : Word d) → price t x < price t y →
    ∀ k → price t (power (suc k) x) < price t (power (suc k) y)
  grow t x y h zero = plus-strict t {x} {y} {unit} {unit} h Q.≤-refl
  grow t x y h (suc k) = plus-strict t {x} {y} {power (suc k) x} {power (suc k) y}
    h (Q.<⇒≤ (grow t x y h k))

Universal : List (Rule d) → Word d → Word d → Set
Universal S u v = ∀ t → Valid S t → price t u ≤ price t v

catalytic-sound : ∀ {S : List (Rule d)} {u v} → Catalytic S u v → Universal S u v
catalytic-sound {u = u} {v} (k , w , h) t valid = Q.≮⇒≥ λ lt →
  Q.<-irrefl refl (Q.<-≤-trans
    (subst₂ _<_ (sym (price-∙ t w (power (suc k) v))) (sym (price-∙ t w (power (suc k) u)))
      (Q.+-monoʳ-< (price t w) (grow t v u lt k))) (sound {t = t} valid h))

private
  interpret : (S T : List (Rule d)) (t : Vec ℚ d) → All (Sat t) (system S T) → Valid S t × Reject T t
  interpret S T t h = valid , reject
    where
    valid : Valid S t
    valid {p} {q} mem = subst₂ _≤_ (restore t p q) (Q.+-identityˡ (price t q))
      (Q.+-monoˡ-≤ (price t q) (All.lookup (AP.map⁻ {f = given} (AP.++⁻ˡ (map given S) h)) mem))
    reject : Reject T t
    reject {u} {v} mem = subst₂ _<_ (restore t v u) (Q.+-identityˡ (price t u))
      (Q.+-monoˡ-< (price t u) (Q.≤-<-trans
        (All.lookup (AP.map⁻ {f = fail} (AP.++⁻ʳ (map given S) h)) mem)
        (Q.neg-antimono-< (Q.positive⁻¹ 1ℚ))))

decide : (S T : List (Rule d)) → (∃ λ t → Valid S t × Reject T t) ⊎ Balance S T
decide S T with separate S T
... | inj₁ (t , h) = inj₁ (t , interpret S T t h)
... | inj₂ b = inj₂ b

duality : (S : List (Rule d)) (u v : Word d) →
  (∃ λ t → Valid S t × price t v < price t u) ⊎ Catalytic S u v
duality S u v with decide S ((u , v) ∷ [])
... | inj₁ (t , h , f) = inj₁ (t , h , f (here refl))
... | inj₂ b = inj₂ (extract b)

complete : ∀ {S : List (Rule d)} {u v} → Universal S u v → Catalytic S u v
complete {S = S} {u} {v} all with duality S u v
... | inj₁ (t , h , lt) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans lt (all t h)))
... | inj₂ c = c
