{-# OPTIONS --safe --without-K #-}
-- A finite family of strict failures can be rescaled to a unit gap.
-- Their joint impossibility yields a nonempty product of target inequalities.
module Arithmetic.MonomialCone where

open import Arithmetic.FarkasComplete using (Row; row; _⊕_; 0ᵛ; _+ᵛ_; Sat)
open import Arithmetic.IntegralFarkas using (Sum; empty; use; join; alternative)
open import Algebra.RationalAMGM using (ν; ν-+)
open import Rational.IntegerEmbedding using (injective)
import Data.Integer.Properties as Z
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as N
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _<_) renaming (_+_ to _+q_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; map; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith)
import Data.Vec.Properties as V
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

private variable d : ℕ

Word : ℕ → Set
Word = Vec ℕ

Rule : ℕ → Set
Rule d = Word d × Word d

unit : Word d
unit {d} = replicate d 0

infixl 6 _∙_
_∙_ : Word d → Word d → Word d
_∙_ = zipWith _+_

unitˡ : (x : Word d) → unit ∙ x ≡ x
unitˡ = V.zipWith-identityˡ N.+-identityˡ

unitʳ : (x : Word d) → x ∙ unit ≡ x
unitʳ = V.zipWith-identityʳ N.+-identityʳ

comm : (x y : Word d) → x ∙ y ≡ y ∙ x
comm = V.zipWith-comm N.+-comm

assoc : (x y z : Word d) → x ∙ y ∙ z ≡ x ∙ (y ∙ z)
assoc = V.zipWith-assoc N.+-assoc

exchange : (x y z w : Word d) → (x ∙ y) ∙ (z ∙ w) ≡ (x ∙ z) ∙ (y ∙ w)
exchange x y z w = trans (assoc x y (z ∙ w)) (trans (cong (x ∙_)
  (trans (sym (assoc y z w)) (trans (cong (_∙ w) (comm y z)) (assoc z y w))))
  (sym (assoc x z (y ∙ w))))

-- A product of k members of S, with repetitions allowed.
data Batch (S : List (Rule d)) : ℕ → Word d → Word d → Set where
  none : Batch S 0 unit unit
  single : ∀ {p q} → (p , q) ∈ S → Batch S 1 p q
  both : ∀ {k l p q r s} → Batch S k p q → Batch S l r s →
    Batch S (k + l) (p ∙ r) (q ∙ s)

diff : Word d → Word d → Vec ℚ d
diff [] [] = []
diff (x ∷ p) (y ∷ q) = (ν x +q (- ν y)) ∷ diff p q

given fail : Rule d → Row d
given (p , q) = row (diff p q) 0ℚ
fail  (u , v) = row (diff v u) (- 1ℚ)

system : List (Rule d) → List (Rule d) → List (Row d)
system S T = map given S ++ map fail T

-- P·V = Q·U, where P ≤ Q is a product of assumptions and U ≤ V
-- a nonempty product of targets. Hence P·U ≤ P·V with catalyst P.
record Balance (S T : List (Rule d)) : Set where
  constructor balance
  field
    m k : ℕ
    P Q′ U V′ : Word d
    assumptions : Batch S m P Q′
    targets : Batch T (suc k) U V′
    equal : P ∙ V′ ≡ Q′ ∙ U

private
  reflect : (x y : Word d) → diff x y ≡ 0ᵛ → x ≡ y
  reflect [] [] e = refl
  reflect (i ∷ x) (j ∷ y) e = cong₂ _∷_ (Z.+-injective (injective
    (trans (sym (recover (ν i) (ν j)))
      (trans (cong (_+q ν j) (V.∷-injectiveˡ e)) (Q.+-identityˡ (ν j))))))
    (reflect x y (V.∷-injectiveʳ e))
    where
    recover : ∀ a b → (a +q (- b)) +q b ≡ a
    recover = solve-∀

  diff-∙ : (a b c e : Word d) → diff a b +ᵛ diff c e ≡ diff (a ∙ c) (b ∙ e)
  diff-∙ [] [] [] [] = refl
  diff-∙ (i ∷ a) (j ∷ b) (k ∷ c) (l ∷ e) =
    cong₂ _∷_ (trans (collect (ν i) (ν j) (ν k) (ν l))
      (cong₂ _+q_ (sym (ν-+ i k)) (cong (-_) (sym (ν-+ j l))))) (diff-∙ a b c e)
    where
    collect : ∀ x y z w → (x +q (- y)) +q (z +q (- w)) ≡ (x +q z) +q (- (y +q w))
    collect = solve-∀

  diff-unit : diff (unit {d}) unit ≡ 0ᵛ
  diff-unit {zero} = refl
  diff-unit {suc n} = cong (0ℚ ∷_) (diff-unit {n})

  total : ℕ → Word d → Word d → Word d → Word d → Row d
  total k p q u v = row (diff (p ∙ v) (q ∙ u)) (- ν k)

  data Read (S T : List (Rule d)) : Row d → Set where
    read : ∀ {m k p q u v} → Batch S m p q → Batch T k u v → Read S T (total k p q u v)

  leaf : ∀ {S T : List (Rule d)} {r} → r ∈ system S T → Read S T r
  leaf {S = S} {T} h with ∈-++⁻ (map given S) h
  ... | inj₁ g = from-rule (∈-map⁻ given g)
    where
    from-rule : ∀ {r} → (∃ λ a → a ∈ S × r ≡ given a) → Read S T r
    from-rule ((p , q) , mem , refl) = subst (Read S T)
      (cong (λ x → row x 0ℚ) (cong₂ diff (unitʳ p) (unitʳ q))) (read (single mem) none)
  ... | inj₂ g = from-target (∈-map⁻ fail g)
    where
    from-target : ∀ {r} → (∃ λ a → a ∈ T × r ≡ fail a) → Read S T r
    from-target ((u , v) , mem , refl) = subst (Read S T)
      (cong (λ x → row x (- 1ℚ)) (cong₂ diff (unitˡ v) (unitˡ u))) (read none (single mem))

  combine : ∀ {S T : List (Rule d)} {r s} → Read S T r → Read S T s → Read S T (r ⊕ s)
  combine {S = S} {T} (read {_} {k} {p} {q} {u} {v} a b) (read {_} {l} {p′} {q′} {u′} {v′} c e) =
    subst (Read S T) (sym (cong₂ row
      (trans (diff-∙ (p ∙ v) (q ∙ u) (p′ ∙ v′) (q′ ∙ u′))
        (cong₂ diff (exchange p v p′ v′) (exchange q u q′ u′)))
      (trans (sym (Q.neg-distrib-+ (ν k) (ν l))) (cong (-_) (sym (ν-+ k l))))))
      (read (both a c) (both b e))

  decode : ∀ {S T : List (Rule d)} {r} → Sum (system S T) r → Read S T r
  decode {S = S} {T} empty = subst (Read S T)
    (cong (λ x → row x 0ℚ) (trans (cong₂ diff (unitˡ unit) (unitˡ unit)) diff-unit))
    (read none none)
  decode (use m) = leaf m
  decode (join a b) = combine (decode a) (decode b)

  finish : ∀ {S T : List (Rule d)} {r} → Read S T r → Row.a r ≡ 0ᵛ → Row.b r < 0ℚ → Balance S T
  finish (read {_} {zero} a b) e lt = ⊥-elim (Q.<-irrefl refl lt)
  finish (read {m} {suc k} {p} {q} {u} {v} a b) e lt =
    balance m k p q u v a b (reflect (p ∙ v) (q ∙ u) e)

separate : (S T : List (Rule d)) →
  (∃ λ t → All (Sat t) (system S T)) ⊎ Balance S T
separate S T with alternative (system S T)
... | inj₁ ok = inj₁ ok
... | inj₂ (b , lt , h) = inj₂ (finish (decode h) refl lt)
