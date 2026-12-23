{-# OPTIONS --safe --without-K #-}
-- Irrationality of √e over a quadratic extension.
--
-- `Irr K d` says d is not a square in K in the strong sense used by
-- Arithmetic.RadicalOrderOver: a² = d b² forces a = b = 0.
--
-- Step lemma. Let p > 0 with Irr K p, and let K[√p] be the extension of
-- Arithmetic.RadicalOrderOver. If Irr K e and Irr K (p e), then
-- Irr K[√p] e. Proof: for b = b₀ + b₁√p put b̄ = b₀ − b₁√p, N = b b̄ ∈ K,
-- and c = a b̄ = c₀ + c₁√p. From a² = e b² we get c² = e N², that is
--   c₀² + p c₁² = e N²   and   2 c₀ c₁ = 0.
-- If c₁ = 0 then c₀² = e N², so N = 0 by Irr K e. If c₀ = 0 then
-- (p c₁)² = (p e) N², so N = 0 by Irr K (p e). N = b₀² − p b₁² = 0 gives
-- b = 0 by Irr K p, and then a² = 0 gives a = 0 (K[√p] has no zero divisors).
-- No inverses and no characteristic assumption beyond the order are used.
module Arithmetic.RadicalIrrStep where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

Irr : (K : OrderedDomain) → OrderedDomain.Carrier K → Set
Irr K d = ∀ a b → a * a ≡ d * (b * b) → a ≡ 0# × b ≡ 0#
  where open OrderedDomain K using (_*_; 0#)

module Step (K : OrderedDomain) (p : OrderedDomain.Carrier K) (0<p : Lemmas._<_ K (OrderedDomain.0# K) p)
  (irrP : Irr K p) where
  open OrderedDomain K using (Carrier; _+_; _*_; -_; 0#; 1#; _≤_; no-zero-divisors)
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  module X = Order K
  module E = X.Ext p 0<p irrP
  module LE = Lemmas E.extension

  private
    -- x + x = 0 forces x = 0
    double-zero : ∀ {x} → x + x ≡ 0# → x ≡ 0#
    double-zero {x} h with ≤-total 0# x
    ... | inj₁ 0≤x = ≤-antisym (≤-trans (≤-reflexive (sym (+-identityʳ x))) (≤-trans (+-monoʳ-≤ x 0≤x) (≤-reflexive h))) 0≤x
    ... | inj₂ x≤0 = ≤-antisym x≤0 (≤-trans (≤-reflexive (sym h)) (≤-trans (+-monoˡ-≤ x x≤0) (≤-reflexive (+-identityˡ x))))

    sub-zero : ∀ {x y} → x + - y ≡ 0# → x ≡ y
    sub-zero {x} {y} h = trans (back x y) (trans (cong (λ t → t + y) h) (+-identityˡ y))
      where
      back : ∀ x y → x ≡ x + - y + y
      back = λ x y → solve 2 (λ x y → x := ((x :+ (:- y)) :+ y)) refl x y

    p00 : p * (0# * 0#) ≡ 0#
    p00 = trans (cong (p *_) (*-zeroˡ 0#)) (*-zeroʳ p)

    N : Carrier → Carrier → Carrier
    N b0 b1 = b0 * b0 + - (p * (b1 * b1))

    conj-product : ∀ b0 b1 → (b0 , b1) E.⊗ (b0 , - b1) ≡ E.emb (N b0 b1)
    conj-product b0 b1 = cong₂ _,_ (s₁ p b0 b1) (s₂ b0 b1)
      where
      s₁ : ∀ p b0 b1 → b0 * b0 + p * (b1 * (- b1)) ≡ b0 * b0 + - (p * (b1 * b1))
      s₁ = λ p b0 b1 → solve 3 (λ p b0 b1 → ((b0 :* b0) :+ (p :* (b1 :* (:- b1)))) := ((b0 :* b0) :+ (:- (p :* (b1 :* b1))))) refl p b0 b1
      s₂ : ∀ b0 b1 → b0 * (- b1) + b1 * b0 ≡ 0#
      s₂ = λ b0 b1 → solve 2 (λ b0 b1 → ((b0 :* (:- b1)) :+ (b1 :* b0)) := con (+ 0)) refl b0 b1

    id3 : ∀ p c → (p * c) * (p * c) ≡ p * (p * (c * c))
    id3 = λ p c → solve 2 (λ p c → ((p :* c) :* (p :* c)) := (p :* (p :* (c :* c)))) refl p c

    id4 : ∀ p e n → p * (e * (n * n)) ≡ (p * e) * (n * n)
    id4 = λ p e n → solve 3 (λ p e n → (p :* (e :* (n :* n))) := ((p :* e) :* (n :* n))) refl p e n

    module ES = LE.S
    open ES using () renaming (solve to esolve; _:*_ to _*e_; _:=_ to _=e_)

    e-id1 : ∀ a bb → (a E.⊗ bb) E.⊗ (a E.⊗ bb) ≡ (a E.⊗ a) E.⊗ (bb E.⊗ bb)
    e-id1 = λ a bb → esolve 2 (λ a bb → ((a *e bb) *e (a *e bb)) =e ((a *e a) *e (bb *e bb))) refl a bb

    e-id2 : ∀ ee b bb → (ee E.⊗ (b E.⊗ b)) E.⊗ (bb E.⊗ bb) ≡ ee E.⊗ ((b E.⊗ bb) E.⊗ (b E.⊗ bb))
    e-id2 = λ ee b bb → esolve 3 (λ ee b bb → (((ee *e (b *e b)) *e (bb *e bb)) =e (ee *e ((b *e bb) *e (b *e bb))))) refl ee b bb

  module _ (e : Carrier) (irrE : Irr K e) (irrPE : Irr K (p * e)) where
    private
      N≡0 : ∀ c0 c1 n → c0 * c1 + c1 * c0 ≡ 0# → c0 * c0 + p * (c1 * c1) ≡ e * (n * n) → n ≡ 0#
      N≡0 c0 c1 n h1 h2 = go (no-zero-divisors {c0} {c1} (double-zero (trans (cong (λ t → c0 * c1 + t) (*-comm c0 c1)) h1)))
        where
        go : c0 ≡ 0# ⊎ c1 ≡ 0# → n ≡ 0#
        go (inj₂ refl) = proj₂ (irrE c0 n (trans (sym (trans (cong (λ t → c0 * c0 + t) p00) (+-identityʳ (c0 * c0)))) h2))
        go (inj₁ refl) = proj₂ (irrPE (p * c1) n (trans (id3 p c1) (trans (cong (p *_) pc) (id4 p e n))))
          where
          pc : p * (c1 * c1) ≡ e * (n * n)
          pc = trans (sym (trans (cong (λ t → t + p * (c1 * c1)) (*-zeroˡ 0#)) (+-identityˡ _))) h2

      zero-case : ∀ a → a E.⊗ a ≡ E.zeroR → a ≡ E.zeroR
      zero-case a h = pick (E.domain {a} {a} h)
        where
        pick : a ≡ E.zeroR ⊎ a ≡ E.zeroR → a ≡ E.zeroR
        pick (inj₁ z) = z
        pick (inj₂ z) = z

    -- K[√p] does not contain √e.
    step : Irr E.extension (E.emb e)
    step (a0 , a1) (b0 , b1) eq = fin (irrP' (N≡0 (proj₁ c) (proj₂ c) n (cong proj₂ key) (cong proj₁ key)))
      where
      a : E.R
      a = a0 , a1
      bb : E.R
      bb = b0 , - b1
      c : E.R
      c = a E.⊗ bb
      n : Carrier
      n = N b0 b1
      key : c E.⊗ c ≡ E.emb (e * (n * n))
      key = trans (e-id1 a bb) (trans (cong (λ t → t E.⊗ (bb E.⊗ bb)) eq)
              (trans (e-id2 (E.emb e) (b0 , b1) bb)
                (trans (cong (λ t → E.emb e E.⊗ (t E.⊗ t)) (conj-product b0 b1))
                  (trans (cong (λ t → E.emb e E.⊗ t) (E.emb-⊗ n n)) (E.emb-⊗ e (n * n))))))
      irrP' : n ≡ 0# → b0 ≡ 0# × b1 ≡ 0#
      irrP' n0 = irrP b0 b1 (sub-zero n0)
      fin : b0 ≡ 0# × b1 ≡ 0# → a ≡ E.zeroR × (b0 , b1) ≡ E.zeroR
      fin (refl , refl) = zero-case a (trans eq (trans (cong (λ t → E.emb e E.⊗ t) (LE.*-zeroˡ E.zeroR)) (LE.*-zeroʳ (E.emb e)))) , refl
