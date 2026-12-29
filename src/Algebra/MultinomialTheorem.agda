{-# OPTIONS --safe --without-K #-}
-- Multinomial theorem in a commutative semiring.
--
-- For terms t₁,…,t_s and n ∈ ℕ,
--   (t₁ + ⋯ + t_s)ⁿ  ≈  Σ_{c} multinomial(c) · t₁^{c₁} ⋯ t_s^{c_s},
-- the sum over the count vectors c ∈ ℕˢ with Σ c = n, listed by `comps s n`.  The coefficient is
-- `Arithmetic.Multinomial.multinomial`, embedded in the semiring as c·1.
-- Proof: induction on the number of terms.  The binomial theorem of the standard library
-- (`Algebra.Properties.CommutativeSemiring.Binomial.theorem`) splits off the first term, and
-- multinomial (k ∷ c) = C(k + Σ c, k) · multinomial c matches C(n,k) when Σ c = n - k.
-- Reference: R. P. Stanley, Enumerative Combinatorics Vol. 1, 2nd ed., §1.2.
-- Grouping the monomials by exponent is `Arithmetic.FibreAggregation.aggregate`.
open import Algebra.Bundles using (CommutativeSemiring)
module Algebra.MultinomialTheorem {c ℓ} (S : CommutativeSemiring c ℓ) where

open CommutativeSemiring S renaming (zero to *-zero)
open import Relation.Binary.Reasoning.Setoid setoid
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Combinatorics using (_C_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base as List using (List; []; _∷_; _++_; map; foldr; concatMap; tabulate; length)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁺; tabulate⁺)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congʳ; ×-assoc-*; ×1-homo-*)
import Algebra.Properties.Semiring.Sum semiring as Σ
import Algebra.Properties.CommutativeSemiring.Binomial S as B
import Arithmetic.Multinomial as M

lsum : List Carrier → Carrier
lsum = foldr _+_ 0#

ι : ℕ → Carrier
ι n = n × 1#

-- t₁^{c₁} ⋯ t_s^{c_s}
mon : List Carrier → List ℕ → Carrier
mon (t ∷ ts) (i ∷ c) = (t ^ i) * mon ts c
mon _ _ = 1#

-- The count vectors of length s with sum n.
comps : ℕ → ℕ → List (List ℕ)
comps zero zero = [] ∷ []
comps zero (suc n) = []
comps (suc s) n = concatMap (λ k → map (toℕ k ∷_) (comps s (n ∸ toℕ k))) (tabulate {n = suc n} id)

All-concatMap : ∀ {A B : Set} {P : B → Set} (f : A → List B) {xs} →
  All (λ x → All P (f x)) xs → All P (concatMap f xs)
All-concatMap f [] = []
All-concatMap f (h ∷ hs) = ++⁺ h (All-concatMap f hs)

comps-sum : ∀ s n → All (λ c → M.sum c ≡ n) (comps s n)
comps-sum zero zero = ≡.refl ∷ []
comps-sum zero (suc n) = []
comps-sum (suc s) n = All-concatMap _ (tabulate⁺ λ k →
  map⁺ (All.map (λ {c} e → ≡.trans (cong (toℕ k ℕ.+_) e) (ℕP.m+[n∸m]≡n (ℕP.≤-pred (toℕ<n k))))
    (comps-sum s (n ∸ toℕ k))))

------------------------------------------------------------------------
-- Sums of lists

lsum-++ : ∀ xs ys → lsum (xs ++ ys) ≈ lsum xs + lsum ys
lsum-++ [] ys = sym (+-identityˡ _)
lsum-++ (x ∷ xs) ys = trans (+-cong refl (lsum-++ xs ys)) (sym (+-assoc _ _ _))

lsum-map-cong : ∀ {A : Set} {f g : A → Carrier} {xs} →
  All (λ x → f x ≈ g x) xs → lsum (map f xs) ≈ lsum (map g xs)
lsum-map-cong [] = refl
lsum-map-cong (h ∷ hs) = +-cong h (lsum-map-cong hs)

lsum-map-* : ∀ {A : Set} a (f : A → Carrier) xs → a * lsum (map f xs) ≈ lsum (map (λ x → a * f x) xs)
lsum-map-* a f [] = zeroʳ a
lsum-map-* a f (x ∷ xs) = trans (distribˡ a _ _) (+-cong refl (lsum-map-* a f xs))

sum-tabulate : ∀ {n} (f : Fin n → Carrier) → Σ.sum f ≈ lsum (tabulate f)
sum-tabulate {zero} f = refl
sum-tabulate {suc n} f = +-cong refl (sum-tabulate (f ∘ Fin.suc))

≡-lsum : ∀ {xs ys} → xs ≡ ys → lsum xs ≈ lsum ys
≡-lsum ≡.refl = refl

lsum-tab : ∀ {n} (G H : Fin n → Carrier) → (∀ k → G k ≈ H k) → lsum (tabulate G) ≈ lsum (tabulate H)
lsum-tab {zero} G H e = refl
lsum-tab {suc n} G H e = +-cong (e Fin.zero) (lsum-tab (G ∘ Fin.suc) (H ∘ Fin.suc) (e ∘ Fin.suc))

-- Summing h over the extensions of the vectors cs k, over all k in xs.
lsum-extend : ∀ {A : Set} (h : List ℕ → Carrier) (j : A → ℕ) (cs : A → List (List ℕ)) xs →
  lsum (map h (concatMap (λ k → map (j k ∷_) (cs k)) xs))
    ≈ lsum (map (λ k → lsum (map (λ c → h (j k ∷ c)) (cs k))) xs)
lsum-extend h j cs [] = refl
lsum-extend h j cs (k ∷ xs) =
  trans (≡-lsum (LP.map-++ h (map (j k ∷_) (cs k)) (concatMap (λ k → map (j k ∷_) (cs k)) xs)))
    (trans (lsum-++ (map h (map (j k ∷_) (cs k))) (map h (concatMap (λ k → map (j k ∷_) (cs k)) xs)))
      (+-cong (≡-lsum (≡.sym (LP.map-∘ {g = h} {f = j k ∷_} (cs k)))) (lsum-extend h j cs xs)))

------
-- Natural coefficients

×≈ι : ∀ j y → j × y ≈ ι j * y
×≈ι j y = trans (×-congʳ j (sym (*-identityˡ y))) (sym (×-assoc-* j 1# y))

swap3 : ∀ t b m → t * (b * m) ≈ b * (t * m)
swap3 t b m = trans (sym (*-assoc t b m)) (trans (*-cong (*-comm t b) refl) (*-assoc b t m))

step-coeff : ∀ n i (c : List ℕ) → i ℕ.≤ n → M.sum c ≡ n ∸ i →
  ∀ tp mc → ι (n C i) * (tp * (ι (M.multinomial c) * mc)) ≈ ι (M.multinomial (i ∷ c)) * (tp * mc)
step-coeff n i c i≤n sc tp mc =
  trans (*-cong reflι refl)
    (trans (*-cong refl (swap3 tp (ι (M.multinomial c)) mc))
      (trans (sym (*-assoc _ _ _))
        (*-cong (sym (×1-homo-* ((i ℕ.+ M.sum c) C i) (M.multinomial c))) refl)))
  where
  eq : n ≡ i ℕ.+ M.sum c
  eq = ≡.sym (≡.trans (cong (i ℕ.+_) sc) (ℕP.m+[n∸m]≡n i≤n))
  reflι : ι (n C i) ≈ ι ((i ℕ.+ M.sum c) C i)
  reflι = reflexive (cong (λ z → ι (z C i)) eq)

------------------------------------------------------------------------
-- The theorem

term : List Carrier → List ℕ → Carrier
term ts c = ι (M.multinomial c) * mon ts c

multinomial-theorem : ∀ ts n → lsum ts ^ n ≈ lsum (map (term ts) (comps (length ts) n))
multinomial-theorem [] zero = sym (trans (+-cong (trans (*-identityʳ _) (+-identityʳ 1#)) refl) (+-identityʳ 1#))
multinomial-theorem [] (suc n) = zeroˡ _
multinomial-theorem (t ∷ ts) n =
  trans (B.theorem n t (lsum ts))
    (trans (sum-tabulate (B.binomialTerm t (lsum ts) n))
      (trans (lsum-tab (B.binomialTerm t (lsum ts) n) H per-k)
        (trans (≡-lsum (≡.sym (LP.map-tabulate id H)))
          (sym (lsum-extend (term (t ∷ ts)) toℕ (λ k → comps (length ts) (n ∸ toℕ k)) (tabulate {n = suc n} id))))))
  where
  H : Fin (suc n) → Carrier
  H k = lsum (map (λ c → term (t ∷ ts) (toℕ k ∷ c)) (comps (length ts) (n ∸ toℕ k)))
  per-k : ∀ k → B.binomialTerm t (lsum ts) n k ≈ H k
  per-k k = begin
    (n C i) × ((t ^ i) * (lsum ts ^ m))
      ≈⟨ ×≈ι (n C i) _ ⟩
    ι (n C i) * ((t ^ i) * (lsum ts ^ m))
      ≈⟨ *-cong refl (*-cong refl (multinomial-theorem ts m)) ⟩
    ι (n C i) * ((t ^ i) * lsum (map (term ts) cs))
      ≈⟨ *-cong refl (lsum-map-* (t ^ i) (term ts) cs) ⟩
    ι (n C i) * lsum (map (λ c → (t ^ i) * term ts c) cs)
      ≈⟨ lsum-map-* (ι (n C i)) _ cs ⟩
    lsum (map (λ c → ι (n C i) * ((t ^ i) * term ts c)) cs)
      ≈⟨ lsum-map-cong (All.map (λ {c} sc → step-coeff n i c (ℕP.≤-pred (toℕ<n k)) sc (t ^ i) (mon ts c))
                          (comps-sum (length ts) m)) ⟩
    lsum (map (λ c → term (t ∷ ts) (i ∷ c)) cs) ∎
    where
    i = toℕ k
    m = n ∸ i
    cs = comps (length ts) m

------------------------------------------------------------------------
-- The number of count vectors

private
  length-concatMap≤ : ∀ {A B : Set} (f : A → List B) (bound : ℕ) {xs} →
    All (λ x → length (f x) ℕ.≤ bound) xs → length (concatMap f xs) ℕ.≤ length xs ℕ.* bound
  length-concatMap≤ f bound [] = ℕ.z≤n
  length-concatMap≤ f bound {x ∷ xs} (h ∷ hs) = ℕP.≤-trans
    (ℕP.≤-reflexive (LP.length-++ (f x)))
    (ℕP.+-mono-≤ h (length-concatMap≤ f bound hs))

-- |comps s n| ≤ (n+1)^s
comps-length : ∀ s n → length (comps s n) ℕ.≤ suc n ℕ.^ s
comps-length zero zero = ℕ.s≤s ℕ.z≤n
comps-length zero (suc n) = ℕ.z≤n
comps-length (suc s) n = ℕP.≤-trans
  (length-concatMap≤ F (suc n ℕ.^ s) {tabulate {n = suc n} id} (tabulate⁺ per))
  (ℕP.≤-reflexive (cong (λ z → z ℕ.* (suc n ℕ.^ s)) (LP.length-tabulate {n = suc n} (id {A = Fin (suc n)}))))
  where
  F : Fin (suc n) → List (List ℕ)
  F k = map (toℕ k ∷_) (comps s (n ∸ toℕ k))
  per : ∀ k → length (F (id k)) ℕ.≤ suc n ℕ.^ s
  per k = ℕP.≤-trans (ℕP.≤-reflexive (LP.length-map (toℕ k ∷_) (comps s (n ∸ toℕ k))))
      (ℕP.≤-trans (comps-length s (n ∸ toℕ k))
        (ℕP.^-monoˡ-≤ s (ℕ.s≤s (ℕP.m∸n≤m n (toℕ k)))))
