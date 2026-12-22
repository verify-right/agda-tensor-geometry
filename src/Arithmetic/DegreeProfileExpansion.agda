{-# OPTIONS --safe --without-K #-}
-- Degree profiles for the coefficient expansion of a family of polynomial maps.
--
-- `Arithmetic.MapCoefficient.expand h As` writes the degree-h coefficient of the
-- action of polynomial matrices A₁,…,A_{m+1} as a sum of `slots m h` actions of
-- constant matrices. This module identifies those slots.
--
-- A *degree profile* for m+1 legs and total degree t is an exponent vector
-- (e₁,…,e_{m+1}) of naturals with e₁+⋯+e_{m+1} = t (a weak composition of t into
-- m+1 parts). The slot it names acts by the matrices
--     (A₁ at degree e₁, …, A_{m+1} at degree e_{m+1}),                 (`select`)
-- which is the term of the product rule contributing exponent vector e.
--
-- Results:
--   * `encode`/`decode` are mutually inverse between `Fin (slots m t)` and
--     `Profile m t` (`decode-encode`, `encode-decode`), matching the join order
--     of `expand`: a zero first exponent on the left, a positive one on the right.
--   * `exponents` is injective (`exponents-injective`) and hits every vector with
--     the right total (`exponents-surjective`), with `profile-total` the sum law.
--     Composed with the slot bijection this is a bijection between the slots of
--     `expand` and the degree vectors of total t.
--   * `expand-maps`: the family returned by `expand` at slot `encode p` is,
--     entrywise, the matrices selected by the profile p; `expand-act` is the
--     resulting equality of actions.
--   * `coeff-profiles`: the degree-h coefficient of the action is the sum over
--     degree profiles of total h of the selected actions.
--
-- The iterated-tail step uses only the coefficient law `next`
-- (coeff (tail p) i ≈ coeff p (suc i)) of `Tensor.Coefficients.Laws`.
--
-- The count `slots m t = C(t+m, m)` is `Arithmetic.SlotCount.slots≡choose`; the
-- bijection below is the combinatorial content of that identity (stars and bars,
-- Stanley, Enumerative Combinatorics I, 2nd ed., §1.2, Eq. (1.15),
-- http://www.math.mit.edu/~rstan/ec/ec1.pdf).
--
-- The total action alone does not determine a profile: distinct profiles of the
-- same total degree contribute to the same coefficient, and their contributions
-- can cancel. Nothing here claims otherwise.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.DegreeProfileExpansion {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open Tensor.Coefficients.Laws L
open import Tensor.Finite R
import Tensor.Finite P as F
import Matrix.Base semiring as M
open import Tensor.Extraction R P L using (slots)
open import Arithmetic.MapCoefficient R P L using (expand; constants)
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; splitAt; join; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.List.Base using ([]; _∷_; length)
import Data.Vec.Base as V
open V using (Vec)
open import Data.Vec.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)

private
  variable
    m n t : ℕ

  lift : ∀ {ds} → Tensor ds → F.Tensor ds
  lift T i = C (T i)

  ≋ᵐ-trans : ∀ {es ds} {As Bs Cs : Maps es ds} → As ≋ᵐ Bs → Bs ≋ᵐ Cs → As ≋ᵐ Cs
  ≋ᵐ-trans [] [] = []
  ≋ᵐ-trans (a ∷ as) (b ∷ bs) = M.≋-trans a b ∷ ≋ᵐ-trans as bs

------------------------------------------------------------------------
-- Degree profiles

-- `Profile m t` describes an exponent vector with m+1 entries summing to t.
-- `one` is the single-leg profile (t), `low` prefixes a zero exponent and
-- `raise` adds one to the first exponent. These are the three cases of the
-- recursion in `expand`: one leg, a vanishing first exponent, a positive one.
data Profile : ℕ → ℕ → Set where
  one   : Profile zero t
  low   : Profile m t → Profile (suc m) t
  raise : Profile (suc m) t → Profile (suc m) (suc t)

bump : Vec ℕ (suc n) → Vec ℕ (suc n)
bump (e V.∷ v) = suc e V.∷ v

exponents : Profile m t → Vec ℕ (suc m)
exponents (one {t}) = t V.∷ V.[]
exponents (low p)   = 0 V.∷ exponents p
exponents (raise p) = bump (exponents p)

total : Vec ℕ n → ℕ
total V.[]      = 0
total (e V.∷ v) = e N.+ total v

private
  total-bump : (v : Vec ℕ (suc n)) → total (bump v) ≡ suc (total v)
  total-bump (e V.∷ v) = E.refl

-- The exponents of a profile of total degree t sum to t.
profile-total : (p : Profile m t) → total (exponents p) ≡ t
profile-total (one {t}) = NP.+-identityʳ t
profile-total (low p)   = profile-total p
profile-total (raise p) = E.trans (total-bump (exponents p)) (E.cong suc (profile-total p))

-- Every exponent vector is the profile of its own total degree.
build : (v : Vec ℕ (suc m)) → Profile m (total v)
build {zero}  (e V.∷ V.[])  = one
build {suc m} (zero V.∷ v)  = low (build v)
build {suc m} (suc e V.∷ v) = raise (build (e V.∷ v))

exponents-surjective : (v : Vec ℕ (suc m)) → exponents (build v) ≡ v
exponents-surjective {zero}  (e V.∷ V.[])  = E.cong (V._∷ V.[]) (NP.+-identityʳ e)
exponents-surjective {suc m} (zero V.∷ v)  = E.cong (0 V.∷_) (exponents-surjective v)
exponents-surjective {suc m} (suc e V.∷ v) = E.cong bump (exponents-surjective (e V.∷ v))

private
  bump-injective : (u v : Vec ℕ (suc n)) → bump u ≡ bump v → u ≡ v
  bump-injective (a V.∷ as) (b V.∷ bs) eq =
    E.cong₂ V._∷_ (NP.suc-injective (∷-injectiveˡ eq)) (∷-injectiveʳ eq)

  -- A raised first exponent is positive.
  bump-positive : (v : Vec ℕ (suc n)) {w : Vec ℕ n} → bump v ≡ 0 V.∷ w → ⊥
  bump-positive (a V.∷ as) ()

-- Distinct profiles of the same total degree have distinct exponent vectors.
exponents-injective : (p q : Profile m t) → exponents p ≡ exponents q → p ≡ q
exponents-injective one one _ = E.refl
exponents-injective (low p) (low q) eq = E.cong low (exponents-injective p q (∷-injectiveʳ eq))
exponents-injective (low p) (raise q) eq = ⊥-elim (bump-positive (exponents q) (E.sym eq))
exponents-injective (raise p) (low q) eq = ⊥-elim (bump-positive (exponents p) eq)
exponents-injective (raise p) (raise q) eq =
  E.cong raise (exponents-injective p q (bump-injective (exponents p) (exponents q) eq))

------------------------------------------------------------------------
-- Profiles are the slots of `expand`

-- The all-zero profile is the only one of total degree zero.
zeros : ∀ m → Profile m 0
zeros zero    = one
zeros (suc m) = low (zeros m)

zeros-unique : (p : Profile m 0) → p ≡ zeros m
zeros-unique one     = E.refl
zeros-unique (low p) = E.cong low (zeros-unique p)

encode : Profile m t → Fin (slots m t)
encode one                   = Fin.zero
encode (low {t = zero} p)    = Fin.zero
encode (low {m} {suc t} p)   = encode p ↑ˡ slots (suc m) t
encode (raise {m} {t} p)     = slots m (suc t) ↑ʳ encode p

decode : ∀ m t → Fin (slots m t) → Profile m t
decode zero    t       _ = one
decode (suc m) zero    _ = zeros (suc m)
decode (suc m) (suc t) i =
  [ (λ j → low (decode m (suc t) j)) , (λ k → raise (decode (suc m) t k)) ]′
    (splitAt (slots m (suc t)) i)

private
  left-slot : ∀ {a} {X : Set a} p q (f : Fin p → X) (g : Fin q → X) (j : Fin p) →
    [ f , g ]′ (splitAt p (j ↑ˡ q)) ≡ f j
  left-slot p q f g j = E.cong [ f , g ]′ (splitAt-↑ˡ p j q)

  right-slot : ∀ {a} {X : Set a} p q (f : Fin p → X) (g : Fin q → X) (k : Fin q) →
    [ f , g ]′ (splitAt p (p ↑ʳ k)) ≡ g k
  right-slot p q f g k = E.cong [ f , g ]′ (splitAt-↑ʳ p q k)

decode-encode : (p : Profile m t) → decode m t (encode p) ≡ p
decode-encode one = E.refl
decode-encode (low {t = zero} p) = E.cong low (E.sym (zeros-unique p))
decode-encode (low {m} {suc t} p) =
  E.trans (left-slot _ _ _ _ (encode p)) (E.cong low (decode-encode p))
decode-encode (raise {m} {t} p) =
  E.trans (right-slot (slots m (suc t)) (slots (suc m) t) _ _ (encode p))
    (E.cong raise (decode-encode p))

encode-decode : ∀ m t (i : Fin (slots m t)) → encode (decode m t i) ≡ i
encode-decode zero    t       Fin.zero = E.refl
encode-decode (suc m) zero    Fin.zero = E.refl
encode-decode (suc m) (suc t) i with splitAt (slots m (suc t)) i in eq
... | inj₁ j = E.trans (E.cong (_↑ˡ slots (suc m) t) (encode-decode m (suc t) j))
                     (E.trans (E.cong (join (slots m (suc t)) (slots (suc m) t)) (E.sym eq))
                            (join-splitAt (slots m (suc t)) (slots (suc m) t) i))
... | inj₂ k = E.trans (E.cong (slots m (suc t) ↑ʳ_) (encode-decode (suc m) t k))
                     (E.trans (E.cong (join (slots m (suc t)) (slots (suc m) t)) (E.sym eq))
                            (join-splitAt (slots m (suc t)) (slots (suc m) t) i))

------------------------------------------------------------------------
-- The maps at a slot are the selected coefficient matrices

-- Leg s takes the coefficient of its matrix at the exponent given for that leg.
select : ∀ {es ds} → F.Maps es ds → Vec ℕ (length ds) → Maps es ds
select F.[]        V.[]        = []
select (A F.∷ As) (e V.∷ v) = (λ j i → coeff (A j i) e) ∷ select As v

private
  -- Dropping one coefficient of the first matrix shifts its exponent by one.
  -- This is the law `next`, and it is all that iterated tails need.
  select-bump : ∀ {e d es ds} (A : F.Matrix e d) (As : F.Maps es ds)
    (v : Vec ℕ (suc (length ds))) →
    select ((λ j i → tail (A j i)) F.∷ As) v ≋ᵐ select (A F.∷ As) (bump v)
  select-bump A As (e V.∷ v) = (λ j i → next (A j i) e) ∷ ≋ᵐ-refl

  zeroVec : ∀ n → Vec ℕ n
  zeroVec n = V.replicate n 0

  constants-select : ∀ {es ds} (As : F.Maps es ds) → constants As ≋ᵐ select As (zeroVec (length ds))
  constants-select F.[]       = []
  constants-select (A F.∷ As) = M.≋-refl ∷ constants-select As

  -- At degree zero every slot carries the constant coefficients.
  zero-select : ∀ {d ds es} (As : F.Maps es (d ∷ ds)) (i : Fin (slots (length ds) 0)) →
    proj₁ (expand 0 As) i ≋ᵐ select As (zeroVec (suc (length ds)))
  zero-select (A F.∷ F.[])        i = M.≋-refl ∷ []
  zero-select (A F.∷ (B F.∷ Bs)) i = constants-select (A F.∷ (B F.∷ Bs))

  profile-zeros : (p : Profile m 0) → exponents p ≡ zeroVec (suc m)
  profile-zeros one     = E.refl
  profile-zeros (low p) = E.cong (0 V.∷_) (profile-zeros p)

-- The slot named by a profile carries exactly the selected coefficient matrices.
expand-maps : ∀ {d ds es} {t} (As : F.Maps es (d ∷ ds)) (p : Profile (length ds) t) →
  proj₁ (expand t As) (encode p) ≋ᵐ select As (exponents p)
expand-maps (A F.∷ F.[]) one = M.≋-refl ∷ []
expand-maps (A F.∷ (B F.∷ Bs)) (low {t = zero} p) =
  E.subst (λ v → proj₁ (expand 0 (A F.∷ (B F.∷ Bs))) Fin.zero ≋ᵐ
                   select (A F.∷ (B F.∷ Bs)) (0 V.∷ v))
    (E.sym (profile-zeros p)) (zero-select (A F.∷ (B F.∷ Bs)) Fin.zero)
expand-maps (A F.∷ (B F.∷ Bs)) (low {t = suc t} p) =
  E.subst (_≋ᵐ select (A F.∷ (B F.∷ Bs)) (0 V.∷ exponents p))
    (E.sym (left-slot _ _ _ _ (encode p)))
    (M.≋-refl ∷ expand-maps (B F.∷ Bs) p)
expand-maps {ds = _ ∷ ds} (A F.∷ (B F.∷ Bs)) (raise {t = t} p) =
  E.subst (_≋ᵐ select (A F.∷ (B F.∷ Bs)) (bump (exponents p)))
    (E.sym (right-slot (slots (length ds) (suc t)) (slots (suc (length ds)) t) _ _ (encode p)))
    (≋ᵐ-trans (expand-maps ((λ j i → tail (A j i)) F.∷ (B F.∷ Bs)) p)
              (select-bump A (B F.∷ Bs) (exponents p)))

-- The action of that slot on any tensor is the action of the selected matrices.
expand-act : ∀ {d ds es} {t} (As : F.Maps es (d ∷ ds)) (p : Profile (length ds) t)
  (T : Tensor (d ∷ ds)) →
  act (proj₁ (expand t As) (encode p)) T ≈ᵗ act (select As (exponents p)) T
expand-act As p T = act-cong (expand-maps As p) (λ _ → refl)

-- The degree-h coefficient is the sum over degree profiles of total h.
coeff-profiles : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) x →
  sum (λ i → act (select As (exponents (decode (length ds) h i))) T x) ≈
    coeff (F.act As (lift T) x) h
coeff-profiles {ds = ds} h As T x =
  trans (sum-cong-≋ (λ i → sym (slot i))) (proj₂ (expand h As) T x)
  where
  slot : ∀ i → act (proj₁ (expand h As) i) T x ≈
    act (select As (exponents (decode (length ds) h i))) T x
  slot i = E.subst (λ j → act (proj₁ (expand h As) j) T x ≈
                            act (select As (exponents (decode (length ds) h i))) T x)
    (encode-decode (length ds) h i) (expand-act As (decode (length ds) h i) T x)
