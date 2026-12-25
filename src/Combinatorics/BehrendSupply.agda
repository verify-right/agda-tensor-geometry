{-# OPTIONS --safe --without-K #-}
-- Behrend supply: a progression-free set of naturals in [0, (2H)^n) inside a sphere class.
--
-- Points are vectors of n digits below H = h + 1, encoded in base B = 2H with leading bits 0.
-- Part 1 (this section): the encoding `vl` is injective, and an equation vl p + vl r = 2·vl q with
-- equal squared digit norms forces p = q = r (`ap-free`). Proof: `Combinatorics.CarryFree.carry-free`
-- gives x + z = 2y in every digit, then `Combinatorics.SphereAPFree.sphere-ap-free`.
-- Source: Behrend, PNAS 32 (1946), doi:10.1073/pnas.32.12.331.
open import Data.Nat.Base using (ℕ)
module Combinatorics.BehrendSupply (h : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; _^_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Bool.Base using (false)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Combinatorics.CarryFree h
open import Combinatorics.SphereAPFree using (norm²; sphere-ap-free)

-- Digit vectors with leading bits 0.
FP : ℕ → Set
FP zero    = ⊤
FP (suc n) = Fin H × FP n

lift : ∀ {n} → FP n → Pts n
lift {zero}  _       = tt
lift {suc n} (r , p) = (false , r) , lift p

-- Digits, value and squared norm.
dig : ∀ {n} → FP n → Fin n → ℕ
dig p = rs (lift p)

vl : ∀ {n} → FP n → ℕ
vl p = val (lift p)

colour : ∀ {n} → FP n → ℕ
colour {n} p = norm² n (dig p)

same : ∀ {n} (p q : FP n) → SameBits (lift p) (lift q)
same {zero}  _       _       = tt
same {suc n} (_ , p) (_ , q) = refl , same p q

private
  halve : ∀ x y → x + x ≡ 2 * y → x ≡ y
  halve x y e = *-cancelˡ-≡ x y 2 (trans (lhs x) e)
    where lhs : ∀ x → 2 * x ≡ x + x
          lhs = solve-∀

  two : ∀ x → x + x ≡ 2 * x
  two = solve-∀

fp-eq : ∀ n (p q : FP n) → (∀ i → dig p i ≡ dig q i) → p ≡ q
fp-eq zero    _       _       _ = refl
fp-eq (suc n) (r , p) (s , q) e = cong₂ _,_ (toℕ-injective (e fz)) (fp-eq n p q (λ i → e (fs i)))
  where open import Data.Product.Base using (_,_)

-- The value encoding is injective.
vl-inj : ∀ {n} (p q : FP n) → vl p ≡ vl q → p ≡ q
vl-inj {n} p q e = fp-eq n p q λ i → halve _ _
  (carry-free n (lift p) (lift p) (lift q) (same p q) (same p q) (trans (cong₂ _+_ e e) (two (vl q))) i)

-- A progression on a sphere is constant.
ap-free : ∀ {n} (p q r : FP n) → vl p + vl r ≡ 2 * vl q →
  colour p ≡ colour q → colour r ≡ colour q → p ≡ q × r ≡ q
ap-free {n} p q r e np nr with sphere-ap-free n (dig p) (dig q) (dig r)
  (carry-free n (lift p) (lift r) (lift q) (same p q) (same r q) e) np nr
... | ep , er = fp-eq n p q ep , fp-eq n r q er

------------------------------------------------------------------------
-- Part 2: all digit vectors, pigeonhole over squared norms

open import Data.List.Base using (List; []; _∷_; map; filter; length; _++_; cartesianProductWith; allFin; upTo)
open import Data.List.Properties using (length-map; length-++; length-tabulate; length-upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺; ∈-map⁻; ∈-filter⁻)
open import Data.List.Relation.Unary.All as All using (All; universal)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺; cartesianProductWith⁺; map⁺; filter⁺)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Combinatorics.SphereAPFree using (sumF)

allFP : ∀ n → List (FP n)
allFP zero    = tt ∷ []
allFP (suc n) = cartesianProductWith _,_ (allFin H) (allFP n)

allFP-unique : ∀ n → Unique (allFP n)
allFP-unique zero    = All.[] AP.∷ AP.[]
allFP-unique (suc n) = cartesianProductWith⁺ _,_ (λ e → cong proj₁ e , cong proj₂ e) (allFin⁺ H) (allFP-unique n)

private
  length-cp : ∀ {A B C : Set} (f : A → B → C) xs ys →
    length (cartesianProductWith f xs ys) ≡ length xs * length ys
  length-cp f []       ys = refl
  length-cp f (x ∷ xs) ys =
    trans (length-++ (map (f x) ys)) (cong₂ _+_ (length-map (f x) ys) (length-cp f xs ys))

length-allFP : ∀ n → length (allFP n) ≡ H ^ n
length-allFP zero    = refl
length-allFP (suc n) = trans (length-cp _,_ (allFin H) (allFP n))
                         (cong₂ _*_ (length-tabulate {n = H} (λ i → i)) (length-allFP n))

-- Digits are below H, so a squared norm is at most n·h².
dig<H : ∀ {n} (p : FP n) i → dig p i < H
dig<H {suc n} (r , p) fz     = Data.Fin.Properties.toℕ<n r
  where import Data.Fin.Properties
dig<H {suc n} (r , p) (fs i) = dig<H p i

sumF-≤ : ∀ n (f : Fin n → ℕ) M → (∀ i → f i ≤ M) → sumF n f ≤ n * M
sumF-≤ zero    f M b = z≤n
sumF-≤ (suc n) f M b = +-mono-≤ (b fz) (sumF-≤ n (λ i → f (fs i)) M (λ i → b (fs i)))

colour≤ : ∀ {n} (p : FP n) → colour p ≤ n * (h * h)
colour≤ {n} p = sumF-≤ n _ (h * h) λ i → *-mono-≤ (s≤s⁻ (dig<H p i)) (s≤s⁻ (dig<H p i))
  where s≤s⁻ : ∀ {a b} → a < suc b → a ≤ b
        s≤s⁻ (s≤s x) = x

-- Values are below B^n.
vl< : ∀ {n} (p : FP n) → vl p < B ^ n
vl< {zero}  _       = s≤s z≤n
vl< {suc n} (r , p) = <-≤-trans step (*-monoʳ-≤ B (vl< p))
  where
  r<B : toℕ r < B
  r<B = <-≤-trans (Data.Fin.Properties.toℕ<n r) (m≤m+n H (H + 0))
    where import Data.Fin.Properties
  step : toℕ r + B * vl p < B * suc (vl p)
  step = subst (toℕ r + B * vl p <_) (sym (*-suc B (vl p))) (+-monoˡ-< (B * vl p) r<B)

------------------------------------------------------------------------
-- Part 3: the supply

-- Progression-free in the form used by `Arithmetic.TriangleSupport.ProgressionFree` for B = (_∈ L).
APFree : List ℕ → Set
APFree L = ∀ {a b c} → a ∈ L → b ∈ L → c ∈ L → a + b ≡ 2 * c → a ≡ c × b ≡ c

record Supply (n : ℕ) : Set where
  field
    set    : List ℕ
    unique : Unique set
    bound  : ∀ {a} → a ∈ set → a < B ^ n
    apfree : APFree set
    large  : H ^ n ≤ suc (n * (h * h)) * length set

open import Data.Nat.Properties using (_≟_)

supply : ∀ n → Supply n
supply n = record { set = map vl S ; unique = map⁺ (vl-inj _ _) (filter⁺ (λ p → colour p ≟ k) (allFP-unique n))
                  ; bound = bound ; apfree = apfree ; large = large }
  where
  open import Combinatorics.PigeonholeClass {FP n} {ℕ} colour _≟_ using (pigeonhole′; count; ind)
  xs : List (FP n)
  xs = allFP n
  cs : List ℕ
  cs = upTo (suc (n * (h * h)))
  cover : ∀ x → colour x ∈ cs
  cover x = ∈-upTo⁺ (s≤s (colour≤ x))
  pick : Σ ℕ λ k → k ∈ cs × length xs ≤ length cs * count k xs
  pick = pigeonhole′ xs cs 0 (∈-upTo⁺ (s≤s z≤n)) (universal cover xs)
  k : ℕ
  k = proj₁ pick
  S : List (FP n)
  S = filter (λ p → colour p ≟ k) xs
  cnt : (∀ p → Dec (colour p ≡ k)) → List (FP n) → ℕ
  cnt P? []       = 0
  cnt P? (y ∷ ys) = ind (P? y) + cnt P? ys
  cnt≡ : ∀ P? ys → cnt P? ys ≡ length (filter P? ys)
  cnt≡ P? []       = refl
  cnt≡ P? (y ∷ ys) with P? y
  ... | yes _ = cong suc (cnt≡ P? ys)
  ... | no _  = cnt≡ P? ys
  count≡ : ∀ ys → count k ys ≡ length (filter (λ p → colour p ≟ k) ys)
  count≡ ys = trans (cnt-count ys) (cnt≡ (λ p → colour p ≟ k) ys)
    where cnt-count : ∀ ys → count k ys ≡ cnt (λ p → colour p ≟ k) ys
          cnt-count []       = refl
          cnt-count (y ∷ ys) = cong (ind (colour y ≟ k) +_) (cnt-count ys)
  in-S : ∀ {p} → p ∈ S → colour p ≡ k
  in-S {p} m = proj₂ (∈-filter⁻ {P = λ q → colour q ≡ k} (λ q → colour q ≟ k) {p} {xs} m)
  bound : ∀ {a} → a ∈ map vl S → a < B ^ n
  bound m with ∈-map⁻ vl m
  ... | p , _ , refl = vl< p
  apfree : APFree (map vl S)
  apfree ma mb mc e with ∈-map⁻ vl ma | ∈-map⁻ vl mb | ∈-map⁻ vl mc
  ... | p , pm , refl | r , rm , refl | q , qm , refl
    with ap-free p q r e (trans (in-S pm) (sym (in-S qm))) (trans (in-S rm) (sym (in-S qm)))
  ... | refl , refl = refl , refl
  large : H ^ n ≤ suc (n * (h * h)) * length (map vl S)
  large = ≤-trans (≤-reflexive (sym (length-allFP n)))
            (≤-trans (proj₂ (proj₂ pick))
              (≤-trans (≤-reflexive (cong (length cs *_) (count≡ xs)))
                (≤-reflexive (cong₂ _*_ (length-upTo (suc (n * (h * h)))) (sym (length-map vl S))))))
