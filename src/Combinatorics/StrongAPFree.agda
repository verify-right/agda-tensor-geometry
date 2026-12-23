{-# OPTIONS --safe --without-K #-}
-- A large progression-free class of base-2H numbers (derived part of Behrend-type colourings).
--
-- Points: n digits (b, r), leading bit b and remainder r < H = h+1, value val = Σ (bH + r)(2H)ⁱ
-- (`Combinatorics.CarryFree`). Colour a point by its leading bits and the squared norm of its
-- remainders. Then:
--   `class-ap-free`:  if p₁, p₂, p have one colour and val p₁ + val p₂ = 2·val p, then
--                     val p₁ = val p = val p₂ (carry-free encoding and `Combinatorics.SphereAPFree`);
--   `class-injective`: values are distinct for points of a colour class that differ;
--   `large-class`:    some colour class C has (2H)ⁿ ≤ 2ⁿ·(n·h² + 1)·|C| (exact pigeonhole,
--                     `Combinatorics.PigeonholeClass`), since there are at most 2ⁿ·(n·h²+1) colours.
-- No logarithms or asymptotics. The source-specific parameter choice and the reduction to products of
-- matrices of the sparse-factor literature are not part of this module.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_)
module Combinatorics.StrongAPFree (h n : ℕ) where

open import Combinatorics.CarryFree h
open import Combinatorics.SphereAPFree using (sumF; norm²; sphere-ap-free)
open import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-allFin)
open import Data.List.Properties using (length-++; length-map; length-tabulate)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (universal)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary.Decidable using (yes; no)

------------------------------------------------------------------------
-- Colour classes are progression free

val-ext : ∀ {m} (p q : Pts m) → SameBits p q → (∀ i → rs p i ≡ rs q i) → val p ≡ val q
val-ext {zero}  p q _ _ = refl
val-ext {suc m} ((b , r) , p) ((.b , r′) , q) (refl , s) e =
  cong₂ _+_ (cong (bitval b +_) (e fz)) (cong (B *_) (val-ext p q s (λ i → e (fs i))))

class-ap-free : ∀ (p₁ p₂ p : Pts n) → SameBits p₁ p → SameBits p₂ p →
  norm² n (rs p₁) ≡ norm² n (rs p) → norm² n (rs p₂) ≡ norm² n (rs p) →
  val p₁ + val p₂ ≡ 2 * val p → val p₁ ≡ val p × val p₂ ≡ val p
class-ap-free p₁ p₂ p s₁ s₂ n₁ n₂ e with sphere-ap-free n (rs p₁) (rs p) (rs p₂) (carry-free n p₁ p₂ p s₁ s₂ e) n₁ n₂
... | a , c = val-ext p₁ p s₁ a , val-ext p₂ p s₂ c

sameBits-refl : ∀ {m} (p : Pts m) → SameBits p p
sameBits-refl {zero}  _       = tt
sameBits-refl {suc m} (d , p) = refl , sameBits-refl p

-- Equal values force equal remainders within a colour class (hence the values of distinct points differ).
class-injective : ∀ (p₁ p₂ : Pts n) → SameBits p₁ p₂ → val p₁ ≡ val p₂ → ∀ i → rs p₁ i ≡ rs p₂ i
class-injective p₁ p₂ s e i = +-cancelʳ-≡ (rs p₂ i) (rs p₁ i) (rs p₂ i) (trans (carry-free n p₁ p₂ p₂ s (sameBits-refl p₂) tw i) (sym (two (rs p₂ i))))
  where
  two : ∀ x → x + x ≡ 2 * x
  two x = solve-∀′ x
    where open import Data.Nat.Tactic.RingSolver using (solve-∀)
          solve-∀′ : ∀ x → x + x ≡ 2 * x
          solve-∀′ = solve-∀
  tw : val p₁ + val p₂ ≡ 2 * val p₂
  tw = trans (cong (_+ val p₂) e) (two (val p₂))

------------------------------------------------------------------------
-- Colours

Bits : ℕ → Set
Bits zero    = ⊤
Bits (suc m) = Bool × Bits m

bits : ∀ {m} → Pts m → Bits m
bits {zero}  _             = tt
bits {suc m} ((b , _) , p) = b , bits p

bits-same : ∀ {m} (p q : Pts m) → bits p ≡ bits q → SameBits p q
bits-same {zero}  _ _ _ = tt
bits-same {suc m} ((b , _) , p) ((b′ , _) , q) e = cong proj₁ e , bits-same p q (cong proj₂ e)

_≟ᵇˢ_ : ∀ {m} → DecidableEquality (Bits m)
_≟ᵇˢ_ {zero}  tt tt = yes refl
_≟ᵇˢ_ {suc m} = ≡-dec _≟ᵇ_ _≟ᵇˢ_

Colour : Set
Colour = Bits n × ℕ

_≟ᶜ_ : DecidableEquality Colour
_≟ᶜ_ = ≡-dec _≟ᵇˢ_ _≟_

colour : Pts n → Colour
colour p = bits p , norm² n (rs p)

-- A colour class is progression free.
colour-ap-free : ∀ (p₁ p₂ p : Pts n) → colour p₁ ≡ colour p → colour p₂ ≡ colour p →
  val p₁ + val p₂ ≡ 2 * val p → val p₁ ≡ val p × val p₂ ≡ val p
colour-ap-free p₁ p₂ p c₁ c₂ e = class-ap-free p₁ p₂ p
  (bits-same p₁ p (cong proj₁ c₁)) (bits-same p₂ p (cong proj₁ c₂)) (cong proj₂ c₁) (cong proj₂ c₂) e

------------------------------------------------------------------------
-- Enumerations

times : ∀ {A B : Set} → List A → List B → List (A × B)
times []       ys = []
times (x ∷ xs) ys = map (x ,_) ys ++ times xs ys

length-times : ∀ {A B : Set} (xs : List A) (ys : List B) → length (times xs ys) ≡ length xs * length ys
length-times []       ys = refl
length-times (x ∷ xs) ys = trans (length-++ (map (x ,_) ys) {times xs ys}) (cong₂ _+_ (length-map (x ,_) ys) (length-times xs ys))

∈-times : ∀ {A B : Set} {x : A} {y : B} {xs ys} → x ∈ xs → y ∈ ys → (x , y) ∈ times xs ys
∈-times {xs = x ∷ xs} (here refl) my = ∈-++⁺ˡ (∈-map⁺ (x ,_) my)
∈-times {xs = x ∷ xs} (there mx) my = ∈-++⁺ʳ _ (∈-times mx my)

allBits : ∀ m → List (Bits m)
allBits zero    = tt ∷ []
allBits (suc m) = times (false ∷ true ∷ []) (allBits m)

∈-allBits : ∀ m (bs : Bits m) → bs ∈ allBits m
∈-allBits zero    tt           = here refl
∈-allBits (suc m) (false , bs) = ∈-times {xs = false ∷ true ∷ []} {ys = allBits m} (here refl) (∈-allBits m bs)
∈-allBits (suc m) (true  , bs) = ∈-times {xs = false ∷ true ∷ []} {ys = allBits m} (there (here refl)) (∈-allBits m bs)

length-allBits : ∀ m → length (allBits m) ≡ 2 ^ m
length-allBits zero    = refl
length-allBits (suc m) = trans (length-times (false ∷ true ∷ []) (allBits m)) (cong (2 *_) (length-allBits m))

range : ℕ → List ℕ
range zero    = 0 ∷ []
range (suc m) = suc m ∷ range m

length-range : ∀ m → length (range m) ≡ suc m
length-range zero    = refl
length-range (suc m) = cong suc (length-range m)

∈-range : ∀ {v} m → v ≤ m → v ∈ range m
∈-range {zero}  zero    _  = here refl
∈-range {suc v} zero    ()
∈-range {v}     (suc m) le with v ≟ suc m
... | yes refl = here refl
... | no  ne   = there (∈-range m (≤-pred (≤∧≢⇒< le ne)))

dF dT : Fin H → Digit
dF r = false , r
dT r = true , r

digits : List Digit
digits = map dF (allFin H) ++ map dT (allFin H)

lenMap : (f : Fin H → Digit) → length (map f (allFin H)) ≡ H
lenMap f = trans (length-map f (allFin H)) (length-tabulate (λ i → i))

private
  two : ∀ k → k + k ≡ 2 * k
  two = solve-∀

length-digits : length digits ≡ B
length-digits = trans (length-++ (map dF (allFin H)) {map dT (allFin H)})
  (trans step (two H))
  where
  step : length (map dF (allFin H)) + length (map dT (allFin H)) ≡ H + H
  step = cong₂ _+_ (lenMap dF) (lenMap dT)

-- All points.
pts : ∀ m → List (Pts m)
pts zero    = tt ∷ []
pts (suc m) = times digits (pts m)

length-pts : ∀ m → length (pts m) ≡ B ^ m
length-pts zero    = refl
length-pts (suc m) = trans (length-times digits (pts m)) (cong₂ _*_ length-digits (length-pts m))

zeroPt : ∀ m → Pts m
zeroPt zero    = tt
zeroPt (suc m) = (false , fz) , zeroPt m

------------------------------------------------------------------------
-- Pigeonhole over colour classes

sumF-≤ : ∀ m (f : Fin m → ℕ) M → (∀ i → f i ≤ M) → sumF m f ≤ m * M
sumF-≤ zero    f M _ = z≤n
  where open import Data.Nat.Base using (z≤n)
sumF-≤ (suc m) f M b = +-mono-≤ (b fz) (sumF-≤ m (λ i → f (fs i)) M (λ i → b (fs i)))

rs-≤ : ∀ {m} (p : Pts m) i → rs p i ≤ h
rs-≤ {suc m} ((b , r) , p) fz     = ≤-pred (toℕ<n r)
rs-≤ {suc m} ((b , r) , p) (fs i) = rs-≤ p i

norm-bound : ∀ (p : Pts n) → norm² n (rs p) ≤ n * (h * h)
norm-bound p = sumF-≤ n (λ i → rs p i * rs p i) (h * h) (λ i → *-mono-≤ (rs-≤ p i) (rs-≤ p i))

-- The colours that occur.
colours : List Colour
colours = times (allBits n) (range (n * (h * h)))

colour-∈ : ∀ p → colour p ∈ colours
colour-∈ p = ∈-times {xs = allBits n} {ys = range (n * (h * h))} (∈-allBits n (bits p)) (∈-range _ (norm-bound p))

open import Combinatorics.PigeonholeClass colour _≟ᶜ_ using (count) public
open import Combinatorics.PigeonholeClass colour _≟ᶜ_ using (pigeonhole′)

-- Some colour class C satisfies (2H)ⁿ ≤ 2ⁿ·(n·h² + 1)·|C|.
large-class : ∃ λ k → B ^ n ≤ (2 ^ n * suc (n * (h * h))) * count k (pts n)
large-class with pigeonhole′ (pts n) colours (colour (zeroPt n)) (colour-∈ (zeroPt n)) (universal colour-∈ (pts n))
... | k , _ , le = k , subst₂ _≤_ (length-pts n) (cong (_* count k (pts n)) len) le
  where
  open import Relation.Binary.PropositionalEquality using (subst₂)
  len : length colours ≡ 2 ^ n * suc (n * (h * h))
  len = trans (length-times (allBits n) (range (n * (h * h)))) (cong₂ _*_ (length-allBits n) (length-range _))
