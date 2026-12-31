{-# OPTIONS --safe --without-K #-}
-- Positive-part average under an external block response.
--
-- Fix m = suc m₀, K ≥ 1, rationals B, c, η, d ≥ 0 with
--
--   K d = c + B m + K η.
--
-- The block response (Response) gives, for each composition k of K with
-- m parts, deficits u with |uᵢ| ≤ B, k·u ≤ c and rational raw values with
-- |rawᵢ − uᵢ| ≤ η. This module does not construct a response.
--
-- Forward step at a state x ≥ 0 with Σ x = X > 0. Let p = x / X and let k
-- be the largest-remainder rounding of K p (Arithmetic.MassRoundSharp). Set
-- v = clip_B(raw) and y = v − d. Then pos x = x and
--
--   Σ x v ≤ d X,     so     cross(x, y) = Σ x (v − d) ≤ 0.
--
-- The proof uses PositiveAverageBlock.block-sum, MassRoundSharp.sharp-err
-- (Σ |K pᵢ − kᵢ| ≤ m/2 ≤ m) and K p·v = K(q·Σ x v). At X ≤ 0 all xᵢ vanish
-- and the cross sum is zero; the composition is (K, 0, …, 0).
--
-- Each step (Choice) also records the block deficits du of its composition,
-- with duᵢ ≤ yᵢ + d + η (shift). PositiveAverageDeficit sums them.
--
-- Backward run. Plan T x builds, from the state x, T forward steps and a
-- Run (B + d) of length T whose first coordinates are x. The next state is
-- pos(x + y). The tail run is extended by PositiveRun.extend, which keeps
-- the quantity (extend-value). At T = 0 the run is stop on triples (xᵢ, 0, 0).
--
-- run-bound: starting from x = 0, the terminal state satisfies
--
--   Σ x_T² ≤ T m (B + d)²    (PositiveRunCount.run-count).

module Arithmetic.PositiveAverage where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; zipWith; length; replicate)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.List.Properties as LP using (length-map)
open import Data.Nat.Base using (ℕ; zero; suc; pred)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)

open import Arithmetic.MassRound using (sumℚ; sumℕ; sum-scale; entries; entries-len; errList)
import Arithmetic.MassRoundSharp as MRS
open MRS using (sharp; sharp-sum; sharp-err)
open import Arithmetic.NatRational using (natℚ; nat-nonneg)
open import Arithmetic.PositiveAdvance as Adv using (Steps; old; pos-nonneg)
open import Arithmetic.PositiveBound using (InBound)
open import Arithmetic.PositiveIncrement using (cross; base)
open import Arithmetic.PositivePartSquare using (pos; pos-yes)
open import Arithmetic.PositiveRun using (Run; value; stop; AlignedP; extend; extend-value)
open import Arithmetic.PositiveRunCount using (run-count)
open import Arithmetic.PositiveAverageBlock

------------------------------------------------------------------------
-- The block response

record Response (m K : ℕ) (B c η : ℚ) : Set where
  field
    u   : (k : List ℕ) → sumℕ k ≡ K → length k ≡ m → List ℚ
    raw : (k : List ℕ) → sumℕ k ≡ K → length k ≡ m → List ℚ
    u-len   : ∀ k σ len → length (u k σ len) ≡ m
    raw-len : ∀ k σ len → length (raw k σ len) ≡ m
    u-abs   : ∀ k σ len → All (λ z → ∣ z ∣ ≤ B) (u k σ len)
    u-dot   : ∀ k σ len → dotN k (u k σ len) ≤ c
    close   : ∀ k σ len → All (λ z → ∣ z ∣ ≤ η) (zipWith _-_ (raw k σ len) (u k σ len))

------------------------------------------------------------------------
-- Small list and sum lemmas

zipP : List ℚ → List ℚ → List (ℚ × ℚ)
zipP = zipWith _,_

sqP : List ℚ → ℚ
sqP xs = sumℚ (map (λ z → pos z * pos z) xs)

headQ : List ℚ → ℚ
headQ [] = 0ℚ
headQ (z ∷ _) = z

tailQ : List ℚ → List ℚ
tailQ [] = []
tailQ (_ ∷ zs) = zs

rep-len : ∀ {A : Set} n (a : A) → length (replicate n a) ≡ n
rep-len zero _ = refl
rep-len (suc n) a = cong suc (rep-len n a)

rep-ℕ-sum : ∀ n → sumℕ (replicate n 0) ≡ 0
rep-ℕ-sum zero = refl
rep-ℕ-sum (suc n) = rep-ℕ-sum n

rep-all : ∀ n → All (0ℚ ≤_) (replicate n 0ℚ)
rep-all zero = []ₐ
rep-all (suc n) = QP.≤-refl ∷ₐ rep-all n

pos0 : pos 0ℚ ≡ 0ℚ
pos0 = pos-yes QP.≤-refl

sqP-zeros : ∀ n → sqP (replicate n 0ℚ) ≡ 0ℚ
sqP-zeros zero = refl
sqP-zeros (suc n) =
  trans (cong₂ _+_ (trans (cong₂ _*_ pos0 pos0) (QP.*-zeroˡ 0ℚ)) (sqP-zeros n))
        (QP.+-identityˡ 0ℚ)

-- base is the positive-part square sum of the first coordinates.
base-proj : ∀ ps → base ps ≡ sqP (map proj₁ ps)
base-proj [] = refl
base-proj ((x , y) ∷ ps) = cong (pos x * pos x +_) (base-proj ps)

sumℚ-nonneg : ∀ {xs} → All (0ℚ ≤_) xs → 0ℚ ≤ sumℚ xs
sumℚ-nonneg []ₐ = QP.≤-refl
sumℚ-nonneg (h ∷ₐ hs) =
  QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ 0ℚ))) (QP.+-mono-≤ h (sumℚ-nonneg hs))

-- Nonnegative entries with sum at most 0 are zero.
zero-all : ∀ {xs} → All (0ℚ ≤_) xs → sumℚ xs ≤ 0ℚ → All (λ z → z ≡ 0ℚ) xs
zero-all []ₐ _ = []ₐ
zero-all {x ∷ xs} (h ∷ₐ hs) le = xz ∷ₐ zero-all hs le'
  where
  x≤0 : x ≤ 0ℚ
  x≤0 = QP.≤-trans (QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ x)))
                                (QP.+-monoʳ-≤ x (sumℚ-nonneg hs))) le
  xz : x ≡ 0ℚ
  xz = QP.≤-antisym x≤0 h
  le' : sumℚ xs ≤ 0ℚ
  le' = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ (sumℚ xs))))
                   (subst (λ z → z + sumℚ xs ≤ 0ℚ) xz le)

-- A list of zeros has zero cross sum with any second coordinates.
cross-zero : ∀ xs ys → All (λ z → z ≡ 0ℚ) xs → cross (zipP xs ys) ≡ 0ℚ
cross-zero [] _ _ = refl
cross-zero (_ ∷ _) [] _ = refl
cross-zero (x ∷ xs) (y ∷ ys) (xz ∷ₐ zs) =
  trans (cong₂ _+_ (trans (cong (_* y) (trans (cong pos xz) pos0)) (QP.*-zeroˡ y))
                   (cross-zero xs ys zs))
        (QP.+-identityʳ 0ℚ)

scale-step : ∀ c a v D → (c * a) * v + c * D ≡ c * (a * v + D)
scale-step = solve-∀

-- dotℚ (c · as) vs = c · dotℚ as vs.
dotℚ-scale : ∀ c as vs → dotℚ (map (c *_) as) vs ≡ c * dotℚ as vs
dotℚ-scale c [] _ = sym (QP.*-zeroʳ c)
dotℚ-scale c (_ ∷ _) [] = sym (QP.*-zeroʳ c)
dotℚ-scale c (a ∷ as) (v ∷ vs) =
  trans (cong ((c * a) * v +_) (dotℚ-scale c as vs)) (scale-step c a v (dotℚ as vs))

ringL : ∀ x v n D S → x * (v + n) + (D + n * S) ≡ (x * v + D) + n * (x + S)
ringL = solve-∀

ringA : ∀ c e f → (c + e) + f ≡ (c + f) + e
ringA = solve-∀

ringB : ∀ X K q S → X * (K * (q * S)) ≡ K * S * (q * X)
ringB = solve-∀

ringC : ∀ X K d → X * (K * d) ≡ K * (d * X)
ringC = solve-∀

dX-zero : ∀ d X → d * X + (- d) * X ≡ 0ℚ
dX-zero = solve-∀

-- Σ x (v + n) = Σ x v + n Σ x for equal lengths and nonnegative x.
cross-lin : ∀ n xs vs → All (0ℚ ≤_) xs → length vs ≡ length xs →
            cross (zipP xs (map (λ v → v + n) vs)) ≡ dotℚ xs vs + n * sumℚ xs
cross-lin n [] _ _ _ = sym (trans (cong (0ℚ +_) (QP.*-zeroʳ n)) (QP.+-identityʳ 0ℚ))
cross-lin n (x ∷ xs) [] _ ()
cross-lin n (x ∷ xs) (v ∷ vs) (h ∷ₐ hs) lv =
  trans (cong₂ _+_ (cong (_* (v + n)) (pos-yes h)) (cross-lin n xs vs hs (cong pred lv)))
        (ringL x v n (dotℚ xs vs) (sumℚ xs))

------------------------------------------------------------------------
-- Positive-part step facts used by the run

zip-len : ∀ xs ys → length ys ≡ length xs → length (zipP xs ys) ≡ length xs
zip-len [] _ _ = refl
zip-len (_ ∷ _) [] ()
zip-len (_ ∷ xs) (_ ∷ ys) h = cong suc (zip-len xs ys (cong pred h))

map-proj1-zip : ∀ xs ys → length ys ≡ length xs → map proj₁ (zipP xs ys) ≡ xs
map-proj1-zip [] _ _ = refl
map-proj1-zip (_ ∷ _) [] ()
map-proj1-zip (x ∷ xs) (y ∷ ys) h = cong (x ∷_) (map-proj1-zip xs ys (cong pred h))

nonneg-map : ∀ ps → All (0ℚ ≤_) (map (λ p → pos (proj₁ p + proj₂ p)) ps)
nonneg-map [] = []ₐ
nonneg-map (p ∷ ps) = pos-nonneg (proj₁ p + proj₂ p) ∷ₐ nonneg-map ps

-- A head of pairs aligned with the steps of a run.
alignedFrom : ∀ ps t → map (λ p → pos (proj₁ p + proj₂ p)) ps ≡ map proj₁ (old t) →
              AlignedP ps t
alignedFrom [] Adv.[] _ = tt
alignedFrom ((x , y) ∷ ps) (Adv.step x' _ _ t) eq =
  cong headQ eq , alignedFrom ps t (cong tailQ eq)
alignedFrom [] (Adv.step _ _ _ _) ()
alignedFrom ((_ , _) ∷ _) Adv.[] ()

-- Triples (xᵢ, 0, 0): the run with no advances.
triples : List ℚ → Steps
triples [] = Adv.[]
triples (x ∷ xs) = Adv.step x 0ℚ 0ℚ (triples xs)

triples-first : ∀ xs → map proj₁ (old (triples xs)) ≡ xs
triples-first [] = refl
triples-first (x ∷ xs) = cong (x ∷_) (triples-first xs)

------------------------------------------------------------------------
-- Clipping of the raw values and the shift by −d

all-clip : ∀ B rs → 0ℚ ≤ B → All (λ v → (- B ≤ v) × (v ≤ B)) (map (clip B) rs)
all-clip B [] _ = []ₐ
all-clip B (r ∷ rs) h = clip-range B r h ((- B) QP.≤? r) (r QP.≤? B) ∷ₐ all-clip B rs h

shift-lo : ∀ B d v → - B ≤ v → - (B + d) ≤ v + (- d)
shift-lo B d v lo =
  QP.≤-trans (QP.≤-reflexive (QP.neg-distrib-+ B d)) (QP.+-monoˡ-≤ (- d) lo)

shift-hi : ∀ B d v → 0ℚ ≤ d → v ≤ B → v + (- d) ≤ B + d
shift-hi B d v 0≤d hi =
  QP.≤-trans (QP.+-monoʳ-≤ v (QP.≤-trans (neg-nonpos 0≤d) 0≤d)) (QP.+-monoˡ-≤ d hi)

all-shift : ∀ B d vs → 0ℚ ≤ d → All (λ v → (- B ≤ v) × (v ≤ B)) vs →
            All (λ y → (- (B + d) ≤ y) × (y ≤ B + d)) (map (λ v → v + (- d)) vs)
all-shift B d [] _ []ₐ = []ₐ
all-shift B d (v ∷ vs) h0 ((lo , hi) ∷ₐ hs) =
  (shift-lo B d v lo , shift-hi B d v h0 hi) ∷ₐ all-shift B d vs h0 hs

zip-inBound : ∀ {Bd} xs ys → All (λ y → (- Bd ≤ y) × (y ≤ Bd)) ys →
              All (InBound Bd) (zipP xs ys)
zip-inBound [] _ _ = []ₐ
zip-inBound (_ ∷ _) [] _ = []ₐ
zip-inBound (x ∷ xs) (y ∷ ys) (h ∷ₐ hs) = h ∷ₐ zip-inBound xs ys hs

-- Shifted clipped raw values: y = clip_B(raw) − d.
shifted : ℚ → ℚ → List ℚ → List ℚ
shifted B d raws = map (λ v → v + (- d)) (map (clip B) raws)

shifted-len : ∀ B d raws → length (shifted B d raws) ≡ length raws
shifted-len B d raws = trans (length-map _ (map (clip B) raws)) (length-map _ raws)

------------------------------------------------------------------------
-- Scalars for the positive case

-- 1/X for X > 0.
recipPos : (X : ℚ) → 0ℚ < X → ℚ
recipPos X h = (ℚ.1/_) X {{QP.pos⇒nonZero X {{positive h}}}}

recip-inv : ∀ X (h : 0ℚ < X) → recipPos X h * X ≡ 1ℚ
recip-inv X h = QP.*-inverseˡ X {{QP.pos⇒nonZero X {{positive h}}}}

recip-nonneg : ∀ X (h : 0ℚ < X) → 0ℚ ≤ recipPos X h
recip-nonneg X h = QP.<⇒≤ (QP.positive⁻¹ ((ℚ.1/_) X {{QP.pos⇒nonZero X {{positive h}}}})
                              {{QP.1/pos⇒pos X {{positive h}}}})

mul-nonneg : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonneg a b ha hb =
  QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ b)))
             (QP.*-monoʳ-≤-nonNeg b {{nonNegative hb}} ha)

mul-all : ∀ q xs → 0ℚ ≤ q → All (0ℚ ≤_) xs → All (0ℚ ≤_) (map (q *_) xs)
mul-all q [] _ []ₐ = []ₐ
mul-all q (_ ∷ xs) hq (h ∷ₐ hs) = mul-nonneg q _ hq h ∷ₐ mul-all q xs hq hs

-- 1/2 ≤ 1, checked by evaluation.
half-le-one : ½ ≤ 1ℚ
half-le-one = toWitness {a? = ½ QP.≤? 1ℚ} tt

half-le : ∀ n → natℚ n * ½ ≤ natℚ n
half-le n = QP.≤-trans (QP.*-monoˡ-≤-nonNeg (natℚ n) {{nonNegative (nat-nonneg n)}} half-le-one)
                       (QP.≤-reflexive (QP.*-identityʳ (natℚ n)))

-- The errors of the block are the errList sums of the rounding.
errs-eq : ∀ K ps nn ks → errs (map (natℚ K *_) ps) ks ≡ sumℚ (errList K ks (entries K ps nn))
errs-eq K [] _ [] = refl
errs-eq K [] _ (_ ∷ _) = refl
errs-eq K (_ ∷ _) (_ ∷ₐ _) [] = refl
errs-eq K (p ∷ ps) (_ ∷ₐ nn) (k ∷ ks) = cong (∣ natℚ K * p - natℚ k ∣ +_) (errs-eq K ps nn ks)

go-len : ∀ es is → length (MRS.go es is) ≡ length es
go-len [] _ = refl
go-len ((_ , _ , _) ∷ es) is with MRS.find0 is
... | yes _ = cong suc (go-len es (MRS.shift is))
... | no _ = cong suc (go-len es (MRS.shift is))

sharp-len : ∀ K ps nn Σp → length (sharp K ps nn Σp) ≡ length ps
sharp-len K ps nn Σp = trans (go-len (entries K ps nn) _) (entries-len K ps nn)

------------------------------------------------------------------------
-- Block deficits of one step

-- u_i ≤ y_i + c for every coordinate.
data Shift (c : ℚ) : List ℚ → List ℚ → Set where
  snil  : Shift c [] []
  scons : ∀ {u y us ys} → u ≤ y + c → Shift c us ys → Shift c (u ∷ us) (y ∷ ys)

ring-r1 : ∀ b η → (- η) + (b + η) ≡ b
ring-r1 = solve-∀

ring-r2 : ∀ a b η → (a - b) + (b + η) ≡ a + η
ring-r2 = solve-∀

ring-c : ∀ a d η → a + η ≡ (a + (- d)) + (d + η)
ring-c = solve-∀

-- Addition is monotone; the arguments are explicit to keep unification cheap.
add-mono : ∀ a b c d → a ≤ b → c ≤ d → a + c ≤ b + d
add-mono _ _ _ _ h k = QP.+-mono-≤ h k

-- -η ≤ a − b gives b ≤ a + η.
rearr : ∀ a b η → - η ≤ a - b → b ≤ a + η
rearr a b η h = QP.≤-trans (QP.≤-reflexive (sym (ring-r1 b η)))
                  (QP.≤-trans (add-mono (- η) (a - b) (b + η) (b + η) h QP.≤-refl) (QP.≤-reflexive (ring-r2 a b η)))

------------------------------------------------------------------------
-- Module of the forward step and the backward run

module Forward (m₀ K : ℕ) (Kpos : 0ℚ < natℚ K) (B c η d : ℚ)
               (0≤B : 0ℚ ≤ B) (0≤η : 0ℚ ≤ η) (0≤d : 0ℚ ≤ d)
               (hd : natℚ K * d ≡ c + B * natℚ (suc m₀) + natℚ K * η)
               (resp : Response (suc m₀) K B c η) where

  Valid : List ℚ → Set
  Valid x = All (0ℚ ≤_) x × (length x ≡ suc m₀)

  c0 : ℚ
  c0 = d + η

  -- Deficits of a composition k: u_i ≤ y_i + c0 with y = shifted clipped raw values.
  -- Clipping does not increase the error of the raw value.
  shift-of : ∀ us raws → length us ≡ length raws →
             All (λ z → ∣ z ∣ ≤ B) us → All (λ z → ∣ z ∣ ≤ η) (zipWith _-_ raws us) →
             Shift c0 us (shifted B d raws)
  shift-of [] [] _ _ _ = snil
  shift-of (u ∷ us) (r ∷ raws) len (ub ∷ₐ ubs) (cl ∷ₐ cls) =
    scons (coord-shift u r (proj₁ (abs-bound ub)) (proj₂ (abs-bound ub))
                           (proj₁ (abs-bound cl)) (proj₂ (abs-bound cl)))
          (shift-of us raws (cong pred len) ubs cls)
    where
    coord-shift : ∀ u r → - B ≤ u → u ≤ B → - η ≤ r - u → r - u ≤ η →
                  u ≤ (clip B r + (- d)) + c0
    coord-shift u r lo hi lo' hi' =
      QP.≤-trans (rearr (clip B r) u η (proj₁ (clip-close B η u r 0≤η lo hi lo' hi'
                                                ((- B) QP.≤? r) (r QP.≤? B))))
                 (QP.≤-reflexive (ring-c (clip B r) d η))
  shift-of [] (_ ∷ _) () _ _
  shift-of (_ ∷ _) [] () _ _

  shifted-shift : (kk : List ℕ) (σ : sumℕ kk ≡ K) (len : length kk ≡ suc m₀) →
                  Shift c0 (Response.u resp kk σ len) (shifted B d (Response.raw resp kk σ len))
  shifted-shift kk σ len =
    shift-of (Response.u resp kk σ len) (Response.raw resp kk σ len)
             (trans (Response.u-len resp kk σ len) (sym (Response.raw-len resp kk σ len)))
             (Response.u-abs resp kk σ len) (Response.close resp kk σ len)

  -- The forward step at x: shifted deficits y with cross(x, y) ≤ 0, and the block deficits du.
  record Choice (x : List ℚ) : Set where
    field
      y        : List ℚ
      y-len    : length y ≡ suc m₀
      bnd      : All (InBound (B + d)) (zipP x y)
      cross-le : cross (zipP x y) ≤ 0ℚ
      du       : List ℚ
      shift    : Shift c0 du y

  -- Sum zero: the spike composition (K, 0, …, 0) and cross sum zero.
  spike : List ℕ
  spike = K ∷ replicate m₀ 0

  spike-sum : sumℕ spike ≡ K
  spike-sum = trans (cong (K ℕ.+_) (rep-ℕ-sum m₀)) (ℕP.+-identityʳ K)

  spike-len : length spike ≡ suc m₀
  spike-len = cong suc (rep-len {ℕ} m₀ 0)

  zeroChoice : (x : List ℚ) → All (0ℚ ≤_) x → length x ≡ suc m₀ → sumℚ x ≤ 0ℚ → Choice x
  zeroChoice x nn len X≤0 = record
    { y = shifted B d raw₀
    ; y-len = trans (shifted-len B d raw₀) (Response.raw-len resp spike spike-sum spike-len)
    ; bnd = zip-inBound x (shifted B d raw₀) (all-shift B d (map (clip B) raw₀) 0≤d (all-clip B raw₀ 0≤B))
    ; cross-le = QP.≤-reflexive (cross-zero x (shifted B d raw₀) (zero-all nn X≤0))
    ; du = Response.u resp spike spike-sum spike-len
    ; shift = shifted-shift spike spike-sum spike-len
    }
    where
    raw₀ = Response.raw resp spike spike-sum spike-len

  posChoice : (x : List ℚ) → All (0ℚ ≤_) x → length x ≡ suc m₀ → 0ℚ < sumℚ x → Choice x
  posChoice x nn len X>0 = record
    { y = y₁
    ; y-len = trans (shifted-len B d vr) (Response.raw-len resp kk σ lenK)
    ; bnd = zip-inBound x y₁ (all-shift B d (map (clip B) vr) 0≤d (all-clip B vr 0≤B))
    ; cross-le = QP.≤-trans (QP.≤-reflexive crossEq)
                   (QP.≤-trans (QP.+-monoˡ-≤ ((- d) * sumℚ x) H5)
                               (QP.≤-reflexive (dX-zero d (sumℚ x))))
    ; du = uu
    ; shift = shifted-shift kk σ lenK
    }
    where
    X = sumℚ x
    q = recipPos X X>0
    qnn = recip-nonneg X X>0
    p = map (q *_) x
    pnn = mul-all q x qnn nn
    Σp : sumℚ p ≡ 1ℚ
    Σp = trans (sum-scale q x) (recip-inv X X>0)
    lenp : length p ≡ suc m₀
    lenp = trans (length-map _ x) len
    kk = sharp K p pnn Σp
    σ = sharp-sum K p pnn Σp
    lenK : length kk ≡ suc m₀
    lenK = trans (sharp-len K p pnn Σp) lenp
    uu = Response.u resp kk σ lenK
    vr = Response.raw resp kk σ lenK
    v = map (clip B) vr
    aa = map (natℚ K *_) p
    lk : length kk ≡ length aa
    lk = trans lenK (sym (trans (length-map _ p) lenp))
    lu : length uu ≡ length kk
    lu = trans (Response.u-len resp kk σ lenK) (sym lenK)
    lr : length vr ≡ length uu
    lr = trans (Response.raw-len resp kk σ lenK) (sym (Response.u-len resp kk σ lenK))
    blk = block-sum 0≤η 0≤B (aligned-of aa kk uu vr lk lu lr
            (Response.u-abs resp kk σ lenK) (Response.close resp kk σ lenK))
    errsB : errs aa kk ≤ natℚ (suc m₀)
    errsB = QP.≤-trans (QP.≤-reflexive (errs-eq K p pnn kk))
              (QP.≤-trans (proj₂ (sharp-err K p pnn Σp))
                (QP.≤-trans (QP.≤-reflexive (cong (λ t → natℚ t * ½) lenp)) (half-le (suc m₀))))
    sumκ : natℚ (sumℕ kk) * η ≡ natℚ K * η
    sumκ = cong (λ t → natℚ t * η) σ
    blk≤ : dotℚ aa v ≤ (c + natℚ K * η) + B * natℚ (suc m₀)
    blk≤ = QP.≤-trans blk
             (QP.+-mono-≤ (QP.+-mono-≤ (Response.u-dot resp kk σ lenK) (QP.≤-reflexive sumκ))
                          (QP.*-monoˡ-≤-nonNeg B {{nonNegative 0≤B}} errsB))
    H1 : dotℚ aa v ≤ natℚ K * d
    H1 = QP.≤-trans blk≤ (QP.≤-reflexive (trans (ringA c (natℚ K * η) (B * natℚ (suc m₀))) (sym hd)))
    S = dotℚ x v
    scaleEq : dotℚ aa v ≡ natℚ K * (q * S)
    scaleEq = trans (dotℚ-scale (natℚ K) p v) (cong (natℚ K *_) (dotℚ-scale q x v))
    H2 : natℚ K * (q * S) ≤ natℚ K * d
    H2 = QP.≤-trans (QP.≤-reflexive (sym scaleEq)) H1
    H3 : X * (natℚ K * (q * S)) ≤ X * (natℚ K * d)
    H3 = QP.*-monoˡ-≤-nonNeg X {{nonNegative (QP.<⇒≤ X>0)}} H2
    H4 : natℚ K * S ≤ natℚ K * (d * X)
    H4 = QP.≤-trans (QP.≤-reflexive (sym (trans (ringB X (natℚ K) q S)
                        (trans (cong (natℚ K * S *_) (recip-inv X X>0)) (QP.*-identityʳ (natℚ K * S))))))
           (QP.≤-trans H3 (QP.≤-reflexive (ringC X (natℚ K) d)))
    H5 : S ≤ d * X
    H5 = QP.*-cancelˡ-≤-pos (natℚ K) {{positive Kpos}} H4
    y₁ = shifted B d vr
    lenV : length v ≡ length x
    lenV = trans (length-map _ vr) (trans (Response.raw-len resp kk σ lenK) (sym len))
    crossEq : cross (zipP x y₁) ≡ S + (- d) * X
    crossEq = cross-lin (- d) x v nn lenV

  -- Choice at a state: split on the sign of Σ x.
  choose : (x : List ℚ) → Valid x → Choice x
  choose x (nn , len) with sumℚ x QP.≤? 0ℚ
  ... | yes X≤0 = zeroChoice x nn len X≤0
  ... | no ¬X≤0 = posChoice x nn len (QP.≰⇒> ¬X≤0)

  -- The advanced state pos(x + y).
  next : (x : List ℚ) → Choice x → List ℚ
  next x ch = map (λ p → pos (proj₁ p + proj₂ p)) (zipP x (Choice.y ch))

  next-valid : (x : List ℚ) → Valid x → (ch : Choice x) → Valid (next x ch)
  next-valid x (_ , len) ch = nonneg-map ps , trans (length-map _ ps) (trans (zip-len x y lenY) len)
    where
    open Choice ch
    ps = zipP x y
    lenY : length y ≡ length x
    lenY = trans y-len (sym len)

  -- Forward run of T steps from x.
  record Plan (T : ℕ) (x : List ℚ) : Set where
    field
      steps       : Steps
      run         : Run (B + d) steps T
      first       : map proj₁ (old steps) ≡ x
      final       : List ℚ
      final-valid : Valid final
      value-sq    : value run ≡ sqP final

  mutual
    plan : (T : ℕ) (x : List ℚ) → Valid x → Plan T x
    plan zero x vx = record
      { steps = triples x
      ; run = stop (triples x)
      ; first = triples-first x
      ; final = x
      ; final-valid = vx
      ; value-sq = trans (base-proj (old (triples x))) (cong sqP (triples-first x))
      }
    plan (suc T) x vx = planStep T x vx (choose x vx)

    planStep : (T : ℕ) (x : List ℚ) → Valid x → Choice x → Plan (suc T) x
    planStep T x vx ch = record
      { steps = proj₁ ext
      ; run = proj₂ (proj₂ ext)
      ; first = trans (cong (map proj₁) (proj₁ (proj₂ ext))) (map-proj1-zip x y lenY)
      ; final = Plan.final tl
      ; final-valid = Plan.final-valid tl
      ; value-sq = trans (extend-value ps (Plan.steps tl) al bnd cross-le (Plan.run tl))
                         (Plan.value-sq tl)
      }
      where
      open Choice ch
      lenY : length y ≡ length x
      lenY = trans y-len (sym (proj₂ vx))
      ps = zipP x y
      tl = plan T (next x ch) (next-valid x vx ch)
      al = alignedFrom ps (Plan.steps tl) (sym (Plan.first tl))
      ext = extend ps (Plan.steps tl) al bnd cross-le (Plan.run tl)

  -- Nonnegativity of B + d.
  Bd≥0 : 0ℚ ≤ B + d
  Bd≥0 = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ 0ℚ))) (QP.+-mono-≤ 0≤B 0≤d)

  zeros-valid : Valid (replicate (suc m₀) 0ℚ)
  zeros-valid = rep-all (suc m₀) , rep-len {ℚ} (suc m₀) 0ℚ

  -- Starting from x = 0, the terminal state satisfies
  -- Σ x_T² ≤ T m (B + d)².
  run-bound : (T : ℕ) → sqP (Plan.final (plan T (replicate (suc m₀) 0ℚ) zeros-valid))
                 ≤ natℚ (T ℕ.* suc m₀) * ((B + d) * (B + d))
  run-bound T = QP.≤-trans (QP.≤-reflexive (sym (Plan.value-sq P)))
                  (QP.≤-trans (run-count Bd≥0 (Plan.run P))
                    (QP.≤-reflexive (trans (cong₂ _+_ baseZero (cong (λ t → natℚ (T ℕ.* t) * ((B + d) * (B + d))) lenOld))
                                           (QP.+-identityˡ _))))
    where
    P = plan T (replicate (suc m₀) 0ℚ) zeros-valid
    baseZero : base (old (Plan.steps P)) ≡ 0ℚ
    baseZero = trans (base-proj (old (Plan.steps P))) (trans (cong sqP (Plan.first P)) (sqP-zeros (suc m₀)))
    lenOld : length (old (Plan.steps P)) ≡ suc m₀
    lenOld = trans (sym (length-map proj₁ (old (Plan.steps P))))
                   (trans (cong length (Plan.first P)) (rep-len {ℚ} (suc m₀) 0ℚ))
