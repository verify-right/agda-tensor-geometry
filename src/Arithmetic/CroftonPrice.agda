{-# OPTIONS --safe --without-K #-}
-- Fractions over an ordered domain K, telescoping of sector weights, and the
-- formal logarithmic price of the finite Crofton construction.
--
-- Weights live in K but K has no inverses, so a weight is a `Frac`: a pair
-- (num , den) with den ≠ 0, equal to (num′ , den′) when num·den′ = num′·den.
-- For a gap d ∈ ℚ² and a ray A of length ℓA ≠ 0 put
--
--   φ_d(A) = (ι cross(A,d) , ℓA).
--
-- The weight of the sector (A,B) is φ_d(A) − φ_d(B) (Arithmetic.CroftonWeight).
--
-- Theorem `chain-telescope`. For rays R₀ … Rₙ the sum of the weights of the
-- consecutive sectors (R₀,R₁), …, (Rₙ₋₁,Rₙ) equals φ_d(R₀) − φ_d(Rₙ). This is
-- the telescoping behind refinement invariance: inserting a ray into a sector
-- does not change the total weight.
--
-- Theorem `φ-wire`. For R = J e the value φ_e(R) is −‖e‖ and for R = −J e it
-- is +‖e‖ (ℓ the length of e). With `chain-telescope`, a counterclockwise chain
-- from −J e to J e has total weight  φ_e(−Je) − φ_e(Je) = 2‖e‖ for the gap e,
-- and the opposite half circle gives another 2‖e‖. Hence the circle integral
-- of |⟨u,e⟩| is 4‖e‖, the Cauchy–Crofton wire law, and the factor 1/4 gives
-- length ‖e‖ (checked numerically in examples/python/crofton_finite_price.py).
--
-- Logarithmic prices. A `LogSum` is a finite list of terms (r , w) denoting
-- w · log₂ r with r ∈ ℕ (rank) and w a Frac. It is a formal expression only:
-- no claim is made that the coefficientwise order is the real order, or that
-- the logarithms of distinct primes are independent. Comparison with real
-- values is a separate obligation.
module Arithmetic.CroftonPrice where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonWeight using (crossℚ; weightNum; weightDen)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Data.List.Base
import Data.Nat.Base
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; -_ to -ℚ_; _-_ to _-ℚ_)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

-- Formal sums Σ w_i · log₂ r_i over any coefficient type.
LogSum : Set → Set
LogSum W = List (ℕ × W)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Lengths K E using (IsLenK)
  open IsLenK

  record Frac : Set where
    constructor _/_[_]
    field
      num den : Carrier
      den≢0   : den ≢ 0#
  open Frac

  infix 4 _≈_
  _≈_ : Frac → Frac → Set
  x ≈ y = num x * den y ≡ num y * den x

  private
    ×≢0 : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
    ×≢0 a≠0 b≠0 p with no-zero-divisors p
    ... | inj₁ z = a≠0 z
    ... | inj₂ z = b≠0 z

    cancel : ∀ {c x y} → c ≢ 0# → c * x ≡ c * y → x ≡ y
    cancel {c} {x} {y} c≠0 h with no-zero-divisors {c} {x + - y} (trans (dist c x y) (trans (cong (λ t → t + - (c * y)) h) (+-inverseʳ (c * y))))
      where dist : ∀ c x y → c * (x + - y) ≡ c * x + - (c * y)
            dist = λ c x y → solve 3 (λ c x y → (c :* (x :+ (:- y))) := ((c :* x) :+ (:- (c :* y)))) refl c x y
    ... | inj₁ z = ⊥-elim (c≠0 z)
    ... | inj₂ z = trans (sym (cancelʳ x y)) (trans (cong (_+ y) z) (+-identityˡ y))
      where cancelʳ : ∀ x y → x + - y + y ≡ x
            cancelʳ = λ x y → solve 2 (λ x y → (((x :+ (:- y)) :+ y)) := x) refl x y

  ≈-refl : ∀ {x} → x ≈ x
  ≈-refl = refl

  ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
  ≈-sym = sym

  ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  ≈-trans {x} {y} {z} p q = cancel (den≢0 y) (trans (e1 (num x) (den z) (den y)) (trans (cong (_* den z) p)
      (trans (e2 (num y) (den x) (den z)) (trans (cong (den x *_) q) (e3 (den x) (num z) (den y))))))
    where
    e1 : ∀ a c b → b * (a * c) ≡ (a * b) * c
    e1 = λ a c b → solve 3 (λ a c b → (b :* (a :* c)) := ((a :* b) :* c)) refl a c b
    e2 : ∀ b a c → (b * a) * c ≡ a * (b * c)
    e2 = λ b a c → solve 3 (λ b a c → ((b :* a) :* c) := (a :* (b :* c))) refl b a c
    e3 : ∀ a c b → a * (c * b) ≡ b * (c * a)
    e3 = λ a c b → solve 3 (λ a c b → (a :* (c :* b)) := (b :* (c :* a))) refl a c b

  infixl 6 _⊞_ _⊟_
  _⊞_ _⊟_ : Frac → Frac → Frac
  x ⊞ y = (num x * den y + num y * den x) / (den x * den y) [ ×≢0 (den≢0 x) (den≢0 y) ]
  x ⊟ y = (num x * den y + - (num y * den x)) / (den x * den y) [ ×≢0 (den≢0 x) (den≢0 y) ]

  -- Congruence of ⊟ in both arguments.
  ⊟-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊟ y ≈ x′ ⊟ y′
  ⊟-cong {x} {x′} {y} {y′} hx hy =
    trans (re (num x) (den x′) (den y) (den y′) (num y) (den x))
     (trans (cong₂ (λ a b → a * (den y * den y′) + - (b * (den x * den x′))) hx hy)
       (re′ (num x′) (den x) (den y) (den y′) (num y′) (den x′)))
    where
    re : ∀ nx dx′ dy dy′ ny dx → (nx * dy + - (ny * dx)) * (dx′ * dy′)
         ≡ (nx * dx′) * (dy * dy′) + - ((ny * dy′) * (dx * dx′))
    re = λ nx dx′ dy dy′ ny dx → solve 6 (λ nx dx′ dy dy′ ny dx → ((nx :* dy) :+ (:- (ny :* dx))) :* (dx′ :* dy′)
         := ((nx :* dx′) :* (dy :* dy′)) :+ (:- ((ny :* dy′) :* (dx :* dx′)))) refl nx dx′ dy dy′ ny dx
    re′ : ∀ nx′ dx dy dy′ ny′ dx′ → (nx′ * dx) * (dy * dy′) + - ((ny′ * dy) * (dx * dx′))
          ≡ (nx′ * dy′ + - (ny′ * dx′)) * (dx * dy)
    re′ = λ nx′ dx dy dy′ ny′ dx′ → solve 6 (λ nx′ dx dy dy′ ny′ dx′ → ((nx′ :* dx) :* (dy :* dy′)) :+ (:- ((ny′ :* dy) :* (dx :* dx′)))
         := ((nx′ :* dy′) :+ (:- (ny′ :* dx′))) :* (dx :* dy)) refl nx′ dx dy dy′ ny′ dx′

  -- c ⊞ − respects ≈.
  ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
  ⊞-congʳ {c} {a} {b} h =
    trans (re (num c) (den a) (den c) (num a) (den b))
     (trans (cong (λ t → (num c * den a) * (den c * den b) + (den c * den c) * t) h′)
       (re′ (num c) (den b) (den c) (num b) (den a)))
    where
    h′ : num a * den b ≡ num b * den a
    h′ = h
    re : ∀ nc da dc na db → (nc * da + na * dc) * (dc * db) ≡ (nc * da) * (dc * db) + (dc * dc) * (na * db)
    re = λ nc da dc na db → solve 5 (λ nc da dc na db → ((nc :* da) :+ (na :* dc)) :* (dc :* db)
           := ((nc :* da) :* (dc :* db)) :+ ((dc :* dc) :* (na :* db))) refl nc da dc na db
    re′ : ∀ nc db dc nb da → (nc * da) * (dc * db) + (dc * dc) * (nb * da)
           ≡ (nc * db + nb * dc) * (dc * da)
    re′ = λ nc db dc nb da → solve 5 (λ nc db dc nb da → ((nc :* da) :* (dc :* db)) :+ ((dc :* dc) :* (nb :* da))
           := ((nc :* db) :+ (nb :* dc)) :* (dc :* da)) refl nc db dc nb da

  -- (x − y) + (y − z) = x − z
  ⊟-telescope : ∀ x y z → (x ⊟ y) ⊞ (y ⊟ z) ≈ x ⊟ z
  ⊟-telescope x y z = go (num x) (num y) (num z) (den x) (den y) (den z)
    where
    go : ∀ nx ny nz dx dy dz →
      ((nx * dy + - (ny * dx)) * (dy * dz) + (ny * dz + - (nz * dy)) * (dx * dy)) * (dx * dz)
      ≡ (nx * dz + - (nz * dx)) * ((dx * dy) * (dy * dz))
    go = λ nx ny nz dx dy dz → solve 6 (λ nx ny nz dx dy dz →
      ((((nx :* dy) :+ (:- (ny :* dx))) :* (dy :* dz)) :+ (((ny :* dz) :+ (:- (nz :* dy))) :* (dx :* dy))) :* (dx :* dz)
      := ((nx :* dz) :+ (:- (nz :* dx))) :* ((dx :* dy) :* (dy :* dz))) refl nx ny nz dx dy dz

  ------------------------------------------------------------------
  -- Rays, the boundary function φ and chains of sectors

  record Ray : Set where
    constructor ray
    field
      vec  : Point
      len  : Carrier
      isLen : IsLenK vec len
      len≢0 : len ≢ 0#
  open Ray

  φ : Point → Ray → Frac
  φ d R = ι (crossℚ (vec R) d) / len R [ len≢0 R ]

  -- weight of the sector (A,B) for the gap d
  sectorWeight : Point → Ray → Ray → Frac
  sectorWeight d A B = φ d A ⊟ φ d B

  -- sum of the weights of consecutive sectors R₀R₁, R₁R₂, …
  chainSum : Point → Ray → Ray → List Ray → Frac
  chainSum d R S []         = sectorWeight d R S
  chainSum d R S (T ∷ rest) = sectorWeight d R S ⊞ chainSum d S T rest

  lastRay : Ray → List Ray → Ray
  lastRay S []         = S
  lastRay S (T ∷ rest) = lastRay T rest

  -- Refinement invariance in the sum form: the weights along a chain telescope.
  chain-telescope : ∀ d R S rest → chainSum d R S rest ≈ φ d R ⊟ φ d (lastRay S rest)
  chain-telescope d R S []         = ≈-refl {φ d R ⊟ φ d S}
  chain-telescope d R S (T ∷ rest) =
    ≈-trans {sectorWeight d R S ⊞ chainSum d S T rest} {sectorWeight d R S ⊞ (φ d S ⊟ φ d (lastRay T rest))}
            {φ d R ⊟ φ d (lastRay T rest)}
      (⊞-congʳ {sectorWeight d R S} {chainSum d S T rest} {φ d S ⊟ φ d (lastRay T rest)} (chain-telescope d S T rest))
      (⊟-telescope (φ d R) (φ d S) (φ d (lastRay T rest)))

  ------------------------------------------------------------------
  -- Wire: the endpoint values of φ_e at ±J e, and the half-circle weight

  ι-neg : ∀ x → ι (ℚ.- x) ≡ - ι x
  ι-neg x = trans (lem (ι x) (ι (ℚ.- x))) (trans (cong (_+ - ι x) (trans (sym (ι-+ x (ℚ.- x))) (trans (cong ι (QP.+-inverseʳ x)) ι-0))) (+-identityˡ (- ι x)))
    where lem : ∀ a b → b ≡ (a + b) + - a
          lem = λ a b → solve 2 (λ a b → b := ((a :+ b) :+ (:- a))) refl a b

  1≢0 : 1# ≢ 0#
  1≢0 h = 1≢0ℚ (ι-inj0 (trans ι-1 h))
    where 1≢0ℚ : ℚ.1ℚ ≢ ℚ.0ℚ
          1≢0ℚ ()

  -- the constant fraction a/1
  fr : Carrier → Frac
  fr a = a / 1# [ 1≢0 ]

  module Wire (e₁ e₂ : ℚ) (ℓ : Carrier) (lE : IsLenK (e₁ , e₂) ℓ) (ℓ≢0 : ℓ ≢ 0#) where
    e = e₁ , e₂

    -- J e = (−e₂ , e₁) and −J e = (e₂ , −e₁) have the length ℓ of e.
    lenJ : IsLenK (ℚ.- e₂ , e₁) ℓ
    lenJ = record { nonneg = nonneg lE ; square = trans (square lE) (cong ι (n e₁ e₂)) }
      where n : ∀ x y → x *ℚ x +ℚ y *ℚ y ≡ (ℚ.- y) *ℚ (ℚ.- y) +ℚ x *ℚ x
            n = solve-∀

    lenJ′ : IsLenK (e₂ , ℚ.- e₁) ℓ
    lenJ′ = record { nonneg = nonneg lE ; square = trans (square lE) (cong ι (n e₁ e₂)) }
      where n : ∀ x y → x *ℚ x +ℚ y *ℚ y ≡ y *ℚ y +ℚ (ℚ.- x) *ℚ (ℚ.- x)
            n = solve-∀

    rJ rJ′ : Ray
    rJ  = ray (ℚ.- e₂ , e₁) ℓ lenJ ℓ≢0
    rJ′ = ray (e₂ , ℚ.- e₁) ℓ lenJ′ ℓ≢0

    -- φ_e(J e) = −‖e‖ and φ_e(−J e) = +‖e‖.
    mul1 : ∀ a → a * 1# ≡ a
    mul1 = λ a → IsCommutativeRing.*-identityʳ isCommutativeRing a

    negl : ∀ a b → (- a) * b ≡ - (a * b)
    negl = λ a b → solve 2 (λ a b → ((:- a) :* b) := (:- (a :* b))) refl a b

    ιN≡ℓℓ : ι (norm² e) ≡ ℓ * ℓ
    ιN≡ℓℓ = sym (square lE)

    φ-J : φ e rJ ≈ fr (- ℓ)
    φ-J = trans (mul1 _) (trans (cong ι (c e₁ e₂)) (trans (ι-neg (norm² e))
            (trans (cong -_ ιN≡ℓℓ) (sym (negl ℓ ℓ)))))
      where c : ∀ x y → (ℚ.- y) *ℚ y -ℚ x *ℚ x ≡ ℚ.- (x *ℚ x +ℚ y *ℚ y)
            c = solve-∀

    φ-J′ : φ e rJ′ ≈ fr ℓ
    φ-J′ = trans (mul1 _) (trans (cong ι (c e₁ e₂)) ιN≡ℓℓ)
      where c : ∀ x y → y *ℚ y -ℚ (ℚ.- x) *ℚ x ≡ x *ℚ x +ℚ y *ℚ y
            c = solve-∀

    -- Any chain whose φ_e-values at the ends are +ℓ and −ℓ has total weight 2ℓ.
    half-wire : ∀ {R : Ray} {S rest} → φ e R ≈ fr ℓ → φ e (lastRay S rest) ≈ fr (- ℓ) →
      chainSum e R S rest ≈ fr (ℓ + ℓ)
    half-wire {R} {S} {rest} h₀ h₁ =
      ≈-trans {chainSum e R S rest} {φ e R ⊟ φ e (lastRay S rest)} {fr (ℓ + ℓ)}
        (chain-telescope e R S rest)
        (≈-trans {φ e R ⊟ φ e (lastRay S rest)} {fr ℓ ⊟ fr (- ℓ)} {fr (ℓ + ℓ)}
          (⊟-cong {φ e R} {fr ℓ} {φ e (lastRay S rest)} {fr (- ℓ)} h₀ h₁)
          (fin ℓ))
      where
      m1 : ∀ a → a * 1# ≡ a
      m1 = λ a → IsCommutativeRing.*-identityʳ isCommutativeRing a
      dd : ∀ a → a + - (- a) ≡ a + a
      dd = λ a → solve 1 (λ a → (a :+ (:- (:- a))) := (a :+ a)) refl a
      fin : ∀ a → (a * 1# + - ((- a) * 1#)) * 1# ≡ (a + a) * (1# * 1#)
      fin a = trans (m1 _) (trans (cong₂ (λ u v → u + - v) (m1 a) (m1 (- a)))
                (trans (dd a) (sym (trans (cong ((a + a) *_) (m1 1#)) (m1 (a + a))))))

------------------------------------------------------------------------
-- Prefix-cut terms of one sector
--
-- For sites p₀,…,pₘ₋₁ in the order of the sector and a rank function `rk` on
-- the prefix sets, the sector contributes the terms (rk {p₀…pⱼ} , w (pⱼ₊₁ − pⱼ))
-- for j = 0,…,m−2: the weight w d of the gap d times log₂ of the prefix-cut rank.
-- Only the rank function and the weight function are parameters, so the same
-- definition serves every coefficient carrier W (Frac, ℚ, …).

-- Terms of the cuts after the prefix `pre ++ [p]`.
cutTerms : ∀ {W : Set} → (List Point → ℕ) → (Point → W) → (Point → Point → Point) →
  List Point → List Point → LogSum W
cutTerms rk w sub pre []            = []
cutTerms rk w sub pre (p ∷ [])      = []
cutTerms rk w sub pre (p ∷ q ∷ ps)  =
  (rk (pre ++ p ∷ []) , w (sub q p)) ∷ cutTerms rk w sub (pre ++ p ∷ []) (q ∷ ps)

-- A wire has one cut.
cutTerms-two : ∀ {W : Set} (rk : List Point → ℕ) (w : Point → W) (sub : Point → Point → Point) p q →
  cutTerms rk w sub [] (p ∷ q ∷ []) ≡ (rk (p ∷ []) , w (sub q p)) ∷ []
cutTerms-two rk w sub p q = refl

-- Number of cuts of m sites.
length-cutTerms : ∀ {W : Set} (rk : List Point → ℕ) (w : Point → W) (sub : Point → Point → Point) pre ps →
  Data.List.Base.length (cutTerms rk w sub pre ps) ≡ Data.Nat.Base._∸_ (Data.List.Base.length ps) 1
length-cutTerms rk w sub pre []            = refl
length-cutTerms rk w sub pre (p ∷ [])      = refl
length-cutTerms rk w sub pre (p ∷ q ∷ ps)  = cong Data.Nat.Base.suc (length-cutTerms rk w sub (pre ++ p ∷ []) (q ∷ ps))
