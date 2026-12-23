{-# OPTIONS --safe --without-K #-}
-- A radical tower containing the Euclidean lengths of finitely many rational
-- vectors.
--
-- Problem. The length of v ∈ ℚ² is √(v·v). No fixed finite tower
-- ℚ[√p₁]…[√pₖ] contains the length of every rational vector, since
-- (1,2), (2,3), (1,4), … need infinitely many independent radicands. For a
-- finite list vs, however, one tower suffices.
--
-- Construction (`finite-tower`). For v ∈ vs write v·v = a/b in lowest terms
-- (Arithmetic.RationalFraction). Then
--
--     ‖v‖ = (1/b) √(a b) = (1/b) ∏ √p      over the prime factors p of a b
--
-- (with multiplicity). The radicands are the distinct primes occurring in
-- some a b (Arithmetic.PrimeSet). They are admissible by
-- Arithmetic.PrimeRadicands, and Arithmetic.PrimeRoots supplies a
-- nonnegative √p in the tower for each of them. The zero vector has length 0.
-- The square root need not be taken of a squarefree number: the product of
-- the roots of the prime factors squares to a b whether or not a b is
-- squarefree.
--
-- The result for the tower K and embedding ι: for every v ∈ vs there is a ≥ 0
-- in K with a² = ι ‖v‖², i.e. `IsLenK v a` of Arithmetic.OrderedDomainLength.
-- The tower depends on vs; this is not a tower for all rational vectors.
module Arithmetic.FiniteLengthTower where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PrimeRadicands using (Distinct; good-primes; ℕ→ℚ-nonneg; ℕ→ℚ-pos)
open import Arithmetic.PrimeRoots using (Root; roots-of)
open import Arithmetic.PrimeSet using (Collected; collect)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-*)
open import Arithmetic.RadicalTowerOrder using (Good; Level; tower)
open import Arithmetic.RationalFraction using (Fraction; fraction)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as ℕ
open import Data.Nat.ListAction using (product)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Primality.Factorisation using (factorise; PrimeFactorisation)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_) renaming (_*_ to _*ℚ_; _+_ to _+ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
import Data.Rational.Tactic.RingSolver as QS
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

-- Prime factors with multiplicity; none for 0.
pf : ℕ → List ℕ
pf zero = []
pf n@(suc _) = PrimeFactorisation.factors (factorise n)

pf-prime : ∀ n → All Prime (pf n)
pf-prime zero = []
pf-prime n@(suc _) = PrimeFactorisation.factorsPrime (factorise n)

pf-product : ∀ n → n ≢ 0 → product (pf n) ≡ n
pf-product zero n0 = Data.Empty.⊥-elim (n0 refl)
  where import Data.Empty
pf-product n@(suc _) _ = sym (PrimeFactorisation.isFactorisation (factorise n))

------------------------------------------------------------------------
-- The length of one vector from the roots of its radicands

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; _*_; 0#; _≤_; mul⁺)
  open Lemmas K
  open Embedding E
  open Lengths K E using (IsLenK; mkLen)
  open S using (solve; _:*_; con; _:=_)

  -- v · v = a/b, a b ≠ 0 and a root of a b give a length of v.
  length-nonzero : ∀ v (F : Fraction (norm² v)) → Root K E (ℕ→ℚ (Fraction.num F *ℕ Fraction.den F)) →
    Σ Carrier (IsLenK v)
  length-nonzero v F (r , 0≤r , r² ) = ι c * r , mkLen nn sq
    where
    open Fraction F renaming (num to a; den to b)
    q = norm² v
    A B : ℚ
    A = ℕ→ℚ a
    B = ℕ→ℚ b
    b≢0′ : B ≢ 0ℚ
    b≢0′ e = proj₂ (ℕ→ℚ-pos den≢0) (sym e)
    instance _ = ℚ.≢-nonZero b≢0′
    c : ℚ
    c = 1/ B
    cB : c *ℚ B ≡ 1ℚ
    cB = Q.*-inverseˡ B
    module QL = Lemmas ℚ-domain
    c≡ : c ≡ (c *ℚ c) *ℚ B
    c≡ = trans (sym (Q.*-identityʳ c)) (trans (cong (c *ℚ_) (sym cB)) (lem c B))
      where lem : ∀ x y → x *ℚ (x *ℚ y) ≡ (x *ℚ x) *ℚ y
            lem = QS.solve-∀
    0≤c : 0ℚ ≤ℚ c
    0≤c = subst (0ℚ ≤ℚ_) (sym c≡) (OrderedDomain.mul⁺ ℚ-domain (QL.square≥0 c) (ℕ→ℚ-nonneg b))
    nn : 0# ≤ ι c * r
    nn = mul⁺ (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤c)) 0≤r
    arith : (c *ℚ c) *ℚ (A *ℚ B) ≡ q
    arith = trans (cong (λ z → (c *ℚ c) *ℚ (z *ℚ B)) (sym eq))
              (trans (lem c B q) (trans (cong (q *ℚ_) (cong₂ _*ℚ_ cB cB)) (Q.*-identityʳ q)))
      where lem : ∀ c B q → (c *ℚ c) *ℚ ((q *ℚ B) *ℚ B) ≡ q *ℚ ((c *ℚ B) *ℚ (c *ℚ B))
            lem = QS.solve-∀
    sq : (ι c * r) * (ι c * r) ≡ ι q
    sq = trans (solve 2 (λ x y → (x :* y) :* (x :* y) := (x :* x) :* (y :* y)) refl (ι c) r)
           (trans (cong₂ _*_ (sym (ι-* c c)) r²)
             (trans (cong (ι (c *ℚ c) *_) (cong ι (ℕ→ℚ-* a b)))
               (trans (sym (ι-* (c *ℚ c) (A *ℚ B))) (cong ι arith))))

  -- v · v = 0: the length is 0.
  length-zero : ∀ v → norm² v ≡ 0ℚ → Σ Carrier (IsLenK v)
  length-zero v e = 0# , mkLen (Lemmas.≤-refl K) (trans (solve 0 (con (+ 0) :* con (+ 0) := con (+ 0)) refl) (sym (trans (cong ι e) ι-0)))

  -- The length of v from the roots of the prime factors of a b, or from v·v = 0.
  length-of : ∀ v (F : Fraction (norm² v)) →
    (Fraction.num F *ℕ Fraction.den F ≢ 0 → Root K E (ℕ→ℚ (Fraction.num F *ℕ Fraction.den F))) →
    Σ Carrier (IsLenK v)
  length-of v F rt with Fraction.num F ℕ.≟ 0
  ... | no a0 = length-nonzero v F (rt (nonzero a0))
    where
    open Fraction F
    nonzero : num ≢ 0 → num *ℕ den ≢ 0
    nonzero a0 e with ℕ.m*n≡0⇒m≡0∨n≡0 num e
    ... | inj₁ x = a0 x
    ... | inj₂ y = den≢0 y
  ... | yes a0 = length-zero v (trans (sym (Q.*-identityʳ (norm² v)))
                                 (trans (cong (norm² v *ℚ_) (sym (Q.*-inverseʳ B)))
                                   (trans (lem (norm² v) B (1/ B))
                                     (trans (cong (_*ℚ 1/ B) (trans eq′ (cong ℕ→ℚ a0))) (Q.*-zeroˡ (1/ B))))))
    where
    open Fraction F
    B = ℕ→ℚ den
    b≢0′ : B ≢ 0ℚ
    b≢0′ e = proj₂ (ℕ→ℚ-pos den≢0) (sym e)
    instance _ = ℚ.≢-nonZero b≢0′
    eq′ = eq
    lem : ∀ x y z → x *ℚ (y *ℚ z) ≡ (x *ℚ y) *ℚ z
    lem = QS.solve-∀

------------------------------------------------------------------------
-- The tower for a list of vectors

norm²-nonneg : ∀ v → 0ℚ ≤ℚ norm² v
norm²-nonneg (x , y) = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (square-nonneg x) (square-nonneg y))

fraction-of : ∀ v → Fraction (norm² v)
fraction-of v = fraction (norm² v) (norm²-nonneg v)

-- a b for v · v = a/b.
radicand : Point → ℕ
radicand v = Fraction.num (fraction-of v) *ℕ Fraction.den (fraction-of v)

-- v has a length in the tower K(ps) of a good list of radicands.
HasLength : ∀ ps (G : Good ps) → Point → Set
HasLength ps G v = Σ (OrderedDomain.Carrier (Level.K (tower ps G)))
                     (Lengths.IsLenK (Level.K (tower ps G)) (Level.embedding (tower ps G)) v)

-- Radicands and lengths of all vectors of vs in the resulting tower.
record FiniteTower (vs : List Point) : Set₁ where
  field
    radicands : List ℕ
    good      : Good (map ℕ→ℚ radicands)
    lengths   : All (HasLength (map ℕ→ℚ radicands) good) vs

  level : Level (map ℕ→ℚ radicands)
  level = tower (map ℕ→ℚ radicands) good

needs : List Point → List (List ℕ)
needs vs = map (λ v → pf (radicand v)) vs

needs-prime : ∀ vs → All (All Prime) (needs vs)
needs-prime [] = []
needs-prime (v ∷ vs) = pf-prime (radicand v) ∷ needs-prime vs

module _ (qs : List ℕ) (G : Good (map ℕ→ℚ qs)) where
  private
    K = Level.K (tower (map ℕ→ℚ qs) G)
    E = Level.embedding (tower (map ℕ→ℚ qs) G)

  lengths-from : ∀ vs → All (λ v → All (_∈ qs) (pf (radicand v))) vs → All (HasLength (map ℕ→ℚ qs) G) vs
  lengths-from [] [] = []
  lengths-from (v ∷ vs) (cov ∷ covs) =
    length-of K E v (fraction-of v)
      (λ n≢0 → subst (λ n → Root K E (ℕ→ℚ n)) (pf-product (radicand v) n≢0) (roots-of qs G (pf (radicand v)) cov))
    ∷ lengths-from vs covs

-- Every finite list of rational vectors has lengths in one radical tower.
finite-tower : ∀ vs → FiniteTower vs
finite-tower vs = record
  { radicands = qs
  ; good = G
  ; lengths = lengths-from qs G vs (AllP.map⁻ (Collected.covers C)) }
  where
  C = collect (needs vs) (needs-prime vs)
  qs = Collected.primes C
  G = good-primes qs (proj₁ (Collected.good C)) (proj₂ (Collected.good C))
