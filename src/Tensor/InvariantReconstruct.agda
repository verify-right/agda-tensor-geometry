{-# OPTIONS --safe --without-K #-}
-- Reconstruction of SL_a(ℤ)-invariant tensors from their coefficients at the pivot words.
--
-- Let x be an integer tensor of order d = k·a over the letters 0, …, a−1. The invariant coefficient system is
--   e_ij x = 0 for all i ≠ j (`Tensor.PolytabloidInvariant.Killed`).
-- Given the list of all standard tableaux of shape a × k, let b_i be the standard polytabloids, ρ_i their pivot words and
-- cᵢ = Σₛ Linv(i, s) x(ρₛ) (`Arithmetic.SpechtStandardBasis`). The certificate is the finite list of equations
--   x(w) = Σᵢ cᵢ b_i(w) for all words w.
-- Results:
--   * `leading-standard`: the leading word of a nonzero solution of the system is ρ_t for a standard tableau t;
--   * `pivots-detect`: a solution that vanishes at every ρ_t is zero;
--   * `reconstruct`: every solution satisfies the certificate;
--   * `certified⇒invariant`: a tensor that satisfies the certificate is fixed by every integer matrix of determinant 1;
--   * `certify`: the certificate is decidable, hence so is each of the equivalent conditions
--     certificate, combination of polytabloids, fixed by SL_a(ℤ), fixed by the I + t·E_ij (i ≠ j), and killed by the e_ij
--     (i ≠ j).
-- Proof of `leading-standard`: by [e_ij, e_ji] = cnt_i − cnt_j every letter occurs equally often in a word of the support, and
-- `leading-prefix` with μ = 0 gives the lattice condition. `Arithmetic.LatticeWord` turns the word into a tableau.
-- `reconstruct` applies `pivots-detect` to x − Σᵢ cᵢ b_i, which vanishes at every pivot word.
--
-- Everything is over ℤ. The proof uses positivity of the inner product, and the passage from transvections to e_ij uses
-- infinitely many t; neither is available in characteristic p, for which nothing is claimed here.
-- The list of all standard tableaux is a parameter.
-- Reference: W. Fulton, Young Tableaux, §8.1; the statement for d = k·a is the multilinear first fundamental theorem for SL_a.
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Tensor.InvariantReconstruct where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; _<_)
open import Data.Fin.Properties using (_≟_; all?; <-irrefl; nonZeroIndex)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_]; _+_; _-_)
import Data.Integer.Properties as Z
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Base R.semiring using (I; delta-left)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; sum-replicate-zero)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Arithmetic.EnergyBinary using (sum-const-pos)
open import Tensor.WordBasis using (Word; Perm; wix; wenum; wenum-wix)
open import Tensor.SpechtColumns using (size)
open import Tensor.SLAction using (Tensor)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.InvariantWeight using (E; cnt; E-cong; E-lin; weight-balanced)
open import Tensor.InvariantLeadingWord using (HasWeight; leading-prefix; letter-I)
open import Tensor.PolytabloidInvariant
open import Arithmetic.LatticeWord using (letter; pre; Lattice; Balanced; tableau; rho-tableau)
open import Arithmetic.SpechtVector using (rect; rowword; rho)
open import Arithmetic.SpechtStandard using (StdTab; tab; _≈π_)
open import Arithmetic.SpechtLeading using (_<ˡ_; rank; <ˡ⇒rank<)
open import Arithmetic.SpechtStandardBasis using (InSpan; module Basis)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

------------------------------------------------------------------------
-- Letter counts

cnt-pre : ∀ {a d} (r : Fin a) (w : Word a d) → cnt r w ≡ + pre r w d
cnt-pre r [] = refl
cnt-pre r (c ∷ w) = cong₂ _+_ (sym (letter-I c r)) (cnt-pre r w)

-- The counts of all letters add up to the length.
cnt-total : ∀ {a d} (w : Word a d) → sum (λ r → cnt r w) ≡ + d
cnt-total {a} [] = sum-replicate-zero a
cnt-total {a} (c ∷ w) = trans (∑-distrib-+ (I c) (λ r → cnt r w))
  (cong₂ _+_ (trans (sum-cong-≋ {a} (λ r → sym (Z.*-identityʳ (I c r)))) (delta-left c (λ _ → + 1))) (cnt-total w))

size-rect : ∀ a k → size (rect a k) ≡ a ℕ.* k
size-rect a zero = sym (NP.*-zeroʳ a)
size-rect a (suc k) = trans (cong (a ℕ.+_) (size-rect a k)) (sym (NP.*-suc a k))

-- Equal counts in a word of length a·k are all k.
equal⇒balanced : ∀ {a k} (w : Word a (size (rect a k))) → (∀ i j → cnt i w ≡ cnt j w) → Balanced k w
equal⇒balanced {a} {k} w equal r = NP.*-cancelˡ-≡ n k a {{nonZeroIndex r}} (Z.+-injective total)
  where
  n : ℕ
  n = pre r w (size (rect a k))
  total : + (a ℕ.* n) ≡ + (a ℕ.* k)
  total = trans (sym (sum-const-pos a n)) (trans (sum-cong-≋ {a} (λ i → sym (trans (equal i r) (cnt-pre r w))))
    (trans (cnt-total w) (cong +_ (size-rect a k))))

------------------------------------------------------------------------
-- The leading word of a solution

killed⇒equal : ∀ {a d} {x : Tensor a d} → Killed x → ∀ w → ¬ x w ≡ + 0 → ∀ i j → cnt i w ≡ cnt j w
killed⇒equal {x = x} killed w nz i j with i ≟ j
... | yes refl = refl
... | no ne = weight-balanced i j x (killed i j ne) (killed j i (λ e → ne (sym e))) w nz

leading-lattice : ∀ {a d} {x : Tensor a d} → Killed x → ∀ w → ¬ x w ≡ + 0 → (∀ u → u <ˡ w → x u ≡ + 0) → Lattice w
leading-lattice {x = x} killed w nz least r r′ r<r′ n =
  Z.drop‿+≤+ (Z.0≤i-j⇒j≤i (subst (+ 0 ZB.≤_) (flip (+ pre r′ w n) (+ pre r w n))
    (leading-prefix r′ r r<r′ (+ 0) x (killed r′ r (λ e → <-irrefl (sym e) r<r′)) weight w nz least n)))
  where
  weight : HasWeight r′ r (+ 0) x
  weight q ne = Z.i≡j⇒i-j≡0 (killed⇒equal killed q ne r′ r)
  flip : ∀ p q → + 0 - (p - q) ≡ q - p
  flip = solve 2 (λ p q → con (+ 0) :+ :- (p :+ :- q) := q :+ :- p) refl

module _ {a k : ℕ} {x : Tensor a (size (rect a k))} (killed : Killed x) where

  leading-standard : ∀ w → ¬ x w ≡ + 0 → (∀ u → u <ˡ w → x u ≡ + 0) → Σ (StdTab a k) (λ t → rho a k (tab t) ≡ w)
  leading-standard w nz least = tableau a k w balanced lattice , rho-tableau a k w balanced lattice
    where
    balanced : Balanced k w
    balanced = equal⇒balanced {a} {k} w (killed⇒equal killed w nz)
    lattice : Lattice w
    lattice = leading-lattice killed w nz least

  -- A solution is determined by its coefficients at the words of standard tableaux.
  pivots-detect : (∀ (t : StdTab a k) → x (rho a k (tab t)) ≡ + 0) → ∀ w → x w ≡ + 0
  pivots-detect zero-at w = below (suc (rank w)) w (NP.n<1+n (rank w))
    where
    below : ∀ n w → rank w ℕ.< n → x w ≡ + 0
    below (suc n) w (ℕ.s≤s le) with x w Z.≟ + 0
    ... | yes z = z
    ... | no nz with leading-standard w nz (λ u u<w → below n u (NP.<-≤-trans (<ˡ⇒rank< u<w) le))
    ... | t , e = trans (cong x (sym e)) (zero-at t)

------------------------------------------------------------------------
-- ρ depends only on the entries

rho-cong : ∀ {a k} (s t : StdTab a k) → s ≈π t → rho a k (tab s) ≡ rho a k (tab t)
rho-cong {a} {k} s t e = tabulate-cong (λ b → cong (lookup (rowword a k)) (inverse b))
  where
  inverse : ∀ b → Perm.π⁻¹ (tab s) b ≡ Perm.π⁻¹ (tab t) b
  inverse b = trans (cong (Perm.π⁻¹ (tab s)) (sym (trans (e (Perm.π⁻¹ (tab t) b)) (Perm.ππ⁻¹ (tab t) b))))
    (Perm.π⁻¹π (tab s) (Perm.π⁻¹ (tab t) b))

-- A property of all words is decidable if it is decidable at each word.
all-words? : ∀ {a d} {P : Word a d → Set} → (∀ w → Dec (P w)) → Dec (∀ w → P w)
all-words? {d = d} {P} P? = map′ (λ h w → subst P (wenum-wix w) (h (wix w))) (λ h i → h (wenum d i)) (all? (λ i → P? (wenum d i)))

------------------------------------------------------------------------
-- Reconstruction and certificate

module Reconstruction (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete

  Certificate : Tensor a (size (rect a k)) → Set
  Certificate x = ∀ w → x w ≡ combination (coordinates x) w

  certify : ∀ x → Dec (Certificate x)
  certify x = all-words? (λ w → x w Z.≟ combination (coordinates x) w)

  certified⇒span : ∀ {x} → Certificate x → InSpan a k x
  certified⇒span {x} h = proj₁ (combination-in-span (coordinates x)) , λ w → trans (h w) (proj₂ (combination-in-span (coordinates x)) w)

  certified⇒invariant : ∀ {x} → Certificate x → ∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w
  certified⇒invariant h = span-fixed {k = k} (certified⇒span h)

  combination-killed : ∀ c → Killed (combination c)
  combination-killed c = fixed⇒killed (span⇒transvection-fixed {k = k} (combination-in-span c))

  reconstruct : ∀ {x} → Killed x → Certificate x
  reconstruct {x} killed w = trans (solve 2 (λ x y → x := (con -[1+ 0 ] :* y :+ x) :+ y) refl (x w) (combination (coordinates x) w))
    (trans (cong (_+ combination (coordinates x) w) (pivots-detect {a} {k} rest-killed at-pivot w)) (Z.+-identityˡ _))
    where
    rest : Tensor a (size (rect a k))
    rest q = -[1+ 0 ] ⊗ combination (coordinates x) q + x q
    rest-killed : Killed rest
    rest-killed i j ne q = trans (E-lin i j -[1+ 0 ] (combination (coordinates x)) x q)
      (cong₂ (λ p r → -[1+ 0 ] ⊗ p + r) (combination-killed (coordinates x) i j ne q) (killed i j ne q))
    cancel : ∀ {p r} → p ≡ r → -[1+ 0 ] ⊗ p + r ≡ + 0
    cancel {p} refl = trans (cong (_+ p) (Z.-1*i≡-i p)) (Z.+-inverseˡ p)
    at-pivot : ∀ t → rest (rho a k (tab t)) ≡ + 0
    at-pivot t = trans (cong rest (rho-cong t (List.lookup sorted (proj₁ (position t))) (proj₂ (position t))))
      (cancel (pivot-agreement x (proj₁ (position t))))

  -- The remaining implications between the equivalent conditions.
  invariant⇒certified : ∀ {x} → (∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w) → Certificate x
  invariant⇒certified fixed = reconstruct (fixed⇒killed (λ i j ne t → fixed _ (det-unip i j ne t)))

  transvection-fixed⇒certified : ∀ {x} → TransvectionFixed x → Certificate x
  transvection-fixed⇒certified fixed = reconstruct (fixed⇒killed fixed)

  -- Invariance under all of SL_a(ℤ) is decidable.
  invariant? : ∀ x → Dec (∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w)
  invariant? x = map′ certified⇒invariant invariant⇒certified (certify x)
