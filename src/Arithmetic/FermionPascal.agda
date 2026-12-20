{-# OPTIONS --safe --without-K #-}
-- The integral fermion pairing on an energy downset has an explicit integral left inverse.
--
-- States of d fermions in modes 0, …, n − 1 are increasing words I = (i₁ < … < i_d)
-- (`Matrix.Compound.Word`). The energy of I is Σₐ (2iₐ + 1) (`energy`). The pairing is
--   pairing(I, J) = (−1)^(C(d,2) + Σ I) · det (C(iₐ + j_b, iₐ))ₐ,b          (`pairing`),
-- the coefficient of the fully contracted fermion fields. For an energy bound H the
-- labels are the states of energy ≤ H (`Label`), and Σ≤ H sums over them.
--
--   * `pascal-inverse`, `pascal-inverse′`: the lower Pascal matrix L(i,j) = C(i,j) and
--     L⁻¹(i,j) = (−1)^(i+j) C(i,j) are inverse. One side is the binomial inversion
--     Σ_k (−1)^(k−j) C(i,k) C(k,j) = [i = j] (`Probability.FactorialInversion.inversion`),
--     the other follows for square matrices (`LinearAlgebra.SquareInverse.left⇒right`).
--   * `binomial-gram`: C(i + j, i) = Σ_k C(i,k) C(j,k), so the symmetric Pascal matrix is
--     L·Lᵀ (Vandermonde, `Probability.Shells.vandermonde`).
--   * By Cauchy–Binet (`Matrix.Compound.minor-product`) the pairing is the signed Gram
--     kernel of the compound matrix C_d(L), and C_d(L⁻¹) is the inverse of C_d(L).
--     Both compounds vanish when the column state has larger energy
--     (`Arithmetic.CompoundTriangular.minor-lower`), so the inverse relations restrict
--     to every energy downset.
--   * `inverse`: for every n, d and H the kernel
--       pairing⁻¹ H (I, J) = Σ_{K, energy K ≤ H} C_d(L⁻¹)(K,I) C_d(L⁻¹)(K,J) · sign J
--     satisfies Σ_{M, energy M ≤ H} pairing⁻¹ H (I,M) · pairing (M,J) = δ(I,J) for all
--     labels I, J (`Arithmetic.CompoundTriangular.Downset.Gram.left-inverse`).
--
-- Every mode of a state of energy ≤ H is below H, so n = H covers all labels. Pairings of
-- states of different cardinality vanish, so the inverse on all nonempty labels is block
-- diagonal over d = 1, …, H.
--
-- Source: openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
--   lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean,
--   `pairing_left_inverse` (existence of an integral left inverse, via det = ±1).
--   This module is a constructive counterpart with an explicit inverse; the Lean
--   `Pascal.pascal_gram_entry`, `PascalBinet.pascal_gram_minor` and
--   `PascalTriangular.eq_or_weight_lt_of_pascalMinor_ne_zero` correspond to
--   `binomial-gram`, `gram-minor` and `pascal-lower-minor`.
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean
-- Reference: A. Edelman and G. Strang, Pascal matrices, Amer. Math. Monthly 111 (2004),
--   189–197, https://doi.org/10.1080/00029890.2004.11920065 (S = L·Lᵀ and the signed
--   inverse of L).
module Arithmetic.FermionPascal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Nat.Combinatorics using (nCk≡nC[n∸k])
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Vec.Base using (lookup)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

open import Probability.FixedWeight using (choose; choose≡C; choose-above; upto)
open import Probability.Shells using (vandermonde)
open import Probability.FactorialInversion using (alt; alt-square; T; exact; inversion)

private
  ℤR : CommutativeRing _ _
  ℤR = ZP.+-*-commutativeRing

open CommutativeRing ℤR using (semiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; _ᵀ; sum)
open import Matrix.Determinant ℤR using (det-cong)
open import Matrix.Determinant.Sign ℤR using (Increasing)
open import Matrix.Compound ℤR using (Word; Kernel; minor; minor-det; minor-product; minor-transpose;
  compound-identity; Σinc; Σinc-cong; δ)
open import LinearAlgebra.SquareInverse ℤR using (left⇒right)
open import Arithmetic.CompoundTriangular ℤR using (total; Lower; Monotone; minor-lower; module Downset)

------------------------------------------------------------------------
-- Finite sums over ℕ

private
  sumℕ : (ℕ → ℤ) → ℕ → ℤ
  sumℕ g zero = 0ℤ
  sumℕ g (suc k) = sumℕ g k ℤ.+ g k

  sumℕ-cong : ∀ {f g : ℕ → ℤ} → (∀ t → f t ≡ g t) → ∀ k → sumℕ f k ≡ sumℕ g k
  sumℕ-cong e zero = refl
  sumℕ-cong e (suc k) = cong₂ ℤ._+_ (sumℕ-cong e k) (e k)

  sumℕ-shift : ∀ g k → sumℕ g (suc k) ≡ g 0 ℤ.+ sumℕ (λ t → g (suc t)) k
  sumℕ-shift g zero = ZP.+-comm 0ℤ (g 0)
  sumℕ-shift g (suc k) = trans (cong (ℤ._+ g (suc k)) (sumℕ-shift g k)) (ZP.+-assoc (g 0) _ _)

  fin-sum : ∀ n (g : ℕ → ℤ) → sum {n} (λ k → g (toℕ k)) ≡ sumℕ g n
  fin-sum zero g = refl
  fin-sum (suc n) g = trans (cong (λ x → g 0 ℤ.+ x) (fin-sum n (λ t → g (suc t)))) (sym (sumℕ-shift g n))

  -- Leading zero terms shift the range.
  prefix-zero : ∀ g j r → (∀ t → t ℕ.< j → g t ≡ 0ℤ) → sumℕ g (j ℕ.+ r) ≡ sumℕ (λ t → g (j ℕ.+ t)) r
  prefix-zero g zero r _ = refl
  prefix-zero g (suc j) r z = trans (sumℕ-shift g (j ℕ.+ r))
    (trans (cong (ℤ._+ sumℕ (λ t → g (suc t)) (j ℕ.+ r)) (z 0 (ℕ.s≤s ℕ.z≤n)))
      (trans (ZP.+-identityˡ _) (prefix-zero (λ t → g (suc t)) j r (λ t lt → z (suc t) (ℕ.s≤s lt)))))

  -- Trailing zero terms can be dropped.
  suffix-zero : ∀ g m r → (∀ t → m ℕ.≤ t → g t ≡ 0ℤ) → sumℕ g (m ℕ.+ r) ≡ sumℕ g m
  suffix-zero g m zero _ = cong (sumℕ g) (NP.+-identityʳ m)
  suffix-zero g m (suc r) z = trans (cong (sumℕ g) (NP.+-suc m r))
    (trans (cong₂ ℤ._+_ (suffix-zero g m r z) (z (m ℕ.+ r) (NP.m≤m+n m r))) (ZP.+-identityʳ _))

  sumℕ-upto : ∀ f b → sumℕ (λ k → + f k) (suc b) ≡ + upto f b
  sumℕ-upto f zero = refl
  sumℕ-upto f (suc b) = trans (cong (ℤ._+ + f (suc b)) (sumℕ-upto f b)) (sym (ZP.pos-+ (upto f b) (f (suc b))))

  upto-cong : ∀ {f g : ℕ → ℕ} b → (∀ t → t ℕ.≤ b → f t ≡ g t) → upto f b ≡ upto g b
  upto-cong zero e = e 0 ℕ.z≤n
  upto-cong (suc b) e = cong₂ ℕ._+_ (upto-cong b (λ t le → e t (NP.m≤n⇒m≤1+n le))) (e (suc b) NP.≤-refl)

  -- A size n splits as j + (1 + r) around an index j < n.
  split : ∀ n j → j ℕ.< n → Σ ℕ (λ r → j ℕ.+ suc r ≡ n)
  split n j lt = n ℕ.∸ suc j , trans (NP.+-suc j (n ℕ.∸ suc j)) (NP.m+[n∸m]≡n lt)

------------------------------------------------------------------------
-- Signs

alt-+ : ∀ a b → alt (a ℕ.+ b) ≡ alt a ℤ.* alt b
alt-+ zero b = sym (ZP.*-identityˡ (alt b))
alt-+ (suc a) b = trans (cong -_ (alt-+ a b)) (ZP.neg-distribˡ-* (alt a) (alt b))

private
  alt-cancel : ∀ j t → alt (j ℕ.+ t ℕ.+ j) ≡ alt t
  alt-cancel j t = trans (alt-+ (j ℕ.+ t) j) (trans (cong (ℤ._* alt j) (alt-+ j t))
    (trans (swap (alt j) (alt t)) (trans (cong (alt t ℤ.*_) (alt-square j)) (ZP.*-identityʳ (alt t)))))
    where
    swap : ∀ a b → a ℤ.* b ℤ.* a ≡ b ℤ.* (a ℤ.* a)
    swap = solve-∀

------------------------------------------------------------------------
-- The Pascal matrix, its inverse and the symmetric Pascal matrix

pascal : ∀ {n} → Matrix n n
pascal i j = + choose (toℕ i) (toℕ j)

pascal⁻¹ : ∀ {n} → Matrix n n
pascal⁻¹ i j = alt (toℕ i ℕ.+ toℕ j) ℤ.* + choose (toℕ i) (toℕ j)

binomial : ∀ {n} → Matrix n n
binomial i j = + choose (toℕ i ℕ.+ toℕ j) (toℕ i)

pascal-lower : ∀ {n} → Lower (pascal {n})
pascal-lower i j lt = cong +_ (choose-above (toℕ i) (toℕ j) lt)

pascal⁻¹-lower : ∀ {n} → Lower (pascal⁻¹ {n})
pascal⁻¹-lower i j lt = trans (cong (λ c → alt (toℕ i ℕ.+ toℕ j) ℤ.* + c) (choose-above (toℕ i) (toℕ j) lt))
  (ZP.*-zeroʳ (alt (toℕ i ℕ.+ toℕ j)))

private
  exact-I : ∀ {n} (i j : Fin n) → exact (toℕ i) (toℕ j) ≡ I i j
  exact-I Fin.zero Fin.zero = refl
  exact-I Fin.zero (Fin.suc j) = refl
  exact-I (Fin.suc i) Fin.zero = refl
  exact-I (Fin.suc i) (Fin.suc j) = exact-I i j

  -- Summand of (L·L⁻¹)(i, j).
  G : ℕ → ℕ → ℕ → ℤ
  G i j k = + choose i k ℤ.* (alt (k ℕ.+ j) ℤ.* + choose k j)

  T-sum : ∀ N j r → T N j r ≡ sumℕ (λ t → alt t ℤ.* + (choose (j ℕ.+ t) j ℕ.* choose N (j ℕ.+ t))) (suc r)
  T-sum N j zero = sym (trans (ZP.+-identityˡ _) (ZP.*-identityˡ _))
  T-sum N j (suc r) = cong (ℤ._+ alt (suc r) ℤ.* + (choose (j ℕ.+ suc r) j ℕ.* choose N (j ℕ.+ suc r))) (T-sum N j r)

  inverse-entry : ∀ i j r → i ℕ.< j ℕ.+ suc r → sumℕ (G i j) (j ℕ.+ suc r) ≡ exact i j
  inverse-entry i j r lt =
    trans (prefix-zero (G i j) j (suc r) below)
      (trans (sumℕ-cong shifted (suc r))
        (trans (sym (T-sum i j r))
          (inversion i j r (NP.m≤n+o⇒m∸n≤o i j (NP.≤-pred (subst (i ℕ.<_) (NP.+-suc j r) lt))))))
    where
    below : ∀ t → t ℕ.< j → G i j t ≡ 0ℤ
    below t t<j = trans (cong (λ c → + choose i t ℤ.* (alt (t ℕ.+ j) ℤ.* + c)) (choose-above t j t<j))
      (trans (cong (+ choose i t ℤ.*_) (ZP.*-zeroʳ (alt (t ℕ.+ j)))) (ZP.*-zeroʳ (+ choose i t)))
    reorder : ∀ x s y → x ℤ.* (s ℤ.* y) ≡ s ℤ.* (y ℤ.* x)
    reorder = solve-∀
    shifted : ∀ t → G i j (j ℕ.+ t) ≡ alt t ℤ.* + (choose (j ℕ.+ t) j ℕ.* choose i (j ℕ.+ t))
    shifted t = trans (cong (λ s → + choose i (j ℕ.+ t) ℤ.* (s ℤ.* + choose (j ℕ.+ t) j)) (alt-cancel j t))
      (trans (reorder (+ choose i (j ℕ.+ t)) (alt t) (+ choose (j ℕ.+ t) j)) (cong (alt t ℤ.*_) (sym (ZP.pos-* (choose (j ℕ.+ t) j) (choose i (j ℕ.+ t))))))

pascal-inverse : ∀ {n} → pascal {n} · pascal⁻¹ ≋ I
pascal-inverse {n} i j with split n (toℕ j) (FP.toℕ<n j)
... | r , eq = trans (fin-sum n (G (toℕ i) (toℕ j)))
  (trans (cong (sumℕ (G (toℕ i) (toℕ j))) (sym eq))
    (trans (inverse-entry (toℕ i) (toℕ j) r (subst (toℕ i ℕ.<_) (sym eq) (FP.toℕ<n i))) (exact-I i j)))

pascal-inverse′ : ∀ {n} → pascal⁻¹ {n} · pascal ≋ I
pascal-inverse′ {n} = left⇒right pascal⁻¹ pascal pascal-inverse

private
  choose-reflect : ∀ i t → t ℕ.≤ i → choose i (i ℕ.∸ t) ≡ choose i t
  choose-reflect i t le = trans (choose≡C i (i ℕ.∸ t)) (trans (sym (nCk≡nC[n∸k] le)) (sym (choose≡C i t)))

  binomial-entry : ∀ i j r → sumℕ (λ k → + choose i k ℤ.* + choose j k) (suc i ℕ.+ r) ≡ + choose (i ℕ.+ j) i
  binomial-entry i j r =
    trans (suffix-zero _ (suc i) r (λ t lt → cong (ℤ._* + choose j t) (cong +_ (choose-above i t lt))))
      (trans (sumℕ-cong (λ k → sym (ZP.pos-* (choose i k) (choose j k))) (suc i))
        (trans (sumℕ-upto (λ k → choose i k ℕ.* choose j k) i)
          (cong +_ (trans (upto-cong i (λ t le → trans (NP.*-comm (choose i t) (choose j t))
                                                   (cong (choose j t ℕ.*_) (sym (choose-reflect i t le)))))
                     (trans (vandermonde j i i) (cong (λ m → choose m i) (NP.+-comm j i)))))))

binomial-gram : ∀ {n} → binomial {n} ≋ pascal · pascal ᵀ
binomial-gram {n} i j with split n (toℕ i) (FP.toℕ<n i)
... | r , eq = sym (trans (fin-sum n (λ k → + choose (toℕ i) k ℤ.* + choose (toℕ j) k))
  (trans (cong (sumℕ (λ k → + choose (toℕ i) k ℤ.* + choose (toℕ j) k)) (sym (trans (sym (NP.+-suc (toℕ i) r)) eq)))
    (binomial-entry (toℕ i) (toℕ j) r)))

------------------------------------------------------------------------
-- Energies, signs and the pairing on states

energy : ∀ {n d} → Word n d → ℕ
energy = total (λ k → 2 ℕ.* toℕ k ℕ.+ 1)

sign : ∀ {n d} → Word n d → ℤ
sign {d = d} K = alt (choose d 2 ℕ.+ total toℕ K)

pairing : ∀ {n d} → Kernel n n d
pairing I J = sign I ℤ.* minor binomial I J

private
  energy-monotone : ∀ {n} → Monotone {n} (λ k → 2 ℕ.* toℕ k ℕ.+ 1)
  energy-monotone i j le = NP.+-monoˡ-≤ 1 (NP.*-monoʳ-≤ 2 le)

  minor-cong : ∀ {n d} {A B : Matrix n n} → A ≋ B → (I J : Word n d) → minor A I J ≡ minor B I J
  minor-cong {A = A} {B} e I J = trans (minor-det A I J) (trans (det-cong (λ a b → e (lookup I a) (lookup J b))) (sym (minor-det B I J)))

module _ {n d : ℕ} where

  -- Compounds of L and L⁻¹ vanish when the column state has larger energy.
  pascal-lower-minor : (I K : Word n d) → Increasing 0 I → Increasing 0 K → energy I ℕ.< energy K →
    minor pascal I K ≡ 0ℤ
  pascal-lower-minor = minor-lower pascal pascal-lower _ energy-monotone

  pascal⁻¹-lower-minor : (I K : Word n d) → Increasing 0 I → Increasing 0 K → energy I ℕ.< energy K →
    minor pascal⁻¹ I K ≡ 0ℤ
  pascal⁻¹-lower-minor = minor-lower pascal⁻¹ pascal⁻¹-lower _ energy-monotone

  -- Cauchy–Binet: the binomial minor is the Gram pairing of Pascal minors.
  gram-minor : (I J : Word n d) → minor binomial I J ≡ Σinc (λ K → minor pascal I K ℤ.* minor pascal J K)
  gram-minor I J = trans (minor-cong binomial-gram I J) (trans (minor-product pascal (pascal ᵀ) I J)
    (Σinc-cong (λ K → cong (minor pascal I K ℤ.*_) (minor-transpose pascal J K))))

  private
    PU : ∀ (I J : Word n d) → Increasing 0 I → Increasing 0 J → Σinc (λ K → minor pascal I K ℤ.* minor pascal⁻¹ K J) ≡ δ I J
    PU I J incI incJ = trans (sym (minor-product pascal pascal⁻¹ I J))
      (trans (minor-cong pascal-inverse I J) (compound-identity I J incI incJ))

    UP : ∀ (I J : Word n d) → Increasing 0 I → Increasing 0 J → Σinc (λ K → minor pascal⁻¹ I K ℤ.* minor pascal K J) ≡ δ I J
    UP I J incI incJ = trans (sym (minor-product pascal⁻¹ pascal I J))
      (trans (minor-cong pascal-inverse′ I J) (compound-identity I J incI incJ))

    sign² : ∀ (K : Word n d) → sign K ℤ.* sign K ≡ 1ℤ
    sign² K = alt-square (choose d 2 ℕ.+ total toℕ K)

  module _ (H : ℕ) where
    private
      module D = Downset {n} {d} energy H
      module Gr = D.Gram (minor pascal) (minor pascal⁻¹) sign PU UP
        pascal-lower-minor pascal⁻¹-lower-minor sign²

    -- States of d fermions with energy ≤ H, and sums over them.
    Label : Word n d → Set
    Label = D.Label

    Σ≤ : (Word n d → ℤ) → ℤ
    Σ≤ = D.Σ≤

    pairing⁻¹ : Kernel n n d
    pairing⁻¹ = Gr.inverse

    left-inverse : ∀ I J → Label I → Label J → Σ≤ (λ M → pairing⁻¹ I M ℤ.* pairing M J) ≡ δ I J
    left-inverse I J labI labJ = trans
      (D.Σ≤-cong (λ M _ → cong (λ g → pairing⁻¹ I M ℤ.* (sign M ℤ.* g)) (gram-minor M J)))
      (Gr.left-inverse I J labI labJ)

inverse : ∀ {n d} H → Σ (Kernel n n d) (λ B → ∀ I J → Label H I → Label H J →
  Σ≤ H (λ M → B I M ℤ.* pairing M J) ≡ δ I J)
inverse H = pairing⁻¹ H , left-inverse H
