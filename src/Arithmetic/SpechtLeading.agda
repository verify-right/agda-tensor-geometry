{-# OPTIONS --safe --without-K #-}
-- The leading word of a polytabloid and independence of the polytabloids of column-increasing tableaux.
--
-- Rectangular tableaux with `a` rows and `k` columns; notation of `Arithmetic.SpechtVector`.
-- Words are compared lexicographically, first entry first (`_<ˡ_`).
--
-- Leading-word lemma (`S-Lex`). Let the entries of the tableau t increase down each column. If the
-- coefficient v_t(w) is nonzero and w ≠ ρ_t, then ρ_t <ˡ w. Together with v_t(ρ_t) = 1 (`v-pivot`) this says:
-- ρ_t is the lex-least word in the support of v_t, and it occurs with coefficient +1.
-- Proof. Let p be the first entry where w and ρ_t differ; p lies in the box (c, r). The entries above p in
-- its column are in rows r′ < r and are smaller than p, so w agrees with ρ_t there and carries the letter r′.
-- The letters of w in column c are distinct (`v-columns`), so w(p) ∉ {0, …, r−1}; and w(p) ≠ r = ρ_t(p).
-- Hence w(p) > r.
-- In the notation of the permutation description, w = ρ_t ∘ σ⁻¹ for σ in the column group C_t, and the lemma
-- says w_{σ·t} >_lex w_t for σ ≠ id.
--
-- Independence (`S-Ind`). Let t₁, …, t_m be column-increasing tableaux whose words ρ_{tᵢ} are pairwise
-- different, and let R be any commutative ring with a map ι : ℤ → R with ι 0 = 0, ι 1 = 1 (the canonical ring
-- map). If Σᵢ cᵢ ι(v_{tᵢ}(ρ_{tⱼ})) = 0 for every j, in particular if Σᵢ cᵢ v_{tᵢ} = 0, then all cᵢ = 0.
-- Proof: well-founded induction on the lex rank of ρ_{tⱼ}; in the j-th equation every term i ≠ j vanishes,
-- by `S-Lex` and the induction hypothesis, and the term j equals cⱼ.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here); the argument is the standard
-- leading-term argument for standard polytabloids, e.g. James, LNM 682, Theorem 8.4.
module Arithmetic.SpechtLeading where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.Nat.Induction using (<-rec)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; toℕ; _<_)
open import Data.Fin.Properties using (_≟_; <-cmp; <-irrefl; toℕ-combine; combine-monoˡ-<)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; ≡-dec)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)

open import Tensor.WordBasis using (Word; Perm; act; wix)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector

------------------------------------------------------------------------
-- Lexicographic order on words

infix 4 _<ˡ_

data _<ˡ_ {a} : ∀ {d} → Word a d → Word a d → Set where
  here  : ∀ {d} {x y : Fin a} {u v : Word a d} → x < y → (x ∷ u) <ˡ (y ∷ v)
  there : ∀ {d} {x : Fin a} {u v : Word a d} → u <ˡ v → (x ∷ u) <ˡ (x ∷ v)

-- The first position where two words differ decides.
lex-first : ∀ {a d} (u v : Word a d) (p : Fin d) → (∀ q → q < p → lookup u q ≡ lookup v q) →
  lookup u p < lookup v p → u <ˡ v
lex-first (x ∷ u) (y ∷ v) zero below lt = here lt
lex-first (x ∷ u) (y ∷ v) (suc p) below lt with below zero (ℕ.s≤s ℕ.z≤n)
... | refl = there (lex-first u v p (λ q q<p → below (suc q) (ℕ.s≤s q<p)) lt)

first-diff : ∀ {a d} (u v : Word a d) → ¬ u ≡ v →
  Σ (Fin d) (λ p → (∀ q → q < p → lookup u q ≡ lookup v q) × ¬ lookup u p ≡ lookup v p)
first-diff [] [] ne = ⊥-elim (ne refl)
first-diff (x ∷ u) (y ∷ v) ne with x ≟ y
... | no x≢y = zero , (λ q ()) , x≢y
... | yes refl with first-diff u v (λ e → ne (cong (x ∷_) e))
...   | p , below , d = suc p , go below , d
  where
  go : (∀ q → q < p → lookup u q ≡ lookup v q) → ∀ q → q < suc p → lookup (x ∷ u) q ≡ lookup (x ∷ v) q
  go below zero _ = refl
  go below (suc q) (ℕ.s≤s q<p) = below q q<p

-- The lex rank: the position of the word among all a^d words.
rank : ∀ {a d} → Word a d → ℕ
rank w = toℕ (wix w)

<ˡ⇒rank< : ∀ {a d} {u v : Word a d} → u <ˡ v → rank u ℕ.< rank v
<ˡ⇒rank< {u = x ∷ u} {y ∷ v} (here x<y) = combine-monoˡ-< (wix u) (wix v) x<y
<ˡ⇒rank< {u = x ∷ u} {x ∷ v} (there l) =
  subst₂ ℕ._<_ (sym (toℕ-combine x (wix u))) (sym (toℕ-combine x (wix v))) (NP.+-monoʳ-< _ (<ˡ⇒rank< l))

------------------------------------------------------------------------
-- The leading-word lemma

module _ (a k : ℕ) (t : Perm (size (rect a k))) (inc : ColumnIncreasing a k t) where
  open Perm t

  private
    lookup-rho : ∀ e → lookup (rho a k t) e ≡ lookup (rowword a k) (π⁻¹ e)
    lookup-rho e = lookup∘tabulate (λ i → lookup (rowword a k) (π⁻¹ i)) e

    rho-at : ∀ {p} (c : Fin k) (r : Fin a) → box c r ≡ π⁻¹ p → lookup (rho a k t) p ≡ r
    rho-at {p} c r eq = trans (lookup-rho p) (trans (cong (lookup (rowword a k)) (sym eq)) (lookup-rowword c r))

  S-Lex : ∀ w → ¬ v a k t w ≡ + 0 → ¬ rho a k t ≡ w → rho a k t <ˡ w
  S-Lex w nz ne with first-diff (rho a k t) w ne
  ... | p , below , neq with box-surjective {a} k (π⁻¹ p)
  ...   | c , r , eq = lex-first (rho a k t) w p below (step c r eq below neq)
    where
    step : ∀ (c : Fin k) (r : Fin a) → box c r ≡ π⁻¹ p → (∀ q → q < p → lookup (rho a k t) q ≡ lookup w q) →
      ¬ lookup (rho a k t) p ≡ lookup w p → lookup (rho a k t) p < lookup w p
    step c r eq below neq with <-cmp r (lookup w p)
    ... | tri< r<wp _ _ = subst (_< lookup w p) (sym ρp) r<wp
      where ρp = rho-at c r eq
    ... | tri≈ _ r≡wp _ = ⊥-elim (neq (trans (rho-at c r eq) r≡wp))
    ... | tri> _ _ wp<r = ⊥-elim (<-irrefl (sym r≡r′) wp<r)
      where
      r′ = lookup w p
      pe : π (box c r) ≡ p
      pe = trans (cong π eq) (ππ⁻¹ p)
      e′<p : π (box c r′) < p
      e′<p = subst (π (box c r′) <_) pe (inc c r′ r wp<r)
      ρe′ : lookup (rho a k t) (π (box c r′)) ≡ r′
      ρe′ = trans (lookup-rho _) (trans (cong (lookup (rowword a k)) (π⁻¹π (box c r′))) (lookup-rowword c r′))
      we′ : lookup w (π (box c r′)) ≡ r′
      we′ = trans (sym (below _ e′<p)) ρe′
      r≡r′ : r ≡ r′
      r≡r′ = v-columns a k t w nz c r r′ (trans (cong (lookup w) pe) (sym we′))

-- The support of v_t starts at ρ_t: v_t(w) ≠ 0 ⇒ ρ_t ≤ w.
lex-le : ∀ a k (t : Perm (size (rect a k))) → ColumnIncreasing a k t → ∀ w → ¬ v a k t w ≡ + 0 →
  rho a k t ≡ w ⊎ rho a k t <ˡ w
lex-le a k t inc w nz with ≡-dec _≟_ (rho a k t) w
... | yes eq = inj₁ eq
... | no ne = inj₂ (S-Lex a k t inc w nz ne)

------------------------------------------------------------------------
-- Independence over any commutative ring

module Independence {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#; 1#; _*_; _+_; *-cong; +-cong; zeroˡ; zeroʳ; *-identityʳ; +-identityˡ; +-identityʳ; reflexive; +-commutativeMonoid) renaming (refl to ≈refl; trans to ≈trans; sym to ≈sym)
  open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
  open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

  sum-zero : ∀ {m} (f : Fin m → Carrier) → (∀ j → f j ≈ 0#) → sum f ≈ 0#
  sum-zero {zero} f e = ≈refl
  sum-zero {suc m} f e = ≈trans (+-cong (e zero) (sum-zero (λ j → f (suc j)) (λ j → e (suc j)))) (+-identityˡ 0#)

  -- A sum with at most one possibly nonzero term.
  sum-single : ∀ {m} (f : Fin m → Carrier) (i : Fin m) → (∀ j → ¬ j ≡ i → f j ≈ 0#) → sum f ≈ f i
  sum-single {suc m} f zero e = ≈trans (+-cong ≈refl (sum-zero (λ j → f (suc j)) (λ j → e (suc j) (λ ())))) (+-identityʳ _)
  sum-single {suc m} f (suc i) e =
    ≈trans (+-cong (e zero (λ ())) (sum-single (λ j → f (suc j)) i (λ j ne → e (suc j) (λ { refl → ne refl }))))
          (+-identityˡ _)

  module _ (ι : ℤ → Carrier) (ι0 : ι (+ 0) ≈ 0#) (ι1 : ι (+ 1) ≈ 1#) where
    -- S-Ind. The hypothesis is only that the pivot coordinates ρ_{tⱼ} of Σᵢ cᵢ v_{tᵢ} vanish.
    S-Ind : ∀ a k m (ts : Fin m → Perm (size (rect a k))) → (∀ i → ColumnIncreasing a k (ts i)) →
      (∀ i j → rho a k (ts i) ≡ rho a k (ts j) → i ≡ j) →
      (cs : Fin m → Carrier) →
      (∀ j → sum (λ i → cs i * ι (v a k (ts i) (rho a k (ts j)))) ≈ 0#) →
      ∀ i → cs i ≈ 0#
    S-Ind a k m ts inc inj cs eqs i = <-rec P step (rank (rho a k (ts i))) i refl
      where
      P : ℕ → Set ℓ
      P N = ∀ i → rank (rho a k (ts i)) ≡ N → cs i ≈ 0#
      step : ∀ N → (∀ {N′} → N′ ℕ.< N → P N′) → P N
      step N IH i rk = begin
        cs i                                          ≈⟨ ≈sym (*-identityʳ _) ⟩
        cs i * 1#                                     ≈⟨ *-cong ≈refl (≈sym ι1) ⟩
        cs i * ι (+ 1)                                ≈⟨ *-cong ≈refl (reflexive (cong ι (sym (v-pivot a k (ts i))))) ⟩
        cs i * ι (v a k (ts i) (rho a k (ts i)))      ≈⟨ ≈sym (sum-single _ i term-zero) ⟩
        sum (λ s → cs s * ι (v a k (ts s) (rho a k (ts i)))) ≈⟨ eqs i ⟩
        0#                                            ∎
        where
        term-zero : ∀ s → ¬ s ≡ i → cs s * ι (v a k (ts s) (rho a k (ts i))) ≈ 0#
        term-zero s s≢i with v a k (ts s) (rho a k (ts i)) Z.≟ + 0
        ... | yes z = ≈trans (*-cong ≈refl (≈trans (reflexive (cong ι z)) ι0)) (zeroʳ _)
        ... | no nz with lex-le a k (ts s) (inc s) (rho a k (ts i)) nz
        ...   | inj₁ eq = ⊥-elim (s≢i (inj s i eq))
        ...   | inj₂ l = ≈trans (*-cong (IH lt s refl) ≈refl) (zeroˡ _)
          where lt = subst (rank (rho a k (ts s)) ℕ.<_) rk (<ˡ⇒rank< l)

------------------------------------------------------------------------
-- The pivot matrix, its integral left inverse, and coefficient reconstruction
--
-- Let t₀, …, t_{m−1} be column-increasing tableaux listed so that the words ρ_{tᵢ} increase strictly
-- in the lex order (`Sorted`). The pivot matrix has the entries
--     P(s, u) = v_{t_u}(ρ_{t_s})      (coefficient of the word of t_s in the polytabloid of t_u).
-- By `S-Lex`, P(s, u) = 0 unless u ≤ s, and P(u, u) = 1: P is unit lower triangular, so det P = 1.
-- With X = Pᵀ the adjugate identity X·adj X = det X · I (`Matrix.Adjugate`) gives the integral matrix
-- `Linv t s = adj X (s, t)` with Linv · P = I (`left-inverse`). Hence a tensor x = Σᵤ cᵤ v_{t_u}, which is
-- only known through its pivot coordinates x(ρ_{t_s}), is recovered by
--     cᵥ = Σ_s Linv(v, s) · x(ρ_{t_s})       (`reconstruct`).
-- Sorting a list of tableaux by ρ is no loss of generality: the lex order is total and `S-Lex` makes
-- the words ρ_{tᵢ} pairwise different once the sorted list is injective in ρ.

Sorted : ∀ a k m → (Fin m → Perm (size (rect a k))) → Set
Sorted a k m ts = ∀ (i j : Fin m) → i < j → rho a k (ts i) <ˡ rho a k (ts j)

module PivotMatrix (a k m : ℕ) (ts : Fin m → Perm (size (rect a k)))
  (inc : ∀ i → ColumnIncreasing a k (ts i)) (srt : Sorted a k m ts) where

  open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
    using (Matrix; _·_; I; _≋_; ·-assoc; ·-cong; ·-identityʳ; sum; sum-cong-≋)
  open import Matrix.IdentityBlocks (CommutativeRing.semiring Z.+-*-commutativeRing) using (I-same; I-off)
  open import Matrix.Determinant Z.+-*-commutativeRing using (det)
  open import Matrix.Adjugate Z.+-*-commutativeRing using (adj; adjugate-diagonal; adjugate-off)
  open import Matrix.Determinant.Triangular Z.+-*-commutativeRing using (unitriangular)

  -- P(s, u) = v_{t_u}(ρ_{t_s}).
  P : Matrix m m
  P s u = v a k (ts u) (rho a k (ts s))

  X : Matrix m m
  X u s = P s u

  private
    ρ : Fin m → Word a (size (rect a k))
    ρ i = rho a k (ts i)

    <ˡ-asym : ∀ {u w : Word a (size (rect a k))} → u <ˡ w → w <ˡ u → ⊥
    <ˡ-asym l l′ = NP.<-asym (<ˡ⇒rank< l) (<ˡ⇒rank< l′)

  -- P(s, u) = 0 for s < u.
  P-upper : ∀ s u → s < u → P s u ≡ + 0
  P-upper s u s<u with v a k (ts u) (ρ s) Z.≟ + 0
  ... | yes z = z
  ... | no nz with lex-le a k (ts u) (inc u) (ρ s) nz
  ...   | inj₁ eq = ⊥-elim (NP.<-irrefl (cong rank (sym eq)) (<ˡ⇒rank< (srt s u s<u)))
  ...   | inj₂ l = ⊥-elim (<ˡ-asym l (srt s u s<u))

  P-diag : ∀ i → P i i ≡ + 1
  P-diag i = v-pivot a k (ts i)

  det-X : det X ≡ + 1
  det-X = unitriangular X (λ i j j<i → P-upper j i j<i) P-diag

  X·adj : ∀ u t → (X · adj X) u t ≡ I u t
  X·adj u t with u ≟ t
  ... | yes refl = trans (adjugate-diagonal X u) (trans det-X (sym (I-same u)))
  ... | no ne = trans (adjugate-off X u t ne) (sym (I-off u t ne))

  -- The integral left inverse of the pivot matrix.
  Linv : Matrix m m
  Linv t s = adj X s t

  I-sym : ∀ (t u : Fin m) → I t u ≡ I u t
  I-sym t u with t ≟ u
  ... | yes refl = refl
  ... | no ne = trans (I-off t u ne) (sym (I-off u t (λ e → ne (sym e))))

  left-inverse : ∀ (t u : Fin m) → sum (λ s → Linv t s ZB.* P s u) ≡ I t u
  left-inverse t u = trans (sum-cong-≋ {m} (λ s → Z.*-comm (adj X s t) (P s u))) (trans (X·adj u t) (I-sym u t))

  -- Coefficient reconstruction from pivot coordinates.
  reconstruct : (cs : Fin m → ℤ) (x : Word a (size (rect a k)) → ℤ) →
    (∀ s → x (ρ s) ≡ sum (λ u → cs u ZB.* v a k (ts u) (ρ s))) →
    ∀ t → cs t ≡ sum (λ s → Linv t s ZB.* x (ρ s))
  reconstruct cs x hx t =
    trans (sym (·-identityʳ C zero t))
    (trans (·-cong {A = C} {A′ = C} (λ _ _ → refl) (λ u t′ → sym (X·adj u t′)) zero t)
    (trans (sym (·-assoc C X (adj X) zero t))
           (sum-cong-≋ {m} (λ s → trans (cong (ZB._* adj X s t) (sym (hx s))) (Z.*-comm (x (ρ s)) (adj X s t))))))
    where
    C : Matrix 1 m
    C _ u = cs u
