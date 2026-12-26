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
open import Data.Vec.Properties using (lookup∘tabulate)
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

------------------------------------------------------------------------
-- Independence over any commutative ring

module Independence {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#; 1#; _*_; _+_; *-cong; +-cong; zeroˡ; zeroʳ; *-identityʳ; +-identityˡ; +-identityʳ; reflexive; +-commutativeMonoid) renaming (refl to ≈refl; trans to ≈trans; sym to ≈sym)
  open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
  open import Data.Vec.Properties using (≡-dec)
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
        ... | no nz with ≡-dec _≟_ (rho a k (ts s)) (rho a k (ts i))
        ...   | yes eq = ⊥-elim (s≢i (inj s i eq))
        ...   | no ne = ≈trans (*-cong (IH lt s refl) ≈refl) (zeroˡ _)
          where lt = subst (rank (rho a k (ts s)) ℕ.<_) rk (<ˡ⇒rank< (S-Lex a k (ts s) (inc s) (rho a k (ts i)) nz ne))
