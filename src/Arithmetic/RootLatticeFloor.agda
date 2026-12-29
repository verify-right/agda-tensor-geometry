{-# OPTIONS --safe --without-K #-}
-- Squared covolume floor for lattices in the root lattice A_{r−1}.
--
-- Let W be a c×r integer matrix whose rows lie in A_{r−1} = {x ∈ ℤʳ : Σ xᵢ = 0}, and suppose some c×c minor of W is
-- nonzero. Then the Gram determinant of the rows satisfies
--   det (W Wᵀ) ≥ c + 1                                             (`covolume-floor`).
-- Proof. Fix a nonzero minor on the column word w₀. By `Arithmetic.ColumnReplacement` each position j of w₀ has a
-- replacement column kⱼ, not a column of w₀, with a nonzero minor on w₀[j→kⱼ]. The c+1 words w₀, w₀[j→kⱼ] have
-- pairwise different sets of letters: the letter (w₀)ⱼ occurs in w₀ and in w₀[l→kₗ] for l ≠ j, but not in w₀[j→kⱼ].
-- Their sorted versions (`Arithmetic.SortMembership`) are increasing with nonzero minors, still pairwise distinct. By
-- Cauchy–Binet (`Arithmetic.MinorGram.gram-expansion`) det (W Wᵀ) is the sum of the squares of the minors on the
-- increasing words, and a sum of nonnegative terms dominates its sum over c+1 distinct words
-- (`Arithmetic.BoxInjectiveBound`); each of these squares is at least 1.
-- Example: two disjoint differences in ℤ⁴ give c = 2 and Gram determinant 4 ≥ 3; the coordinate A₂ gives 3.
-- Reference: reduces to the Cauchy–Binet formula, Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2. Arithmetic
-- statement over ℤ.
-- Equality case (`covolume-equality`): if det (W Wᵀ) = c+1, the c+1 selected minors are all ±1
-- (`Arithmetic.UnitSumRigidity`).
module Arithmetic.RootLatticeFloor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; <-cmp; any?)
open import Data.Vec.Properties using (≡-dec)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum; sum-cong-≋)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _ᵀ; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; D; D-alternating; box)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (sort; sort-alternating; sort-classify; Increasing; increasing?; ε)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (increasing-weight)
open import Algebra.Alternating Z.+-*-commutativeRing using (alt-map; adjacent-zero)
open import Matrix.Adjugate Z.+-*-commutativeRing using (repeated-rows)
open import Arithmetic.IntegerRational using (square-nonneg)
open import Arithmetic.MinorGram using (gram-expansion; dK; rows-link; box-nn)
open import Arithmetic.ColumnReplacement
open import Arithmetic.SortMembership
open import Arithmetic.BoxInjectiveBound using (box-injective)
open import Relation.Nullary.Decidable using (Dec)
open import Arithmetic.UnitSumRigidity using (sum-lower; sum-all-one; square-one)

private variable c r : ℕ

-- A nonzero integer has square at least 1.
nonzero-square : ∀ x → x ≢ + 0 → + 1 ℤ.≤ x ℤ.* x
nonzero-square (+ zero) ne = ⊥-elim (ne refl)
nonzero-square (+ suc n) ne = ℤ.+≤+ (ℕ.s≤s ℕ.z≤n)
nonzero-square -[1+ n ] ne = ℤ.+≤+ (ℕ.s≤s ℕ.z≤n)

iw-increasing : ∀ {d} {n} (K : Vec (Fin n) d) → Increasing 0 K → increasing-weight K ≡ + 1
iw-increasing K inc with increasing? 0 K
... | yes _ = refl
... | no ¬inc = ⊥-elim (¬inc inc)

module _ (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) where

  alt : _
  alt = alt-map (cols W) (D-alternating c)

  -- Sorting keeps a nonzero minor nonzero and makes the word increasing.
  good-sort : ∀ w → Δ W w ≢ + 0 → Increasing 0 (sort w) × Δ W (sort w) ≢ + 0
  good-sort w nz with sort-classify w
  ... | inj₁ inc = inc , λ z → nz (trans (sort-alternating alt w) (trans (cong (ε w ℤ.*_) z) (Z.*-zeroʳ (ε w))))
  ... | inj₂ adj = ⊥-elim (nz (trans (sort-alternating alt w) (trans (cong (ε w ℤ.*_) (adjacent-zero alt adj)) (Z.*-zeroʳ (ε w)))))

  -- A nonzero minor has distinct columns.
  distinct-letters : ∀ w → Δ W w ≢ + 0 → ∀ {a b} → a ≢ b → lookup w a ≢ lookup w b
  distinct-letters w nz {a} {b} ne e with <-cmp a b
  ... | tri< lt _ _ = nz (repeated-rows (cols W) w lt e)
  ... | tri≈ _ eq _ = ne eq
  ... | tri> _ _ gt = nz (repeated-rows (cols W) w gt (sym e))

iw-cases : ∀ {d} {n} (K : Vec (Fin n) d) → (Increasing 0 K × increasing-weight K ≡ + 1) ⊎ increasing-weight K ≡ + 0
iw-cases K with increasing? 0 K
... | yes inc = inj₁ (inc , refl)
... | no _ = inj₂ refl

module _ (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) (w₀ : Vec (Fin r) c) (nz : Δ W w₀ ≢ + 0) where

  rep = replacement-exists W rowsum w₀
  k : Fin c → Fin r
  k j = proj₁ (rep j nz)
  k≢ : ∀ j → k j ≢ lookup w₀ j
  k≢ j = proj₁ (proj₂ (rep j nz))
  nzu : ∀ j → Δ W (upd w₀ j (k j)) ≢ + 0
  nzu j = proj₂ (proj₂ (rep j nz))
  u : Fin c → Vec (Fin r) c
  u j = upd w₀ j (k j)
  x : Fin c → Fin r
  x j = lookup w₀ j

  k-fresh : ∀ j l → k j ≢ lookup w₀ l
  k-fresh j l with l ≟ j
  ... | yes refl = k≢ l
  ... | no ne = λ e → nzu j (trans (cong (λ y → Δ W (upd w₀ j y)) e) (replacement-repeat W w₀ j l ne))

  ¬has-u : ∀ j → ¬ Has (x j) (u j)
  ¬has-u j (i , e) with i ≟ j
  ... | yes refl = k≢ i (trans (sym (lookup-upd-≡ w₀ i (k i))) e)
  ... | no ne = distinct-letters W rowsum w₀ nz ne (trans (sym (lookup-upd-≢ w₀ (k j) ne)) e)

  has-u : ∀ {j l} → j ≢ l → Has (x j) (u l)
  has-u {j} {l} ne = j , lookup-upd-≢ w₀ (k l) ne

  g : Fin (suc c) → Vec (Fin r) c
  g zero = sort w₀
  g (suc j) = sort (u j)

  g-has : ∀ j → Has (x j) (sort w₀)
  g-has j = sort-has⇐ w₀ (j , refl)

  g-inj : ∀ {a b} → g a ≡ g b → a ≡ b
  g-inj {zero} {zero} _ = refl
  g-inj {zero} {suc j} e = ⊥-elim (¬has-u j (sort-has⇒ (u j) (subst (Has (x j)) e (g-has j))))
  g-inj {suc j} {zero} e = ⊥-elim (¬has-u j (sort-has⇒ (u j) (subst (Has (x j)) (sym e) (g-has j))))
  g-inj {suc j} {suc l} e with j ≟ l
  ... | yes refl = refl
  ... | no ne = ⊥-elim (¬has-u j (sort-has⇒ (u j) (subst (Has (x j)) (sym e) (sort-has⇐ (u l) (has-u ne)))))

  g-good : ∀ i → Increasing 0 (g i) × Δ W (g i) ≢ + 0
  g-good zero = good-sort W rowsum w₀ nz
  g-good (suc j) = good-sort W rowsum (u j) (nzu j)

  F : Vec (Fin r) c → ℤ
  F K = increasing-weight K ℤ.* (dK W K ℤ.* dK W K)

  dK≡Δ : ∀ K → dK W K ≡ Δ W K
  dK≡Δ K = sym (rows-link (W ᵀ) K)

  F-nn : ∀ K → + 0 ℤ.≤ F K
  F-nn K with iw-cases K
  ... | inj₁ (_ , e) = subst (+ 0 ℤ.≤_) (sym (trans (cong (ℤ._* (dK W K ℤ.* dK W K)) e) (Z.*-identityˡ _))) (square-nonneg (dK W K))
  ... | inj₂ e = subst (+ 0 ℤ.≤_) (sym (trans (cong (ℤ._* (dK W K ℤ.* dK W K)) e) (Z.*-zeroˡ (dK W K ℤ.* dK W K)))) (Z.≤-refl {+ 0})

  private
    bound : ∀ i → + 1 ℤ.≤ F (g i)
    bound i = subst (+ 1 ℤ.≤_) (sym (trans (cong (ℤ._* (dK W (g i) ℤ.* dK W (g i))) (iw-increasing (g i) (proj₁ (g-good i))) ) (Z.*-identityˡ _)))
      (nonzero-square (dK W (g i)) (λ z → proj₂ (g-good i) (trans (sym (dK≡Δ (g i))) z)))

  covolume-floor : + suc c ℤ.≤ det (W · (W ᵀ))
  covolume-floor = subst (+ suc c ℤ.≤_) (sym (gram-expansion W))
    (Z.≤-trans (sum-lower (λ i → F (g i)) bound) (box-injective g g-inj F F-nn))

  -- Equality case: the c+1 distinct increasing words with nonzero minors all have minor ±1; the first is sort w₀.
  covolume-equality : det (W · (W ᵀ)) ≡ + suc c →
    ∃ λ (h : Fin (suc c) → Vec (Fin r) c) → (∀ {a b} → h a ≡ h b → a ≡ b) × h zero ≡ sort w₀ ×
      (∀ i → Increasing 0 (h i) × (Δ W (h i) ≡ + 1 ⊎ Δ W (h i) ≡ -[1+ 0 ]))
  covolume-equality e = g , g-inj , refl , λ i → proj₁ (g-good i) , minor-unit i
    where
    sum≡ : sum (λ i → F (g i)) ≡ + suc c
    sum≡ = Z.≤-antisym
      (subst (sum (λ i → F (g i)) ℤ.≤_) (trans (sym (gram-expansion W)) e) (box-injective g g-inj F F-nn))
      (sum-lower (λ i → F (g i)) bound)
    F≡1 : ∀ i → F (g i) ≡ + 1
    F≡1 = sum-all-one (λ i → F (g i)) bound sum≡
    minor-unit : ∀ i → Δ W (g i) ≡ + 1 ⊎ Δ W (g i) ≡ -[1+ 0 ]
    minor-unit i = subst (λ y → y ≡ + 1 ⊎ y ≡ -[1+ 0 ]) (dK≡Δ (g i))
      (square-one (dK W (g i)) (trans (sym (Z.*-identityˡ _))
        (trans (cong (ℤ._* (dK W (g i) ℤ.* dK W (g i))) (sym (iw-increasing (g i) (proj₁ (g-good i))))) (F≡1 i))))

  -- Equality case: every increasing word with a nonzero minor is one of the c+1 words g i.
  image-closure : det (W · (W ᵀ)) ≡ + suc c → ∀ K → Δ W K ≢ + 0 → ∃ λ i → g i ≡ sort K
  image-closure e K nzK with any? (λ i → ≡-dec _≟_ (g i) (sort K))
  ... | yes p = p
  ... | no ¬p = ⊥-elim (ℕP.1+n≰n (Z.drop‿+≤+ total))
    where
    gK : Vec (Fin r) c
    gK = sort K
    gK-good : Increasing 0 gK × Δ W gK ≢ + 0
    gK-good = good-sort W rowsum K nzK
    g⁺ : Fin (suc (suc c)) → Vec (Fin r) c
    g⁺ zero = gK
    g⁺ (suc i) = g i
    g⁺-inj : ∀ {a b} → g⁺ a ≡ g⁺ b → a ≡ b
    g⁺-inj {zero} {zero} _ = refl
    g⁺-inj {zero} {suc j} q = ⊥-elim (¬p (j , sym q))
    g⁺-inj {suc i} {zero} q = ⊥-elim (¬p (i , q))
    g⁺-inj {suc i} {suc j} q = cong suc (g-inj q)
    one≤ : ∀ K′ → Increasing 0 K′ × Δ W K′ ≢ + 0 → + 1 ℤ.≤ F K′
    one≤ K′ (inc , nz′) = subst (+ 1 ℤ.≤_) (sym (trans (cong (ℤ._* (dK W K′ ℤ.* dK W K′)) (iw-increasing K′ inc)) (Z.*-identityˡ _)))
      (nonzero-square (dK W K′) (λ z → nz′ (trans (sym (dK≡Δ K′)) z)))
    bound⁺ : ∀ i → + 1 ℤ.≤ F (g⁺ i)
    bound⁺ zero = one≤ gK gK-good
    bound⁺ (suc i) = bound i
    total : + suc (suc c) ℤ.≤ + suc c
    total = subst (+ suc (suc c) ℤ.≤_) (trans (sym (gram-expansion W)) e)
      (Z.≤-trans (sum-lower (λ i → F (g⁺ i)) bound⁺) (box-injective g⁺ g⁺-inj F F-nn))
