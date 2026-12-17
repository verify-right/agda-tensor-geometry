{-# OPTIONS --safe --without-K #-}
-- Spans of families of column blocks over decidable index sets.
--
-- Blocks C k : n × r k, k : Fin N. For a decidable P, `vsum P? v = Σ_{k ∈ P} v k` and `InSpan P? x`: x = Σ_{k ∈ P} C k y_k
-- for some coefficients. Results: 0 ∈ span (`span-0`), closure under sums (`span-+`), single blocks (`span-block`),
-- monotonicity in the index set (`span-mono`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.BlockSpan {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {n N : ℕ} (r : Fin N → ℕ) where

open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using () renaming (zero to f0; suc to fs)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
import Presentation.RowComplement isField inverse nontrivial as RC
open CommutativeRing Field using (0#; +-identityʳ; +-identityˡ; +-assoc; +-comm) renaming (_+_ to _⊞_)
open import Level using (Level)

Coeffs : Set
Coeffs = (k : Fin N) → Row (r k)

-- Sums of vectors over decidable index subsets (generic in the index count).
vsum′ : ∀ {p} M {P : Fin M → Set p} → (∀ k → Dec (P k)) → (Fin M → Row n) → Row n
vsum′ zero P? v j = 0#
vsum′ (suc M) P? v j with P? f0
... | yes _ = v f0 j ⊞ vsum′ M (λ k → P? (fs k)) (λ k → v (fs k)) j
... | no _ = vsum′ M (λ k → P? (fs k)) (λ k → v (fs k)) j

module _ (C : (k : Fin N) → Matrix n (r k)) where
  image : Coeffs → Fin N → Row n
  image y k = RC.apply (C k) (y k)

  InSpan : ∀ {p} {P : Fin N → Set p} → (∀ k → Dec (P k)) → Row n → Set
  InSpan P? x = Σ[ y ∈ Coeffs ] (∀ j → x j ≡ vsum′ N P? (image y) j)

  private
    vsum-0 : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v : Fin M → Row n) → (∀ k j → v k j ≡ 0#) → ∀ j → vsum′ M P? v j ≡ 0#
    vsum-0 zero P? v z j = refl
    vsum-0 (suc M) P? v z j with P? f0
    ... | yes _ = trans (cong₂ _⊞_ (z f0 j) (vsum-0 M _ _ (λ k → z (fs k)) j)) (+-identityʳ 0#)
    ... | no _ = vsum-0 M _ _ (λ k → z (fs k)) j

    swap4 : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
    swap4 a b c d = trans (+-assoc a b (c ⊞ d)) (trans (cong (a ⊞_) (trans (sym (+-assoc b c d)) (trans (cong (_⊞ d) (+-comm b c)) (+-assoc c b d))))
      (sym (+-assoc a c (b ⊞ d))))

    vsum-+ : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v w : Fin M → Row n) j →
      vsum′ M P? (λ k i → v k i ⊞ w k i) j ≡ vsum′ M P? v j ⊞ vsum′ M P? w j
    vsum-+ zero P? v w j = sym (+-identityʳ 0#)
    vsum-+ (suc M) P? v w j with P? f0
    ... | yes _ = trans (cong (_ ⊞_) (vsum-+ M _ _ _ j)) (swap4 _ _ _ _)
    ... | no _ = vsum-+ M _ _ _ j

    vsum-cong : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v w : Fin M → Row n) → (∀ k j → v k j ≡ w k j) →
      ∀ j → vsum′ M P? v j ≡ vsum′ M P? w j
    vsum-cong zero P? v w e j = refl
    vsum-cong (suc M) P? v w e j with P? f0
    ... | yes _ = cong₂ _⊞_ (e f0 j) (vsum-cong M _ _ _ (λ k → e (fs k)) j)
    ... | no _ = vsum-cong M _ _ _ (λ k → e (fs k)) j

    vsum-none : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v : Fin M → Row n) → (∀ k → ¬ P k) → ∀ j → vsum′ M P? v j ≡ 0#
    vsum-none zero P? v np j = refl
    vsum-none (suc M) P? v np j with P? f0
    ... | yes p = ⊥-elim (np f0 p)
    ... | no _ = vsum-none M _ _ (λ k → np (fs k)) j

    -- A sum over a singleton {k₀}.
    vsum-single : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v : Fin M → Row n) k₀ →
      (∀ k → P k → k ≡ k₀) → P k₀ → ∀ j → vsum′ M P? v j ≡ v k₀ j
    vsum-single (suc M) P? v f0 only p₀ j with P? f0
    ... | yes _ = trans (cong (v f0 j ⊞_) (vsum-none M _ _ (λ k pk → absurd (only (fs k) pk)) j)) (+-identityʳ _)
      where absurd : ∀ {k} → fs k ≡ f0 → _
            absurd ()
    ... | no np = ⊥-elim (np p₀)
    vsum-single (suc M) P? v (fs k₁) only p₀ j with P? f0
    ... | yes p = ⊥-elim (absurd (only f0 p))
      where absurd : f0 ≡ fs k₁ → _
            absurd ()
    ... | no _ = vsum-single M _ _ k₁ (λ k pk → Data.Fin.Properties.suc-injective (only (fs k) pk)) p₀ j
      where import Data.Fin.Properties

    -- Restricting coefficients to a subset and summing over a superset.
    vsum-mono : ∀ {p q′} M {P : Fin M → Set p} {Q : Fin M → Set q′} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k))
      (v w : Fin M → Row n) → (∀ k → P k → Q k) → (∀ k → P k → ∀ j → w k j ≡ v k j) → (∀ k → ¬ P k → ∀ j → w k j ≡ 0#) →
      ∀ j → vsum′ M P? v j ≡ vsum′ M Q? w j
    vsum-mono zero P? Q? v w pq on off j = refl
    vsum-mono (suc M) P? Q? v w pq on off j with P? f0 | Q? f0
    ... | yes p | yes _ = cong₂ _⊞_ (sym (on f0 p j)) (vsum-mono M (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → v (fs k)) (λ k → w (fs k)) (λ k → pq (fs k)) (λ k → on (fs k)) (λ k → off (fs k)) j)
    ... | yes p | no nq = ⊥-elim (nq (pq f0 p))
    ... | no np | yes _ = trans (vsum-mono M (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → v (fs k)) (λ k → w (fs k)) (λ k → pq (fs k)) (λ k → on (fs k)) (λ k → off (fs k)) j)
                            (trans (sym (+-identityˡ (vsum′ M (λ k → Q? (fs k)) (λ k → w (fs k)) j))) (cong (_⊞ vsum′ M (λ k → Q? (fs k)) (λ k → w (fs k)) j) (sym (off f0 np j))))
    ... | no _ | no _ = vsum-mono M (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → v (fs k)) (λ k → w (fs k)) (λ k → pq (fs k)) (λ k → on (fs k)) (λ k → off (fs k)) j

  span-0 : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) → InSpan P? (λ _ → 0#)
  span-0 P? = (λ k _ → 0#) , λ j → sym (vsum-0 N P? _ (λ k i → dot-zeroVec (C k i)) j)

  span-+ : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) {x x′} → InSpan P? x → InSpan P? x′ → InSpan P? (λ j → x j ⊞ x′ j)
  span-+ P? (y , e) (y′ , e′) = (λ k i → y k i ⊞ y′ k i) , λ j →
    trans (cong₂ _⊞_ (e j) (e′ j)) (trans (sym (vsum-+ N P? (image y) (image y′) j))
      (vsum-cong N P? _ _ (λ k i → sym (dot-add-vec (C k i) (y k) (y′ k))) j))

  span-mono : ∀ {p q′} {P : Fin N → Set p} {Q : Fin N → Set q′} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) →
    (∀ k → P k → Q k) → ∀ {x} → InSpan P? x → InSpan Q? x
  span-mono P? Q? pq (y , e) = y′ , λ j → trans (e j) (vsum-mono N P? Q? (image y) (image y′) pq on off j)
    where
    y′ : Coeffs
    y′ k with P? k
    ... | yes _ = y k
    ... | no _ = λ _ → 0#
    on : ∀ k → _ → ∀ i → image y′ k i ≡ image y k i
    on k pk i with P? k
    ... | yes _ = refl
    ... | no np = ⊥-elim (np pk)
    off : ∀ k → ¬ _ → ∀ i → image y′ k i ≡ 0#
    off k npk i with P? k
    ... | yes pk = ⊥-elim (npk pk)
    ... | no _ = dot-zeroVec (C k i)

  -- A single block lies in the span of any index set containing it.
  span-block : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) k₀ → P k₀ → ∀ y → InSpan P? (RC.apply (C k₀) y)
  span-block P? k₀ pk₀ y = span-mono (λ k → k ≟ k₀) P? (λ { k refl → pk₀ }) single
    where
    y′ : Coeffs
    y′ k with k ≟ k₀
    ... | yes e = subst (λ z → Row (r z)) (sym e) y
    ... | no _ = λ _ → 0#
    single : InSpan (λ k → k ≟ k₀) (RC.apply (C k₀) y)
    single = y′ , λ j → sym (trans (vsum-single N (λ k → k ≟ k₀) (image y′) k₀ (λ k e → e) refl j) (at j))
      where
      at : ∀ j → image y′ k₀ j ≡ RC.apply (C k₀) y j
      at j with k₀ ≟ k₀
      ... | yes e rewrite Data.Fin.Properties.≡-irrelevant e refl = refl
        where import Data.Fin.Properties
      ... | no ne = ⊥-elim (ne refl)

  -- Concatenating the blocks of an index set into one matrix.
  open import Lattice.IndicatorSum using (sumI)
  open import Presentation.Join isField inverse nontrivial using (catC; dot-cat)
  open import Data.Vec.Functional using (_++_)
  open import Data.Vec.Functional.Properties using (lookup-++ˡ; lookup-++ʳ)
  import Data.Nat.Base as ℕ

  cat′ : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) →
    Matrix n (sumI P? (λ k → proj₁ (Cs k)))
  cat′ zero Cs P? = λ _ ()
  cat′ (suc M) Cs P? with P? f0
  ... | yes _ = catC (proj₂ (Cs f0)) (cat′ M (λ k → Cs (fs k)) (λ k → P? (fs k)))
  ... | no _ = cat′ M (λ k → Cs (fs k)) (λ k → P? (fs k))

  blocks : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) → Matrix n (sumI P? r)
  blocks P? = cat′ N (λ k → r k , C k) P?

  -- Every vector of the span is a combination of the concatenated columns.
  colspace′ : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k))
    (y : (k : Fin M) → Row (proj₁ (Cs k))) →
    Σ[ z ∈ Row (sumI P? (λ k → proj₁ (Cs k))) ] (∀ j → vsum′ M P? (λ k → RC.apply (proj₂ (Cs k)) (y k)) j ≡ RC.apply (cat′ M Cs P?) z j)
  colspace′ zero Cs P? y = (λ ()) , λ j → refl
  colspace′ (suc M) Cs P? y with P? f0
  ... | yes _ = let (z , e) = colspace′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ k → y (fs k)) in
      (y f0 ++ z) , λ j → trans (cong₂ _⊞_ (dot-cong (proj₂ (Cs f0) j) (λ i → sym (lookup-++ˡ (y f0) z i))) (trans (e j) (dot-cong _ (λ i → sym (lookup-++ʳ (y f0) z i)))))
                               (sym (dot-cat (proj₂ (Cs f0)) (cat′ M (λ k → Cs (fs k)) (λ k → P? (fs k))) j (y f0 ++ z)))
  ... | no _ = colspace′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ k → y (fs k))

  span⇒colspace : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) {x} → InSpan P? x →
    Σ[ z ∈ Row (sumI P? r) ] (∀ j → x j ≡ RC.apply (blocks P?) z j)
  span⇒colspace P? (y , e) = let (z , e′) = colspace′ N (λ k → r k , C k) P? y in z , λ j → trans (e j) (e′ j)

  -- Conversely, combinations of the concatenated columns stay in any additively closed set containing the blocks.
  cat-in : ∀ {p g} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k))
    (G : Row n → Set g) → (∀ {x y} → (∀ j → x j ≡ y j) → G y → G x) → G (λ _ → 0#) →
    (∀ {x y} → G x → G y → G (λ j → x j ⊞ y j)) → (∀ k → P k → ∀ y → G (RC.apply (proj₂ (Cs k)) y)) →
    ∀ z → G (RC.apply (cat′ M Cs P?) z)
  cat-in zero Cs P? G resp g0 g+ gk z = resp (λ j → refl) g0
  cat-in (suc M) Cs P? G resp g0 g+ gk z with P? f0
  ... | yes p₀ = resp (λ j → dot-cat (proj₂ (Cs f0)) (cat′ M (λ k → Cs (fs k)) (λ k → P? (fs k))) j z)
      (g+ (gk f0 p₀ _) (cat-in M (λ k → Cs (fs k)) (λ k → P? (fs k)) G resp g0 g+ (λ k → gk (fs k)) _))
  ... | no _ = cat-in M (λ k → Cs (fs k)) (λ k → P? (fs k)) G resp g0 g+ (λ k → gk (fs k)) z

  blocks-in : ∀ {p g} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) (G : Row n → Set g) →
    (∀ {x y} → (∀ j → x j ≡ y j) → G y → G x) → G (λ _ → 0#) →
    (∀ {x y} → G x → G y → G (λ j → x j ⊞ y j)) → (∀ k → P k → ∀ y → G (RC.apply (C k) y)) →
    ∀ z → G (RC.apply (blocks P?) z)
  blocks-in P? = cat-in N (λ k → r k , C k) P?

  -- Enlarging the index set with coefficients that vanish outside the original set.
  span-mono-supp : ∀ {p q′} {P : Fin N → Set p} {Q : Fin N → Set q′} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) →
    (∀ k → P k → Q k) → ∀ {x} → InSpan P? x →
    Σ[ y ∈ Coeffs ] ((∀ j → x j ≡ vsum′ N Q? (image y) j) × (∀ k → ¬ P k → ∀ i → y k i ≡ 0#))
  span-mono-supp P? Q? pq (y , e) = y′ , (λ j → trans (e j) (vsum-mono N P? Q? (image y) (image y′) pq on off j)) , zero-off
    where
    y′ : Coeffs
    y′ k with P? k
    ... | yes _ = y k
    ... | no _ = λ _ → 0#
    on : ∀ k → _ → ∀ i → image y′ k i ≡ image y k i
    on k pk i with P? k
    ... | yes _ = refl
    ... | no np = ⊥-elim (np pk)
    off : ∀ k → ¬ _ → ∀ i → image y′ k i ≡ 0#
    off k npk i with P? k
    ... | yes pk = ⊥-elim (npk pk)
    ... | no _ = dot-zeroVec (C k i)
    zero-off : ∀ k → ¬ _ → ∀ i → y′ k i ≡ 0#
    zero-off k npk i with P? k
    ... | yes pk = ⊥-elim (npk pk)
    ... | no _ = refl

  -- The concatenated coefficient vector vanishes only if every block coefficient in the index set vanishes.
  colspace′-zero : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k))
    (y : (k : Fin M) → Row (proj₁ (Cs k))) → (∀ i → proj₁ (colspace′ M Cs P? y) i ≡ 0#) → ∀ k → P k → ∀ i → y k i ≡ 0#
  colspace′-zero (suc M) Cs P? y z f0 p₀ i with P? f0
  ... | yes _ = trans (sym (lookup-++ˡ (y f0) _ i)) (z _)
  ... | no np = ⊥-elim (np p₀)
  colspace′-zero (suc M) Cs P? y z (fs k) pk i with P? f0
  ... | yes _ = colspace′-zero M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ k → y (fs k))
                  (λ i′ → trans (sym (lookup-++ʳ (y f0) _ i′)) (z _)) k pk i
  ... | no _ = colspace′-zero M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ k → y (fs k)) z k pk i

  -- Differences of combinations.
  private
    open CommutativeRing Field using (-_; -‿inverseʳ; -‿cong)
    open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-‿distribʳ-*; -0#≈0#)
    open import Algebra.Properties.AbelianGroup (CommutativeRing.+-abelianGroup Field) using () renaming (⁻¹-∙-comm to neg-+)
    open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
    import Data.Fin.Base as FinB

    sum-neg : ∀ {k} (f : Fin k → Fin q) → sum (λ j → - f j) ≡ - sum f
    sum-neg {zero} f = sym -0#≈0#
    sum-neg {suc k} f = trans (cong (- f FinB.zero ⊞_) (sum-neg (λ j → f (FinB.suc j)))) (neg-+ _ _)

    vsum-neg : ∀ {p} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v : Fin M → Row n) j →
      vsum′ M P? (λ k i → - v k i) j ≡ - vsum′ M P? v j
    vsum-neg zero P? v j = sym -0#≈0#
    vsum-neg (suc M) P? v j with P? f0
    ... | yes _ = trans (cong (_ ⊞_) (vsum-neg M _ _ j)) (neg-+ _ _)
    ... | no _ = vsum-neg M _ _ j

  vsum-diff : ∀ {p} {P : Fin N → Set p} (P? : ∀ k → Dec (P k)) (y y′ : Coeffs) j →
    vsum′ N P? (image (λ k i → y k i ⊞ - y′ k i)) j ≡ vsum′ N P? (image y) j ⊞ - vsum′ N P? (image y′) j
  vsum-diff P? y y′ j = trans (vsum-cong N P? _ _ term j)
    (trans (vsum-+ N P? (image y) (λ k i → - image y′ k i) j) (cong (vsum′ N P? (image y) j ⊞_) (vsum-neg N P? (image y′) j)))
    where
    term : ∀ k i → image (λ k i → y k i ⊞ - y′ k i) k i ≡ image y k i ⊞ - image y′ k i
    term k i = trans (dot-add-vec (C k i) (y k) (λ l → - y′ k l))
      (cong (image y k i ⊞_) (trans (sum-cong-≋ {r k} (λ l → sym (-‿distribʳ-* (C k i l) (y′ k l))))
                                     (sum-neg (λ l → CommutativeRing._*_ Field (C k i l) (y′ k l)))))

  -- Slicing a concatenated coefficient vector into blocks (zero outside the index set), and the block of a coordinate.
  open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; splitAt)
  open import Data.Sum.Base using (inj₁; inj₂)

  slice′ : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) →
    Row (sumI P? (λ k → proj₁ (Cs k))) → (k : Fin M) → Row (proj₁ (Cs k))
  slice′ (suc M) Cs P? z k with P? f0
  slice′ (suc M) Cs P? z f0 | yes _ = λ i → z (i ↑ˡ _)
  slice′ (suc M) Cs P? z (fs k) | yes _ = slice′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ i → z (proj₁ (Cs f0) ↑ʳ i)) k
  slice′ (suc M) Cs P? z f0 | no _ = λ _ → 0#
  slice′ (suc M) Cs P? z (fs k) | no _ = slice′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) z k

  slice-sum : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) z j →
    RC.apply (cat′ M Cs P?) z j ≡ vsum′ M P? (λ k → RC.apply (proj₂ (Cs k)) (slice′ M Cs P? z k)) j
  slice-sum zero Cs P? z j = Presentation.Image.dot-zeroRow isField inverse nontrivial (cat′ zero Cs P? j) z (λ ())
    where import Presentation.Image
  slice-sum (suc M) Cs P? z j with P? f0
  ... | yes _ = trans (dot-cat (proj₂ (Cs f0)) (cat′ M (λ k → Cs (fs k)) (λ k → P? (fs k))) j z)
                  (cong (_ ⊞_) (slice-sum M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ i → z (proj₁ (Cs f0) ↑ʳ i)) j))
  ... | no _ = slice-sum M (λ k → Cs (fs k)) (λ k → P? (fs k)) z j

  -- The block containing a coordinate, and the coordinate's value as a slice entry.
  blockOf′ : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) →
    Fin (sumI P? (λ k → proj₁ (Cs k))) → Σ[ k ∈ Fin M ] (P k × Fin (proj₁ (Cs k)))
  blockOf′ (suc M) Cs P? c with P? f0
  ... | yes p₀ with splitAt (proj₁ (Cs f0)) c
  ...   | inj₁ i = f0 , p₀ , i
  ...   | inj₂ c′ = let (k , pk , i) = blockOf′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) c′ in fs k , pk , i
  blockOf′ (suc M) Cs P? c | no _ = let (k , pk , i) = blockOf′ M (λ k → Cs (fs k)) (λ k → P? (fs k)) c in fs k , pk , i

  slice-at : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) z c →
    let (k , _ , i) = blockOf′ M Cs P? c in z c ≡ slice′ M Cs P? z k i
  slice-at (suc M) Cs P? z c with P? f0
  ... | yes p₀ with splitAt (proj₁ (Cs f0)) c in eq
  ...   | inj₁ i = cong z (sym (Data.Fin.Properties.splitAt⁻¹-↑ˡ eq))
    where import Data.Fin.Properties
  ...   | inj₂ c′ = trans (cong z (sym (Data.Fin.Properties.splitAt⁻¹-↑ʳ eq)))
                      (slice-at M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ i → z (proj₁ (Cs f0) ↑ʳ i)) c′)
    where import Data.Fin.Properties
  slice-at (suc M) Cs P? z c | no _ = slice-at M (λ k → Cs (fs k)) (λ k → P? (fs k)) z c

  -- Public forms of the sum lemmas.
  vsum-+′ = vsum-+
  vsum-cong′ = vsum-cong
  vsum-mono′ = vsum-mono
  vsum-neg′ = vsum-neg
  vsum-0′ = vsum-0

  -- Sums over an index set stay in any additively closed set containing the summands.
  vsum-in : ∀ {p g} M {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) (v : Fin M → Row n) (G : Row n → Set g) →
    (∀ {x y} → (∀ j → x j ≡ y j) → G y → G x) → G (λ _ → 0#) → (∀ {x y} → G x → G y → G (λ j → x j ⊞ y j)) →
    (∀ k → P k → G (v k)) → G (vsum′ M P? v)
  vsum-in zero P? v G resp g0 g+ gv = resp (λ j → refl) g0
  vsum-in (suc M) P? v G resp g0 g+ gv with P? f0
  ... | yes p₀ = g+ (gv f0 p₀) (vsum-in M (λ k → P? (fs k)) (λ k → v (fs k)) G resp g0 g+ (λ k → gv (fs k)))
  ... | no _ = vsum-in M (λ k → P? (fs k)) (λ k → v (fs k)) G resp g0 g+ (λ k → gv (fs k))

  -- Slices are linear.
  slice-+ : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) z z′ k i →
    slice′ M Cs P? (λ c → z c ⊞ z′ c) k i ≡ slice′ M Cs P? z k i ⊞ slice′ M Cs P? z′ k i
  slice-+ (suc M) Cs P? z z′ k i with P? f0
  slice-+ (suc M) Cs P? z z′ f0 i | yes _ = refl
  slice-+ (suc M) Cs P? z z′ (fs k) i | yes _ = slice-+ M (λ k → Cs (fs k)) (λ k → P? (fs k)) _ _ k i
  slice-+ (suc M) Cs P? z z′ f0 i | no _ = sym (+-identityʳ 0#)
  slice-+ (suc M) Cs P? z z′ (fs k) i | no _ = slice-+ M (λ k → Cs (fs k)) (λ k → P? (fs k)) z z′ k i

  slice-cong : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) {z z′} →
    (∀ c → z c ≡ z′ c) → ∀ k i → slice′ M Cs P? z k i ≡ slice′ M Cs P? z′ k i
  slice-cong (suc M) Cs P? e k i with P? f0
  slice-cong (suc M) Cs P? e f0 i | yes _ = e _
  slice-cong (suc M) Cs P? e (fs k) i | yes _ = slice-cong M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ c → e _) k i
  slice-cong (suc M) Cs P? e f0 i | no _ = refl
  slice-cong (suc M) Cs P? e (fs k) i | no _ = slice-cong M (λ k → Cs (fs k)) (λ k → P? (fs k)) e k i

  slice-0 : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) {z} →
    (∀ c → z c ≡ 0#) → ∀ k i → slice′ M Cs P? z k i ≡ 0#
  slice-0 (suc M) Cs P? e k i with P? f0
  slice-0 (suc M) Cs P? e f0 i | yes _ = e _
  slice-0 (suc M) Cs P? e (fs k) i | yes _ = slice-0 M (λ k → Cs (fs k)) (λ k → P? (fs k)) (λ c → e _) k i
  slice-0 (suc M) Cs P? e f0 i | no _ = refl
  slice-0 (suc M) Cs P? e (fs k) i | no _ = slice-0 M (λ k → Cs (fs k)) (λ k → P? (fs k)) e k i

  slice-neg : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) z k i →
    slice′ M Cs P? (λ c → CommutativeRing.-_ Field (z c)) k i ≡ CommutativeRing.-_ Field (slice′ M Cs P? z k i)
  slice-neg (suc M) Cs P? z k i with P? f0
  slice-neg (suc M) Cs P? z f0 i | yes _ = refl
  slice-neg (suc M) Cs P? z (fs k) i | yes _ = slice-neg M (λ k → Cs (fs k)) (λ k → P? (fs k)) _ k i
  slice-neg (suc M) Cs P? z f0 i | no _ = sym (Algebra.Properties.Ring.-0#≈0# (CommutativeRing.ring Field))
    where import Algebra.Properties.Ring
  slice-neg (suc M) Cs P? z (fs k) i | no _ = slice-neg M (λ k → Cs (fs k)) (λ k → P? (fs k)) z k i

  -- Slices outside the index set vanish.
  slice-outside : ∀ {p} M (Cs : (k : Fin M) → Σ[ s ∈ ℕ ] Matrix n s) {P : Fin M → Set p} (P? : ∀ k → Dec (P k)) z k →
    ¬ P k → ∀ i → slice′ M Cs P? z k i ≡ 0#
  slice-outside (suc M) Cs P? z k np i with P? f0
  slice-outside (suc M) Cs P? z f0 np i | yes p₀ = ⊥-elim (np p₀)
  slice-outside (suc M) Cs P? z (fs k) np i | yes _ = slice-outside M (λ k → Cs (fs k)) (λ k → P? (fs k)) _ k np i
  slice-outside (suc M) Cs P? z f0 np i | no _ = refl
  slice-outside (suc M) Cs P? z (fs k) np i | no _ = slice-outside M (λ k → Cs (fs k)) (λ k → P? (fs k)) z k np i
