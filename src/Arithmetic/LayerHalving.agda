{-# OPTIONS --safe --without-K #-}
-- Kalai–Kleitman halving with an explicit minor (LAY-4).
--
-- Let K₀,…,K_{t−1} be a convex sequence of complexes on n elements, each
-- containing ∅ and of rank ≤ d (every face has at most d elements), and let
-- w ≥ 1 with (2d+2)·w ≤ t (for instance w = ⌊t/(2d+2)⌋ when t ≥ 2d+2).
-- Then some minor — the terms lk K_{a+m} T, m < len, for a face T common to
-- all of them — has length len ≥ w, |T| ≤ d, and a support (the set of
-- elements x with {x} a face of some term) of at most ⌊n/2⌋ elements,
-- stated as 2·|support| ≤ n.
-- Proof: induction on d.  Compare the supports L, R of the first and last w
-- terms.  If they are disjoint, one has ≤ n/2 elements and that window is the
-- minor.  Otherwise some x lies in both; by convexity {x} is a face of the
-- ≥ ℓ−2w middle terms, whose links at x form a convex sequence of rank ≤ d−1
-- and length ≥ (2(d−1)+2)·w; apply the induction hypothesis.
-- Reference: G. Kalai and D. J. Kleitman, Bull. AMS 26 (1992), 315–316.
module Arithmetic.LayerHalving where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _+_; _*_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; tabulate; lookup)
import Data.Vec.Properties as VP
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeMultilinear using (weight)
open import Arithmetic.CubeWeighted using (Pred; ∧-true; true-∧)
open import Arithmetic.CubePartition using (_∪ᶜ_; disj; lkP)
open import Arithmetic.LayerSystem using (Seq; Convex)
open import Arithmetic.LayerMinor

------------------------------------------------------------------------
-- Cubes: ∅, singletons, unions, weights

empty : ∀ n → Cube n
empty n = replicate n false

single : ∀ {n} → Fin n → Cube n
single {suc n} zero    = true ∷ empty n
single {suc n} (suc i) = false ∷ single i

false≢true : false ≡ true → ⊥
false≢true ()

disj-emptyˡ : ∀ {n} (T : Cube n) → disj (empty n) T ≡ true
disj-emptyˡ []       = refl
disj-emptyˡ (t ∷ T) = disj-emptyˡ T

disj-emptyʳ : ∀ {n} (U : Cube n) → disj U (empty n) ≡ true
disj-emptyʳ []           = refl
disj-emptyʳ (false ∷ U) = disj-emptyʳ U
disj-emptyʳ (true ∷ U)  = disj-emptyʳ U

∪-emptyˡ : ∀ {n} (T : Cube n) → empty n ∪ᶜ T ≡ T
∪-emptyˡ []       = refl
∪-emptyˡ (t ∷ T) = cong (t ∷_) (∪-emptyˡ T)

∪-emptyʳ : ∀ {n} (U : Cube n) → U ∪ᶜ empty n ≡ U
∪-emptyʳ []           = refl
∪-emptyʳ (false ∷ U) = cong (false ∷_) (∪-emptyʳ U)
∪-emptyʳ (true ∷ U)  = cong (true ∷_) (∪-emptyʳ U)

-- lk K ∅ = K
lk-empty : ∀ {n} (K : Pred n) U → lkP K (empty n) U ≡ K U
lk-empty K U = trans (cong (λ x → x ∧ K (U ∪ᶜ empty _)) (disj-emptyʳ U)) (cong K (∪-emptyʳ U))

weight-empty : ∀ n → weight (empty n) ≡ 0
weight-empty zero    = refl
weight-empty (suc n) = weight-empty n

weight-single : ∀ {n} (i : Fin n) → weight (single i) ≡ 1
weight-single {suc n} zero    = cong suc (weight-empty n)
weight-single {suc n} (suc i) = weight-single i

weight-∪ : ∀ {n} (U T : Cube n) → disj U T ≡ true → weight (U ∪ᶜ T) ≡ weight U + weight T
weight-∪ []           []           _ = refl
weight-∪ (false ∷ U) (false ∷ T) d = weight-∪ U T d
weight-∪ (false ∷ U) (true ∷ T)  d = trans (cong suc (weight-∪ U T d)) (sym (ℕP.+-suc (weight U) (weight T)))
weight-∪ (true ∷ U)  (false ∷ T) d = cong suc (weight-∪ U T d)
weight-∪ (true ∷ U)  (true ∷ T)  ()

-- Disjoint sets have at most n elements together.
weight-disj : ∀ {n} (U T : Cube n) → disj U T ≡ true → weight U + weight T ≤ n
weight-disj []           []           _ = z≤n
weight-disj (false ∷ U) (false ∷ T) d = ℕP.m≤n⇒m≤1+n (weight-disj U T d)
weight-disj (false ∷ U) (true ∷ T)  d = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc (weight U) (weight T))) (s≤s (weight-disj U T d))
weight-disj (true ∷ U)  (false ∷ T) d = s≤s (weight-disj U T d)
weight-disj (true ∷ U)  (true ∷ T)  ()

-- Disjoint, or an element in both.
disj-or-common : ∀ {n} (U T : Cube n) → disj U T ≡ true ⊎ ∃ λ (i : Fin n) → lookup U i ≡ true × lookup T i ≡ true
disj-or-common []           []           = inj₁ refl
disj-or-common (u ∷ U) (t ∷ T) with disj-or-common U T
... | inj₂ (i , p , q) = inj₂ (suc i , p , q)
... | inj₁ d with u | t
...   | false | _     = inj₁ d
...   | true  | false = inj₁ d
...   | true  | true  = inj₂ (zero , refl , refl)

------------------------------------------------------------------------
-- Supports

any<-elim : ∀ {n} t {K : Seq n} U → any< t K U ≡ true → ∃ λ m → m < t × K m U ≡ true
any<-elim (suc t) {K} U h with ∨-true h
... | inj₂ b = t , s≤s ℕP.≤-refl , b
... | inj₁ a with any<-elim t U a
...   | m , m<t , k = m , ℕP.m<n⇒m<1+n m<t , k

-- Elements x for which {x} is a face of one of the first len terms.
supp : ∀ {n} → ℕ → Seq n → Cube n
supp len N = tabulate (λ i → any< len N (single i))

supp-lookup : ∀ {n} len (N : Seq n) (i : Fin n) → lookup (supp len N) i ≡ any< len N (single i)
supp-lookup len N i = VP.lookup∘tabulate (λ i → any< len N (single i)) i

-- An element of the support of a window comes from one of its terms.
supp-face : ∀ {n} len a (M : Seq n) (i : Fin n) →
  lookup (supp len (lkS (empty n) (win a M))) i ≡ true →
  ∃ λ m → m < len × M (a + m) (single i) ≡ true
supp-face {n} len a M i h with any<-elim len (single i) (trans (sym (supp-lookup len (lkS (empty n) (win a M)) i)) h)
... | m , m<len , k = m , m<len , trans (sym (lk-empty (M (a + m)) (single i))) k

-- Elementary inequality: one of two disjoint supports has at most n/2 elements.
half : ∀ {a b n} → a + b ≤ n → 2 * a ≤ n ⊎ 2 * b ≤ n
half {a} {b} {n} h with ℕP.≤-total a b
... | inj₁ a≤b = inj₁ (ℕP.≤-trans (ℕP.≤-trans (ℕP.≤-reflexive (two a)) (ℕP.+-monoʳ-≤ a a≤b)) h)
  where two : ∀ a → 2 * a ≡ a + a
        two = solve-∀
... | inj₂ b≤a = inj₂ (ℕP.≤-trans (ℕP.≤-trans (ℕP.≤-reflexive (two b)) (ℕP.≤-trans (ℕP.+-monoʳ-≤ b b≤a) (ℕP.≤-reflexive (ℕP.+-comm b a)))) h)
  where two : ∀ a → 2 * a ≡ a + a
        two = solve-∀

------------------------------------------------------------------------
-- Rank

Rank≤ : ∀ {n} → ℕ → ℕ → Seq n → Set
Rank≤ r ℓ M = ∀ m → m < ℓ → ∀ U → M m U ≡ true → weight U ≤ r

-- Every term contains ∅.
NonVoid : ∀ {n} → ℕ → Seq n → Set
NonVoid {n} ℓ M = ∀ m → m < ℓ → M m (empty n) ≡ true

rank-win : ∀ {n r ℓ a len} {M : Seq n} → a + len ≤ ℓ → Rank≤ r ℓ M → Rank≤ r len (win a M)
rank-win {a = a} {len} a+len≤ℓ rk m m<l = rk (a + m) (ℕP.<-≤-trans (ℕP.+-monoʳ-< a m<l) a+len≤ℓ)

rank-link : ∀ {n r ℓ} {M : Seq n} (i : Fin n) → Rank≤ (suc r) ℓ M → Rank≤ r ℓ (lkS (single i) M)
rank-link {r = r} {M = M} i rk m m<ℓ U h = ℕ.s≤s⁻¹ (subst (_≤ suc r) (ℕP.+-comm (weight U) 1) lem)
  where
  lem : weight U + 1 ≤ suc r
  lem = subst (_≤ suc r) (trans (weight-∪ U (single i) (proj₁ (∧-true h))) (cong (weight U +_) (weight-single i)))
              (rk m m<ℓ (U ∪ᶜ single i) (proj₂ (∧-true h)))

------------------------------------------------------------------------
-- Minors as relations, closed under composition

record IsMinor {n} (ℓ : ℕ) (M : Seq n) (len : ℕ) (N : Seq n) : Set where
  field
    start : ℕ
    face  : Cube n
    fits  : start + len ≤ ℓ
    has   : ∀ m → m < len → M (start + m) face ≡ true
    eq    : ∀ m → m < len → ∀ U → N m U ≡ lkP (M (start + m)) face U
open IsMinor public

compose : ∀ {n ℓ ℓ′ len} {M M′ N : Seq n} → IsMinor ℓ M ℓ′ M′ → IsMinor ℓ′ M′ len N → IsMinor ℓ M len N
compose {ℓ = ℓ} {ℓ′} {len} {M} {M′} {N} A B = record
  { start = start A + start B
  ; face  = face B ∪ᶜ face A
  ; fits  = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (start A) (start B) len))
              (ℕP.≤-trans (ℕP.+-monoʳ-≤ (start A) (fits B)) (fits A))
  ; has   = λ m m<l → trans (cong (λ x → M x (face B ∪ᶜ face A)) (ℕP.+-assoc (start A) (start B) m))
                            (proj₂ (∧-true (hasM′ m m<l)))
  ; eq    = λ m m<l U → trans (eq B m m<l U)
              (trans (cong (λ x → disj U (face B) ∧ x) (eq A (start B + m) (bound m<l) (U ∪ᶜ face B)))
              (trans (lk-lk (M (start A + (start B + m))) (face A) (face B) (proj₁ (∧-true (hasM′ m m<l))) U)
                     (cong (λ x → lkP (M x) (face B ∪ᶜ face A) U) (sym (ℕP.+-assoc (start A) (start B) m)))))
  }
  where
  bound : ∀ {m} → m < len → start B + m < ℓ′
  bound m<l = ℕP.<-≤-trans (ℕP.+-monoʳ-< (start B) m<l) (fits B)
  hasM′ : ∀ m → m < len → lkP (M (start A + (start B + m))) (face A) (face B) ≡ true
  hasM′ m m<l = trans (sym (eq A (start B + m) (bound m<l) (face B))) (has B m m<l)

------------------------------------------------------------------------
-- Windows

window-minor : ∀ {n ℓ} {M : Seq n} a len → a + len ≤ ℓ → NonVoid ℓ M →
  IsMinor ℓ M len (lkS (empty n) (win a M))
window-minor {n} a len a+len≤ℓ nv = record
  { start = a
  ; face  = empty n
  ; fits  = a+len≤ℓ
  ; has   = λ m m<l → nv (a + m) (ℕP.<-≤-trans (ℕP.+-monoʳ-< a m<l) a+len≤ℓ)
  ; eq    = λ m _ U → refl
  }

-- The two faces of a composite minor of positive length are disjoint.
compose-disj : ∀ {n ℓ ℓ′ len} {M M′ N : Seq n} (A : IsMinor ℓ M ℓ′ M′) (B : IsMinor ℓ′ M′ len N) →
  0 < len → disj (face B) (face A) ≡ true
compose-disj A B 0<len =
  proj₁ (∧-true (trans (sym (eq A (start B + 0) (ℕP.<-≤-trans (ℕP.+-monoʳ-< (start B) 0<len) (fits B)) (face B)))
                       (has B 0 0<len)))

record Halved {n} (r w ℓ : ℕ) (M : Seq n) : Set where
  field
    len   : ℕ
    N     : Seq n
    minor : IsMinor ℓ M len N
    long  : w ≤ len
    small : 2 * weight (supp len N) ≤ n
    links : weight (face minor) ≤ r
open Halved public

-- A window with a small support, or an element of both outer windows.
prefix : ∀ {n} r w o (M : Seq n) → NonVoid (w + o + w) M →
  Halved r w (w + o + w) M ⊎
  (∃ λ (i : Fin n) → (∃ λ m → m < w × M m (single i) ≡ true) ×
                      (∃ λ k → w + o ≤ k × k < w + o + w × M k (single i) ≡ true))
prefix {n} r w o M nv with disj-or-common (supp w (lkS (empty n) (win 0 M))) (supp w (lkS (empty n) (win (w + o) M)))
... | inj₂ (i , pL , pR) with supp-face w 0 M i pL | supp-face w (w + o) M i pR
...   | (m , m<w , Mm) | (k , k<w , Mk) =
        inj₂ (i , (m , m<w , Mm) , (w + o + k , ℕP.m≤m+n (w + o) k , ℕP.+-monoʳ-< (w + o) k<w , Mk))
prefix {n} r w o M nv | inj₁ d with half {weight (supp w (lkS (empty n) (win 0 M)))} {weight (supp w (lkS (empty n) (win (w + o) M)))} (weight-disj (supp w (lkS (empty n) (win 0 M))) (supp w (lkS (empty n) (win (w + o) M))) d)
... | inj₁ h = inj₁ record
      { len = w ; N = lkS (empty n) (win 0 M) ; minor = win0 ; long = ℕP.≤-refl ; small = h
      ; links = ℕP.≤-trans (ℕP.≤-reflexive (weight-empty n)) z≤n }
  where win0 = window-minor {M = M} 0 w (ℕP.≤-trans (ℕP.m≤m+n w o) (ℕP.m≤m+n (w + o) w)) nv
... | inj₂ h = inj₁ record
      { len = w ; N = lkS (empty n) (win (w + o) M) ; minor = win1 ; long = ℕP.≤-refl ; small = h
      ; links = ℕP.≤-trans (ℕP.≤-reflexive (weight-empty n)) z≤n }
  where win1 = window-minor {M = M} (w + o) w ℕP.≤-refl nv

------------------------------------------------------------------------
-- The halving theorem

split-length : ∀ w ℓ → 2 * w ≤ ℓ → ∃ λ o → ℓ ≡ w + o + w
split-length w ℓ h with ℕP.m≤n⇒∃[o]m+o≡n h
... | o , eq = o , trans (sym eq) (lemma w o)
  where lemma : ∀ w o → 2 * w + o ≡ w + o + w
        lemma = solve-∀

two≤size : ∀ r w ℓ → (2 * r + 2) * w ≤ ℓ → 2 * w ≤ ℓ
two≤size r w ℓ h = ℕP.≤-trans (ℕP.≤-trans (ℕP.m≤m+n (2 * w) ((2 * r) * w)) (ℕP.≤-reflexive (sym (lem r w)))) h
  where lem : ∀ r w → (2 * r + 2) * w ≡ 2 * w + (2 * r) * w
        lem = solve-∀

private
  size-step : ∀ r w o → (2 * suc r + 2) * w ≤ w + o + w → (2 * r + 2) * w ≤ o
  size-step r w o h = ℕP.+-cancelʳ-≤ (w + w) _ _
    (subst₂′ (e₁ r w) (e₂ w o) h)
    where e₁ : ∀ r w → (2 * r + 2) * w + (w + w) ≡ (2 * suc r + 2) * w
          e₁ = solve-∀
          e₂ : ∀ w o → w + o + w ≡ o + (w + w)
          e₂ = solve-∀
          subst₂′ : ∀ {a b c d : ℕ} → a ≡ b → c ≡ d → b ≤ c → a ≤ d
          subst₂′ refl refl x = x

-- Halving for convex sequences of rank ≤ r: a minor of length ≥ w, built by at
-- most r link steps, whose support has at most n/2 elements.
halving-core : ∀ {n} r w ℓ (M : Seq n) → Convex ℓ M → Rank≤ r ℓ M → NonVoid ℓ M →
  1 ≤ w → (2 * r + 2) * w ≤ ℓ → Halved r w ℓ M
halving-core zero w ℓ M cv rk nv 1≤w size with split-length w ℓ (two≤size zero w ℓ size)
... | o , refl with prefix zero w o M nv
...   | inj₁ H = H
...   | inj₂ (i , (m , m<w , Mm) , _) =
        ⊥-elim (absurd (subst (_≤ 0) (weight-single i) (rk m (ℕP.<-≤-trans m<w (ℕP.≤-trans (ℕP.m≤m+n w o) (ℕP.m≤m+n (w + o) w))) (single i) Mm)))
  where absurd : 1 ≤ 0 → ⊥
        absurd ()
halving-core (suc r′) w ℓ M cv rk nv 1≤w size with split-length w ℓ (two≤size (suc r′) w ℓ size)
... | o , refl with prefix (suc r′) w o M nv
...   | inj₁ H = H
...   | inj₂ (i , L′ , R′@(k , w+o≤k , k<t , Mk)) = record
        { len = len H′ ; N = N H′ ; minor = compose A (minor H′) ; long = long H′ ; small = small H′
        ; links = ℕP.≤-trans (ℕP.≤-reflexive (trans (weight-∪ (face (minor H′)) (single i) dd) (cong (weight (face (minor H′)) +_) (weight-single i))))
                    (ℕP.≤-trans (ℕP.+-monoˡ-≤ 1 (links H′)) (ℕP.≤-reflexive (ℕP.+-comm r′ 1))) }
  where
  lem = lemma-2-3 {w = w} {len = o} {K = M} cv (single i) L′ R′
  mid : ∀ j → j < o → M (w + j) (single i) ≡ true
  mid = proj₁ lem
  M′ : Seq _
  M′ = lkS (single i) (win w M)
  fit : w + o ≤ w + o + w
  fit = ℕP.m≤m+n (w + o) w
  rk′ : Rank≤ r′ o M′
  rk′ = rank-link i (rank-win fit rk)
  nv′ : NonVoid o M′
  nv′ j j<o = true-∧ (disj-emptyˡ (single i)) (subst (λ x → M (w + j) x ≡ true) (sym (∪-emptyˡ (single i))) (mid j j<o))
  H′ : Halved r′ w o M′
  H′ = halving-core r′ w o M′ (proj₂ lem) rk′ nv′ 1≤w (size-step r′ w o size)
  A : IsMinor (w + o + w) M o M′
  A = record { start = w ; face = single i ; fits = fit ; has = mid ; eq = λ _ _ _ → refl }
  dd : disj (face (minor H′)) (single i) ≡ true
  dd = compose-disj A (minor H′) (ℕP.<-≤-trans 1≤w (long H′))
