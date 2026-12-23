{-# OPTIONS --safe --without-K #-}
-- Presentations of A ⊕ B and A ⊗ B from presentations of A and B.
--
-- A presentation `Profile r Rk w` lists unsorted t-orders w a of the invariant factors of r
-- (`Algebra.SpecializationProfile.Monomial`). Given presentations wA of A and wB of B, in any order:
--   * `dsum-compose`: `Profile r (RA + RB) (pair wA wB)` for every Smith form r of A ⊕ B: the concatenation;
--   * `kron-compose`: `Profile r (RA · RB) (λ x → wA a + wB b)`, (a, b) = remQuot x: all pairwise sums.
-- Proof. `direct-sum-profile` and `kron-profile` present r by the sorted orders of rA, rB. A presentation wA is a
-- permutation of these orders (wA ∘ pos = ord rA), so the canonical presentation is the new one composed with a
-- permutation of Fin (RA + RB) resp. Fin (RA · RB) built from the permutations of the factors.
-- `profile-reindex` moves a presentation along a bijection of indices; it rests on
-- `Fin.SelectionSortUnique.sorted-values-unique` (the sorted list of a family does not depend on its order).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Presented {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (R; ord; T)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile; profile-cong)
open import Algebra.SpecializationProfile.DirectSum isField _≟_ inverse 1≢0 using (direct-sum-profile; merged; ordA; ordB)
open import Algebra.SpecializationProfile.Kronecker isField _≟_ inverse 1≢0 using (kron-profile; pair-sums)
open import Algebra.MonomialDirectSum polyRing T using (pair)
open import Matrix.DirectSum polyRing using (dsum)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Fin.SelectionSort using (sorting; Sorting; e; pos; rank; pos-rank; rank-pos; w-rank)
open import Fin.SelectionSortUnique using (sorted-values-unique)
open import Fin.InjectiveSum using () renaming (Σ-cong to Σℕ-cong)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ; join; splitAt; combine; remQuot; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)

open P using (trans; sym; cong)

-- Presentations are invariant under reindexing by a bijection.
module _ {m n Rk} {M : Matrix m n} {r : Result M} {w : Fin Rk → ℕ} (π π⁻¹ : Fin Rk → Fin Rk)
         (π⁻¹π : ∀ a → π⁻¹ (π a) ≡ a) (ππ⁻¹ : ∀ a → π (π⁻¹ a) ≡ a) where

  profile-reindex : Profile r Rk (λ a → w (π a)) → Profile r Rk w
  profile-reindex Pr = record
    { rank-eq = Profile.rank-eq Pr ; S = S₀
    ; δ-eq = λ j le → trans (Profile.δ-eq Pr j le) (Σℕ-cong j (λ t → sym (same (toℕ t) (ℕP.<-≤-trans (FP.toℕ<n t) le))))
    ; σ-eq = λ j lt → trans (Profile.σ-eq Pr j lt) (sym (same j lt)) }
    where
    S₀ = sorting w
    same : ∀ k → suc k ≤ Rk → e S₀ k ≡ e (Profile.S Pr) k
    same k lt = trans (cong (e S₀) (sym (FP.toℕ-fromℕ< lt)))
      (trans (sorted-values-unique w π π⁻¹ π⁻¹π ππ⁻¹ S₀ (Profile.S Pr) (fromℕ< lt)) (cong (e (Profile.S Pr)) (FP.toℕ-fromℕ< lt)))

-- A presentation lists the orders of r in some order: w (pos x) is the x-th order.
module _ {m n Rk} {M : Matrix m n} {r : Result M} {w : Fin Rk → ℕ} (Pr : Profile r Rk w) where
  private module Pr = Profile Pr

  ord-pos : ∀ x → ord r (toℕ x) ≡ w (pos Pr.S x)
  ord-pos x = trans (Pr.σ-eq (toℕ x) (FP.toℕ<n x))
    (sym (trans (w-rank Pr.S (pos Pr.S x)) (cong (λ z → e Pr.S (toℕ z)) (rank-pos Pr.S x))))

-- Bijections of Fin a and Fin b act on Fin (a + b).
sumMap : ∀ {a b} → (Fin a → Fin a) → (Fin b → Fin b) → Fin (a ℕ.+ b) → Fin (a ℕ.+ b)
sumMap {a} {b} f g x = join a b (Sum.map f g (splitAt a x))

pair-sumMap : ∀ {a b} (f : Fin a → Fin a) (g : Fin b → Fin b) (h : Fin a → ℕ) (k : Fin b → ℕ) x →
  pair h k (sumMap f g x) ≡ pair (λ i → h (f i)) (λ j → k (g j)) x
pair-sumMap {a} {b} f g h k x =
  trans (cong [ h , k ]′ (FP.splitAt-join a b (Sum.map f g (splitAt a x)))) (go (splitAt a x))
  where
  go : ∀ s → [ h , k ]′ (Sum.map f g s) ≡ [ (λ i → h (f i)) , (λ j → k (g j)) ]′ s
  go (inj₁ _) = P.refl
  go (inj₂ _) = P.refl

sumMap-inv : ∀ {a b} (f f′ : Fin a → Fin a) (g g′ : Fin b → Fin b) → (∀ i → f′ (f i) ≡ i) → (∀ j → g′ (g j) ≡ j) →
  ∀ x → sumMap f′ g′ (sumMap f g x) ≡ x
sumMap-inv {a} {b} f f′ g g′ hf hg x =
  trans (cong (join a b ∘′ Sum.map f′ g′) (FP.splitAt-join a b (Sum.map f g (splitAt a x))))
    (trans (go (splitAt a x)) (FP.join-splitAt a b x))
  where
  open import Function.Base using (_∘′_)
  go : ∀ s → join a b (Sum.map f′ g′ (Sum.map f g s)) ≡ join a b s
  go (inj₁ i) = cong (λ z → join a b (inj₁ z)) (hf i)
  go (inj₂ j) = cong (λ z → join a b (inj₂ z)) (hg j)

-- Bijections of Fin a and Fin b act on Fin (a · b).
prodMap : ∀ {a b} → (Fin a → Fin a) → (Fin b → Fin b) → Fin (a ℕ.* b) → Fin (a ℕ.* b)
prodMap {a} {b} f g x = combine (f (proj₁ (remQuot {a} b x))) (g (proj₂ (remQuot {a} b x)))

prodMap-inv : ∀ {a b} (f f′ : Fin a → Fin a) (g g′ : Fin b → Fin b) → (∀ i → f′ (f i) ≡ i) → (∀ j → g′ (g j) ≡ j) →
  ∀ x → prodMap f′ g′ (prodMap f g x) ≡ x
prodMap-inv {a} {b} f f′ g g′ hf hg x =
  trans (cong (λ p → combine (f′ (proj₁ p)) (g′ (proj₂ p))) (FP.remQuot-combine {a} {b} (f (proj₁ (remQuot {a} b x))) (g (proj₂ (remQuot {a} b x)))))
    (trans (cong₂ combine (hf _) (hg _)) (FP.combine-remQuot {a} b x))
  where open P using (cong₂)

pair-cong : ∀ {a b} {f f′ : Fin a → ℕ} {g g′ : Fin b → ℕ} → (∀ i → f i ≡ f′ i) → (∀ j → g j ≡ g′ j) →
  ∀ x → pair f g x ≡ pair f′ g′ x
pair-cong {a} hf hg x = go (splitAt a x)
  where
  go : ∀ s → [ _ , _ ]′ s ≡ [ _ , _ ]′ s
  go (inj₁ i) = hf i
  go (inj₂ j) = hg j

-- The pairwise sums wA a + wB b, indexed by Fin (RA · RB) ≅ Fin RA × Fin RB.
pairwise : ∀ {a b} → (Fin a → ℕ) → (Fin b → ℕ) → Fin (a ℕ.* b) → ℕ
pairwise {a} {b} f g x = f (proj₁ (remQuot {a} b x)) ℕ.+ g (proj₂ (remQuot {a} b x))

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) where

  -- Concatenation of arbitrary presentations presents A ⊕ B.
  dsum-compose : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (dsum A B)) →
    Profile rA RA wA → Profile rB RB wB → Profile r (RA ℕ.+ RB) (pair wA wB)
  dsum-compose r PA PB = go r (Profile.rank-eq PA) (Profile.rank-eq PB) PA PB
    where
    go : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (dsum A B)) → R rA ≡ RA → R rB ≡ RB →
      Profile rA RA wA → Profile rB RB wB → Profile r (RA ℕ.+ RB) (pair wA wB)
    go {wA = wA} {wB} r P.refl P.refl PA PB = profile-reindex π π⁻¹
      (sumMap-inv (pos SA) (rank SA) (pos SB) (rank SB) (rank-pos SA) (rank-pos SB))
      (sumMap-inv (rank SA) (pos SA) (rank SB) (pos SB) (pos-rank SA) (pos-rank SB))
      (profile-cong eq (direct-sum-profile rA rB r))
      where
      SA = Profile.S PA
      SB = Profile.S PB
      π = sumMap (pos SA) (pos SB)
      π⁻¹ = sumMap (rank SA) (rank SB)
      eq : ∀ x → merged rA rB r x ≡ pair wA wB (π x)
      eq x = trans (pair-cong (ord-pos PA) (ord-pos PB) x) (sym (pair-sumMap (pos SA) (pos SB) wA wB x))

  -- The pairwise sums of arbitrary presentations present A ⊗ B.
  kron-compose : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (A ⊗ₘ B)) →
    Profile rA RA wA → Profile rB RB wB → Profile r (RA ℕ.* RB) (pairwise wA wB)
  kron-compose r PA PB = go r (Profile.rank-eq PA) (Profile.rank-eq PB) PA PB
    where
    go : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (A ⊗ₘ B)) → R rA ≡ RA → R rB ≡ RB →
      Profile rA RA wA → Profile rB RB wB → Profile r (RA ℕ.* RB) (pairwise wA wB)
    go {wA = wA} {wB} r P.refl P.refl PA PB = profile-reindex π π⁻¹
      (prodMap-inv (pos SA) (rank SA) (pos SB) (rank SB) (rank-pos SA) (rank-pos SB))
      (prodMap-inv (rank SA) (pos SA) (rank SB) (pos SB) (pos-rank SA) (pos-rank SB))
      (profile-cong eq (kron-profile rA rB r))
      where
      SA = Profile.S PA
      SB = Profile.S PB
      π = prodMap (pos SA) (pos SB)
      π⁻¹ = prodMap (rank SA) (rank SB)
      eq : ∀ x → pair-sums rA rB r x ≡ pairwise wA wB (π x)
      eq x = trans (P.cong₂ ℕ._+_ (ord-pos PA _) (ord-pos PB _))
        (sym (cong (λ z → wA (proj₁ z) ℕ.+ wB (proj₂ z))
          (FP.remQuot-combine {R rA} {R rB} (pos SA (proj₁ (remQuot {R rA} (R rB) x))) (pos SB (proj₂ (remQuot {R rA} (R rB) x))))))
