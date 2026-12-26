{-# OPTIONS --safe --without-K #-}
-- The list of all standard tableaux of shape a × k, and the invariant tensors of order k·a.
--
-- Standard tableaux of shape a × k correspond to balanced lattice words of length k·a:
--   * `rho-balanced`, `rho-lattice`: ρ_t is a balanced lattice word for every standard tableau t. Proof: ρ_t is the leading
--     word of the polytabloid v_t, which is killed by e_ij for i ≠ j (`Tensor.InvariantReconstruct`);
--   * `Arithmetic.LatticeWord.tableau` is the converse.
-- Testing all a^(k·a) words gives the list `standardTableaux a k`. No two of its members have the same entries (`distinct`) and
-- every standard tableau has the entries of a member (`complete`). So the standard polytabloid basis and the reconstruction
-- hold without a list as hypothesis (`module Standard`):
--   * `invariant⇒span`: an integer tensor fixed by SL_a(ℤ) is an integral combination of polytabloids;
--   * `invariant?`: invariance of a given integer tensor is decidable.
-- The enumeration is a specification, not an efficient algorithm.
-- References: W. Fulton, Young Tableaux, §5.3 (Yamanouchi words) and §8.1; G. D. James, LNM 682, §8.
module Arithmetic.StandardTableauList where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; _<_)
open import Data.Fin.Properties using (all?; _<?_; toℕ-fromℕ<; suc-injective)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (map′; _×?_; _→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Tensor.WordBasis using (Word; wix; wenum; wenum-wix; wix-wenum)
open import Tensor.SpechtColumns using (size)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.PolytabloidInvariant using (Killed; fixed⇒killed; polytabloid-fixed; det-unip)
open import Tensor.InvariantReconstruct using (killed⇒equal; equal⇒balanced; leading-lattice; rho-cong; module Reconstruction)
open import Arithmetic.LatticeWord using (letter; pre; Lattice; Balanced; tableau; rho-tableau)
open import Arithmetic.SpechtVector using (rect; rho; v; v-pivot)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; _≈π_; rho-injective)
open import Arithmetic.SpechtLeading using (_<ˡ_; <ˡ⇒rank<; lex-le)
open import Arithmetic.SpechtStandardBasis using (InSpan; module Basis)

------------------------------------------------------------------------
-- The word of a standard tableau

polytabloid-killed : ∀ a k t → Killed (v a k t)
polytabloid-killed a k t = fixed⇒killed (λ i j ne s → polytabloid-fixed _ (det-unip i j ne s) k t)

module _ {a k : ℕ} (t : StdTab a k) where
  private
    ρ = rho a k (tab t)

    pivot≢0 : ¬ v a k (tab t) ρ ≡ + 0
    pivot≢0 e with trans (sym (v-pivot a k (tab t))) e
    ... | ()

    below-pivot : ∀ u → u <ˡ ρ → v a k (tab t) u ≡ + 0
    below-pivot u u<ρ with v a k (tab t) u Z.≟ + 0
    ... | yes z = z
    ... | no nz with lex-le a k (tab t) (col-inc t) u nz
    ... | inj₁ ρ≡u = ⊥-elim (NP.<-irrefl refl (<ˡ⇒rank< (subst (u <ˡ_) ρ≡u u<ρ)))
    ... | inj₂ ρ<u = ⊥-elim (NP.<-asym (<ˡ⇒rank< u<ρ) (<ˡ⇒rank< ρ<u))

  rho-balanced : Balanced k ρ
  rho-balanced = equal⇒balanced {a} {k} ρ (killed⇒equal (polytabloid-killed a k (tab t)) ρ pivot≢0)

  rho-lattice : Lattice ρ
  rho-lattice = leading-lattice (polytabloid-killed a k (tab t)) ρ pivot≢0 below-pivot

------------------------------------------------------------------------
-- Deciding the two conditions

-- Beyond the length of the word a prefix is the whole word.
pre-cap : ∀ {a n} (r : Fin a) (w : Vec (Fin a) n) j → pre r w (j ⊓ n) ≡ pre r w j
pre-cap r [] j = refl
pre-cap r (c ∷ w) zero = refl
pre-cap r (c ∷ w) (suc j) = cong (letter c r ℕ.+_) (pre-cap r w j)

balanced? : ∀ {a n} k (w : Vec (Fin a) n) → Dec (Balanced k w)
balanced? {n = n} k w = all? (λ r → pre r w n NP.≟ k)

lattice? : ∀ {a n} (w : Vec (Fin a) n) → Dec (Lattice w)
lattice? {n = n} w = map′ extend (λ h r r′ r<r′ j → h r r′ r<r′ (toℕ j))
  (all? (λ r → all? (λ r′ → (r <? r′) →? all? (λ (j : Fin (suc n)) → pre r′ w (toℕ j) NP.≤? pre r w (toℕ j)))))
  where
  extend : (∀ r r′ → r < r′ → ∀ (j : Fin (suc n)) → pre r′ w (toℕ j) ℕ.≤ pre r w (toℕ j)) → Lattice w
  extend h r r′ r<r′ j = subst₂ ℕ._≤_ (capped r′) (capped r) (h r r′ r<r′ (fromℕ< bound))
    where
    bound : j ⊓ n ℕ.< suc n
    bound = ℕ.s≤s (NP.m⊓n≤n j n)
    capped : ∀ s → pre s w (toℕ (fromℕ< bound)) ≡ pre s w j
    capped s = trans (cong (pre s w) (toℕ-fromℕ< bound)) (pre-cap s w j)

------------------------------------------------------------------------
-- The enumeration

module _ (a k : ℕ) where
  private
    d = size (rect a k)

  Good : Word a d → Set
  Good w = Balanced k w × Lattice w

  good? : ∀ w → Dec (Good w)
  good? w = balanced? k w ×? lattice? w

  -- The tableaux of the good words among f 0, f 1, …
  add : ∀ w → Dec (Good w) → List (StdTab a k) → List (StdTab a k)
  add w (yes (b , l)) ts = tableau a k w b l ∷ ts
  add w (no _) ts = ts

  select : ∀ {n} → (Fin n → Word a d) → List (StdTab a k)
  select {zero} f = []
  select {suc n} f = add (f zero) (good? (f zero)) (select (λ i → f (suc i)))

  private
    add-all : ∀ {P : StdTab a k → Set} {w ts} (g : Dec (Good w)) → (∀ t → rho a k (tab t) ≡ w → P t) → All P ts → All P (add w g ts)
    add-all {w = w} (yes (b , l)) p ps = p _ (rho-tableau a k w b l) ∷ ps
    add-all (no _) p ps = ps

    select-word : ∀ {n} (f : Fin n → Word a d) → All (λ t → Σ (Fin n) (λ i → rho a k (tab t) ≡ f i)) (select f)
    select-word {zero} f = []
    select-word {suc n} f = add-all (good? (f zero)) (λ t e → zero , e)
      (All.map (λ (i , e) → suc i , e) (select-word (λ i → f (suc i))))

    select-distinct : ∀ {n} (f : Fin n → Word a d) → (∀ i j → f i ≡ f j → i ≡ j) → AllPairs (λ s t → ¬ s ≈π t) (select f)
    select-distinct {zero} f inj = []
    select-distinct {suc n} f inj = go (good? (f zero))
      where
      rest : AllPairs (λ s t → ¬ s ≈π t) (select (λ i → f (suc i)))
      rest = select-distinct (λ i → f (suc i)) (λ i j e → suc-injective (inj (suc i) (suc j) e))
      go : ∀ g → AllPairs (λ s t → ¬ s ≈π t) (add (f zero) g (select (λ i → f (suc i))))
      go (no _) = rest
      go (yes (b , l)) = All.map (λ {t} (i , e) same → absurd i (trans (sym (rho-tableau a k (f zero) b l)) (trans (rho-cong (tableau a k (f zero) b l) t same) e)))
          (select-word (λ i → f (suc i))) ∷ rest
        where
        absurd : ∀ i → ¬ f zero ≡ f (suc i)
        absurd i e with inj zero (suc i) e
        ... | ()

    select-complete : ∀ {n} (f : Fin n → Word a d) i → Good (f i) → Any (λ t → rho a k (tab t) ≡ f i) (select f)
    select-complete {suc n} f zero good = go (good? (f zero))
      where
      go : ∀ g → Any (λ t → rho a k (tab t) ≡ f zero) (add (f zero) g (select (λ i → f (suc i))))
      go (yes (b , l)) = here (rho-tableau a k (f zero) b l)
      go (no bad) = ⊥-elim (bad good)
    select-complete {suc n} f (suc i) good = go (good? (f zero))
      where
      later : Any (λ t → rho a k (tab t) ≡ f (suc i)) (select (λ i → f (suc i)))
      later = select-complete (λ i → f (suc i)) i good
      go : ∀ g → Any (λ t → rho a k (tab t) ≡ f (suc i)) (add (f zero) g (select (λ i → f (suc i))))
      go (yes _) = there later
      go (no _) = later

  standardTableaux : List (StdTab a k)
  standardTableaux = select (wenum d)

  distinct : AllPairs (λ s t → ¬ s ≈π t) standardTableaux
  distinct = select-distinct (wenum d) (λ i j e → trans (sym (wix-wenum d i)) (trans (cong wix e) (wix-wenum d j)))

  complete : ∀ s → Any (s ≈π_) standardTableaux
  complete s = Any.map (λ {t} e → rho-injective s t (sym (trans e word)))
    (select-complete (wenum d) (wix ρ) (subst Good (sym word) (rho-balanced s , rho-lattice s)))
    where
    ρ = rho a k (tab s)
    word : wenum d (wix ρ) ≡ ρ
    word = wenum-wix ρ

------------------------------------------------------------------------
-- The basis and the reconstruction without hypotheses

module Standard (a k : ℕ) where

  open Basis a k (standardTableaux a k) (distinct a k) (complete a k) public
  open Reconstruction a k (standardTableaux a k) (distinct a k) (complete a k) public

  invariant⇒span : ∀ {x} → (∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w) → InSpan a k x
  invariant⇒span fixed = certified⇒span (invariant⇒certified fixed)
