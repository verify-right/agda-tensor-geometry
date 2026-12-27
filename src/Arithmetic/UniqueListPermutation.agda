{-# OPTIONS --safe --without-K #-}

-- Permutations of duplicate-free lists over a setoid.
--
-- Let S be a setoid.  Two facts about lists without repetition up to ≈ (`Unique`):
--   * `bag⇒↭`:  unique lists with the same members are permutations of each other;
--   * `pairing`: if a unique list L is closed under a fixed-point-free involution f
--     (f (f x) ≈ x, ¬ f x ≈ x), then L ↭ [q , f q | q ∈ Q] for some list Q.
-- Neither needs a decidable equality: the partner of x is found as a member of the tail.
-- The second fact is the combinatorial content of "the pairs {p , p∘τ} partition S_n"
-- in the Garnir relations (James, LNM 682, §7; Fulton, Young Tableaux, §7.4).
module Arithmetic.UniqueListPermutation where

open import Relation.Binary.Bundles using (Setoid)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; n≤1+n; ≤-refl)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as ≡
import Level
import Data.List.Relation.Unary.AllPairs as AP

module _ {a ℓ} (S : Setoid a ℓ) where
  open import Relation.Binary.Properties.Setoid S using (≉-resp₂)
  open Setoid S renaming (Carrier to A; refl to ≈refl; sym to ≈sym; trans to ≈trans)
  import Data.List.Relation.Binary.Permutation.Setoid as Permutation
  open Permutation S using (_↭_; prep; ↭-refl; ↭-sym; ↭-trans)
  import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermProps
  open PermProps S using (shift; xs↭ys⇒|xs|≡|ys|; Any-resp-↭; AllPairs-resp-↭)
  import Data.List.Membership.Setoid as Membership
  open Membership S using (_∈_)
  open import Data.List.Membership.Setoid.Properties using (∈-∃++)
  import Data.List.Membership.Setoid.Properties as MemP
  import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueP
  open import Data.List.Base using (map)
  import Data.List.Relation.Unary.Unique.Setoid as Unique
  open Unique S using (Unique)
  open import Data.List.Relation.Binary.Equality.Setoid S using (≋-refl)

  private
    variable
      x z : A
      L M : List A

  -- members respect ≈
  Any-resp-≈ : x ≈ z → ∀ {L} → x ∈ L → z ∈ L
  Any-resp-≈ e (here p)  = here (≈trans (≈sym e) p)
  Any-resp-≈ e (there p) = there (Any-resp-≈ e p)

  -- members respect ↭
  ∈-↭ : L ↭ M → z ∈ L → z ∈ M
  ∈-↭ p = Any-resp-↭ (λ y≈y' z≈y → ≈trans z≈y y≈y') p

  Unique-↭ : L ↭ M → Unique L → Unique M
  Unique-↭ p = AllPairs-resp-↭ (λ n x → n (≈sym x)) ≉-resp₂ p

  -- an element listed in the head-excluded part is not equivalent to the head
  all-∈ : All (λ w → ¬ x ≈ w) L → z ∈ L → ¬ x ≈ z
  all-∈ (n ∷ ns) (here z≈w)   x≈z = n (≈trans x≈z z≈w)
  all-∈ (n ∷ ns) (there z∈L) x≈z = all-∈ ns z∈L x≈z

  -- removing a member
  remove : x ∈ M → ∃ λ M″ → M ↭ x ∷ M″
  remove x∈M with ∈-∃++ S x∈M
  ... | ys , zs , w , x≈w , eq =
    ys ++ zs , ↭-trans (Permutation.↭-reflexive-≋ S eq) (shift (≈sym x≈w) ys zs)

  -- unique lists with the same members are permutations
  bag⇒↭ : Unique L → Unique M → (∀ {z} → z ∈ L → z ∈ M) → (∀ {z} → z ∈ M → z ∈ L) → L ↭ M
  bag⇒↭ {[]} {[]} _ _ _ _ = ↭-refl
  bag⇒↭ {[]} {m ∷ M} _ _ _ M⊆L with M⊆L (here ≈refl)
  ... | ()
  bag⇒↭ {x ∷ L} {M} (x∉L ∷ uL) uM L⊆M M⊆L with remove (L⊆M (here ≈refl))
  ... | M″ , p = ↭-trans (prep ≈refl (bag⇒↭ uL uM″ L″⊆ M″⊆)) (↭-sym p)
    where
    uxM″ : Unique (_ ∷ M″)
    uxM″ = Unique-↭ p uM
    uM″ : Unique M″
    uM″ = AllPairs.tail uxM″ where import Data.List.Relation.Unary.AllPairs as AllPairs
    x∉M″ : All (λ w → ¬ _ ≈ w) M″
    x∉M″ = AllPairs.head uxM″ where import Data.List.Relation.Unary.AllPairs as AllPairs
    L″⊆ : ∀ {z} → z ∈ L → z ∈ M″
    L″⊆ z∈L with ∈-↭ p (L⊆M (there z∈L))
    ... | here z≈x = ⊥-elim (all-∈ x∉L z∈L (≈sym z≈x))
    ... | there z∈M″ = z∈M″
    M″⊆ : ∀ {z} → z ∈ M″ → z ∈ L
    M″⊆ z∈M″ with M⊆L (∈-↭ (↭-sym p) (there z∈M″))
    ... | here z≈x = ⊥-elim (all-∈ x∉M″ z∈M″ (≈sym z≈x))
    ... | there z∈L = z∈L

  -- a self-map of a unique list that is injective and onto the list permutes it
  map-↭ : ∀ (f : A → A) → (∀ {x y} → x ≈ y → f x ≈ f y) → (∀ {x y} → f x ≈ f y → x ≈ y) →
          Unique L → (∀ {x} → x ∈ L → f x ∈ L) → (∀ {y} → y ∈ L → ∃ λ x → x ∈ L × f x ≈ y) →
          map f L ↭ L
  map-↭ {L} f f-cong f-inj uL into onto =
    bag⇒↭ (UniqueP.map⁺ S S f-inj uL) uL into′ onto′
    where
    into′ : ∀ {z} → z ∈ map f L → z ∈ L
    into′ z∈ with MemP.∈-map⁻ S S z∈
    ... | x , x∈L , z≈fx = Any-resp-≈ (≈sym z≈fx) (into x∈L)
    onto′ : ∀ {z} → z ∈ L → z ∈ map f L
    onto′ z∈L with onto z∈L
    ... | x , x∈L , fx≈z = Any-resp-≈ fx≈z (MemP.∈-map⁺ S S f-cong x∈L)

  -- pairing under a fixed-point-free involution
  module _ (f : A → A)
           (f-cong : ∀ {x y} → x ≈ y → f x ≈ f y)
           (f-inv  : ∀ x → f (f x) ≈ x)
           (f-free : ∀ x → ¬ f x ≈ x) where

    pairs : List A → List A
    pairs = concatMap (λ q → q ∷ f q ∷ [])

    -- f is injective up to ≈
    f-inj : ∀ {x y} → f x ≈ f y → x ≈ y
    f-inj {x} {y} e = ≈trans (≈sym (f-inv x)) (≈trans (f-cong e) (f-inv y))

    -- closed lists
    Closed : List A → Set (a Level.⊔ ℓ)
    Closed L = ∀ {z} → z ∈ L → f z ∈ L

    -- removing the pair {x , f x} from a closed unique list leaves a closed unique list
    reduce : Unique (x ∷ L) → Closed (x ∷ L) →
             ∃ λ M → L ↭ f x ∷ M × Unique M × Closed M
    reduce {x} {L} (x∉L ∷ uL) cl with cl (here ≈refl)
    ... | here fx≈x = ⊥-elim (f-free x fx≈x)
    ... | there fx∈L with remove fx∈L
    ... | M , p = M , p , uM , cl″
      where
      uxM : Unique (f x ∷ M)
      uxM = Unique-↭ p uL
      uM : Unique M
      uM = AP.tail uxM
      fx∉M : All (λ w → ¬ f x ≈ w) M
      fx∉M = AP.head uxM
      M⊆L : ∀ {z} → z ∈ M → z ∈ L
      M⊆L z∈M = ∈-↭ (↭-sym p) (there z∈M)
      cl″ : Closed M
      cl″ {z} z∈M with cl (there (M⊆L z∈M))
      ... | here fz≈x = ⊥-elim (all-∈ fx∉M z∈M (≈sym (≈trans (≈sym (f-inv z)) (f-cong fz≈x))))
      ... | there fz∈L with ∈-↭ p fz∈L
      ...   | here fz≈fx = ⊥-elim (all-∈ x∉L (M⊆L z∈M) (≈sym (f-inj fz≈fx)))
      ...   | there fz∈M = fz∈M

    pairing-fuel : ∀ k (L : List A) → length L ≤ k → Unique L → Closed L →
                   ∃ λ Q → L ↭ pairs Q
    pairing-fuel k [] _ _ _ = [] , ↭-refl
    pairing-fuel (suc k) (x ∷ L) (s≤s len) u cl with reduce u cl
    ... | M , p , uM , clM with pairing-fuel k M len′ uM clM
      where
      len′ : length M ≤ k
      len′ = ≤-trans (n≤1+n _) (≡.subst (_≤ k) (xs↭ys⇒|xs|≡|ys| p) len)
    ... | Q , q = x ∷ Q , prep ≈refl (↭-trans p (prep ≈refl q))

    -- L ↭ [q , f q | q ∈ Q]
    pairing : (L : List A) → Unique L → Closed L → ∃ λ Q → L ↭ pairs Q
    pairing L = pairing-fuel (length L) L ≤-refl
