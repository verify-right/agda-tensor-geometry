{-# OPTIONS --safe --without-K #-}
-- Exact restriction criterion for integer diagonal matrices.
--
-- For exponent lists `as` (target) and `S` (source) and an integer base p ≥ 2, the following are equivalent:
--   (1) cumulative domination: cum as k ≤ cum S k for every precision k, where cum counts exponents < k;
--   (2) diag(p^as) = L · diag(p^S) · R for some integer matrices L, R.
-- (1) ⇒ (2): `Arithmetic.HallGeneral.hall′` gives a divisibility matching, `Arithmetic.MatchingInjection` turns
-- it into an injection σ of positions with S[σ i] ≤ as[i], and `Arithmetic.DiagonalSufficiency` builds L, R.
-- (2) ⇒ (1): `Arithmetic.DiagonalNecessity` (primitive kernel vectors; no structure theory of modules).
-- This is a statement for integer bases ≥ 2; it is not a theorem about general discrete valuation rings.
module Arithmetic.DiagonalCriterion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _<ᵇ_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (Bool)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Finite.Enum
import Finite.Partition as FP
open import Arithmetic.Profile using (cum; ind)
open import Arithmetic.HallGeneral using (_⇝′_; hall′)
open import Arithmetic.MatchingInjection using (Assign; assign; nth)
open import Arithmetic.DeterminantBudget using (sumN; enum-count)
open import Arithmetic.DiagonalNecessity using (pw; T; necessity)
import Arithmetic.DiagonalSufficiency as Suff

-- cum over a list is the Fin-indexed count of lookup.
cum-lookup : ∀ xs k → cum xs k ≡ sumN (λ (i : Fin (length xs)) → ind (lookup xs i) k)
cum-lookup [] k = refl
cum-lookup (x ∷ xs) k = cong (λ z → Arithmetic.Profile.ind x k ℕ.+ z) (cum-lookup xs k)

nth-lookup : ∀ xs (i : Fin (length xs)) → nth xs (toℕ i) ≡ just (lookup xs i)
nth-lookup (x ∷ xs) Data.Fin.Base.zero = refl
nth-lookup (x ∷ xs) (Data.Fin.Base.suc i) = nth-lookup xs i

-- ind a k = [a < k] agrees with the Boolean test used by `necessity`.
cum-enum : ∀ xs k → cum xs k ≡ Enumeration.n (enum (λ (i : Fin (length xs)) → lookup xs i <ᵇ k))
cum-enum xs k = trans (cum-lookup xs k) (enum-count (λ (i : Fin (length xs)) → lookup xs i <ᵇ k))

-- (2) ⇒ (1).
necessary : ∀ (p′ : ℕ) (as S : List ℕ) (L : Matrix (length as) (length S)) (R : Matrix (length S) (length as)) →
  (∀ i → T (suc (suc p′)) (lookup S) L R i i ≡ pw (suc (suc p′)) (lookup as i)) →
  (∀ i i′ → i ≢ i′ → T (suc (suc p′)) (lookup S) L R i i′ ≡ ℤ.+ 0) →
  ∀ k → cum as k ≤ cum S k
necessary p′ as S L R diag offd k =
  E.subst₂ _≤_ (sym (cum-enum as k)) (sym (cum-enum S k)) (necessity p′ (lookup as) (lookup S) L R diag offd k)

-- (1) ⇒ (2).
module Sufficient (p′ : ℕ) (as S : List ℕ) (dom : ∀ k → cum as k ≤ cum S k) where
  A : Assign as S
  A = assign (hall′ (length as) as S NP.≤-refl dom)

  σF : Fin (length as) → Fin (length S)
  σF i = fromℕ< (Assign.range A (toℕ i) (FinP.toℕ<n i))

  σF-inj : ∀ {i j} → σF i ≡ σF j → i ≡ j
  σF-inj {i} {j} e = FinP.toℕ-injective (Assign.inj A (toℕ i) (toℕ j) (FinP.toℕ<n i) (FinP.toℕ<n j)
    (trans (sym (FinP.toℕ-fromℕ< (Assign.range A (toℕ i) (FinP.toℕ<n i))))
           (trans (cong toℕ e) (FinP.toℕ-fromℕ< (Assign.range A (toℕ j) (FinP.toℕ<n j))))))

  just-inj : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  σF-dec : ∀ i → lookup S (σF i) ≤ lookup as i
  σF-dec i with Assign.dec A (toℕ i) (lookup as i) (nth-lookup as i)
  ... | y , hy , yx = E.subst (_≤ lookup as i)
        (just-inj (trans (sym hy) (trans (cong (nth S) (sym (FinP.toℕ-fromℕ< (Assign.range A (toℕ i) (FinP.toℕ<n i))))) (nth-lookup S (σF i)))))
        yx

  -- The restriction certificate: diag(p^as) = L · diag(p^S) · R.
  L : Matrix (length as) (length S)
  L = Suff.L (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec

  R : Matrix (length S) (length as)
  R = Suff.R (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec

  diagonal : ∀ i → T (suc (suc p′)) (lookup S) L R i i ≡ pw (suc (suc p′)) (lookup as i)
  diagonal = Suff.diagonal (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec

  off-diagonal : ∀ i i′ → i ≢ i′ → T (suc (suc p′)) (lookup S) L R i i′ ≡ ℤ.+ 0
  off-diagonal = Suff.off-diagonal (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec

  -- Pointwise description of L and R, used to transport the criterion to tensors of higher order.
  L-off : ∀ i j → j ≢ σF i → L i j ≡ ℤ.+ 0
  L-off i j ne = Suff.when-diff (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec (σF i) j _ (λ e → ne (sym e))

  L-on : ∀ i → L i (σF i) ℤ.* pw (suc (suc p′)) (lookup S (σF i)) ≡ pw (suc (suc p′)) (lookup as i)
  L-on i = trans (cong (λ z → z ℤ.* pw (suc (suc p′)) (lookup S (σF i)))
                       (Suff.when-same (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec (σF i) _))
                 (Suff.exponent (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec i)

  R-on : ∀ i → R (σF i) i ≡ ℤ.+ 1
  R-on i = Suff.when-same (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec (σF i) (ℤ.+ 1)

  R-off : ∀ j i → j ≢ σF i → R j i ≡ ℤ.+ 0
  R-off j i ne = Suff.when-diff (suc (suc p′)) (lookup as) (lookup S) σF σF-inj σF-dec (σF i) j (ℤ.+ 1) (λ e → ne (sym e))

-- Copy cost. r copies of the source profile `S` is `rep r S`, with cum (rep r S) k = r · cum S k, so
-- cum as k ≤ r · cum S k for all k (`as ⊴[ r ] S`) is the criterion for restricting from r copies of diag(p^S).
open import Arithmetic.Matching using (rep; cum-rep)
open import Arithmetic.Domination using (_⊴[_]_)

copies⇒dominates : ∀ r (as S : List ℕ) → (∀ k → cum as k ≤ cum (rep r S) k) → as ⊴[ r ] S
copies⇒dominates r as S h k = E.subst (cum as k ≤_) (cum-rep r S k) (h k)

dominates⇒copies : ∀ r (as S : List ℕ) → as ⊴[ r ] S → ∀ k → cum as k ≤ cum (rep r S) k
dominates⇒copies r as S h k = E.subst (cum as k ≤_) (sym (cum-rep r S k)) (h k)
