{-# OPTIONS --safe --without-K #-}
-- Finite enumeration of standard Young tableaux and the cardinality link  cnt n ν = |SYT n ν|.
--
-- `enum-SYT n ν` lists the growth paths of `Arithmetic.YoungDiagram.SYT n ν`.  It is built by the branching rule
-- (`syt-branch`): a tableau with n+1 boxes is a pair (removable corner k, tableau of the smaller shape), so its list is the
-- concatenation over k of the lists of the smaller shapes (`sigma-enum`), transported along the inverse bijection
-- `syt-branch⁻¹`.  Three theorems follow by induction on n, using the laws `syt-branch-η` and `syt-branch-ε`:
--   * `enum-SYT-complete`   every tableau occurs in the list;
--   * `enum-SYT-unique`     the list has no repetitions;
--   * `enum-SYT-length`     its length is `cnt n ν`.
-- Together the first two say that every tableau occurs exactly once, so `cnt n ν` is the cardinality of `SYT n ν`.
-- The only extra fact needed is that `Corner ν k` has at most one proof (`corner-irrelevant`).
--
-- Not covered (next step): the splitting of the tableaux of a shape with n+m boxes at step m into a tableau of size m and a
-- skew continuation.  Reference for the recursion: Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10.

module Arithmetic.SYTEnumeration where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (≤-irrelevant; ≤-refl; _≤?_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.Properties using (length-++; length-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-map⁻; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.All as AllL
import Data.List.Relation.Unary.Unique.Propositional.Properties as U
open import Data.List.Relation.Binary.Disjoint.Propositional using (Disjoint)
open import Axiom.UniquenessOfIdentityProofs using (UIP; module Constant⇒UIP)
open import Data.Product.Properties using (,-injectiveʳ-UIP)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec) renaming (_∷_ to _∷ᵛ_)
open import Data.Vec.Relation.Unary.All as All using (all?)
open import Data.Vec.Relation.Unary.All.Properties using ()
open import Relation.Nullary using (Dec; yes; no; contradiction)
open import Relation.Nullary.Decidable using (dec-yes-irr)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; _≢_)
open import Data.Nat.Properties using (_≟_; ≡-irrelevant)

open import Arithmetic.YoungDiagram
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using () renaming (sum to ∑)

private variable
  a n : ℕ

------------------------------------------------------------------------
-- Corners are proof-irrelevant

corner-irrelevant : ∀ {ν : Vec ℕ a} {k : Fin a} (c c′ : Corner ν k) → c ≡ c′
corner-irrelevant here-last here-last = refl
corner-irrelevant (here p) (here q) = cong here (≤-irrelevant p q)
corner-irrelevant (there c) (there c′) = cong there (corner-irrelevant c c′)

------------------------------------------------------------------------
-- Enumeration

shift : ∀ {m} {P : Fin (suc m) → Set} → Σ (Fin m) (λ k → P (suc k)) → Σ (Fin (suc m)) P
shift (k , x) = suc k , x

-- Pairs (k , x) with x in the list of the k-th fibre, k ranging over Fin m.
sigma-enum : ∀ m {P : Fin m → Set} → (∀ k → List (P k)) → List (Σ (Fin m) P)
sigma-enum zero    es = []
sigma-enum (suc m) es = map (zero ,_) (es zero) ++ map shift (sigma-enum m (λ k → es (suc k)))

-- Fibre of a branching step over k: empty unless k is a corner.
module _ (enum : ∀ {m} (ν : Partition m) → List (SYT n ν)) where

  term-enum : (ν : Partition a) (k : Fin a) → Dec (Corner (rows ν) k) →
    List (Σ (Corner (rows ν) k) λ c → SYT n (remove ν c))
  term-enum ν k (yes c) = map (c ,_) (enum (remove ν c))
  term-enum ν k (no _)  = []

mutual
  enum-SYT : ∀ n (ν : Partition a) → List (SYT n ν)
  enum-SYT zero    ν with all? (λ x → x ≟ 0) (rows ν)
  ... | yes z = nil z ∷ []
  ... | no  _ = []
  enum-SYT (suc n) ν = map (syt-branch⁻¹ ν) (sigma-enum _ (fibres n ν))

  fibres : ∀ n (ν : Partition a) k → List (Σ (Corner (rows ν) k) λ c → SYT n (remove ν c))
  fibres n ν k = term-enum (enum-SYT n) ν k (corner? (rows ν) k)

------------------------------------------------------------------------
-- Length

length-sigma-enum : ∀ m {P : Fin m → Set} (es : ∀ k → List (P k)) (f : Fin m → ℕ) →
  (∀ k → length (es k) ≡ f k) → length (sigma-enum m es) ≡ ∑ f
length-sigma-enum zero    es f h = refl
length-sigma-enum (suc m) es f h =
  trans (length-++ (map (zero ,_) (es zero)))
    (trans (cong₂ _+_ (trans (length-map _ (es zero)) (h zero))
             (trans (length-map _ (sigma-enum m _)) (length-sigma-enum m _ (λ k → f (suc k)) (λ k → h (suc k)))))
           refl)

length-term-enum : ∀ n (ν : Partition a) k (d : Dec (Corner (rows ν) k)) →
  (∀ {m} (μ : Partition m) → length (enum-SYT n μ) ≡ cnt n μ) →
  length (term-enum (enum-SYT n) ν k d) ≡ cnt-term n ν k d
length-term-enum n ν k (yes c) ih = trans (length-map _ (enum-SYT n (remove ν c))) (ih (remove ν c))
length-term-enum n ν k (no _)  ih = refl

enum-SYT-length : ∀ n (ν : Partition a) → length (enum-SYT n ν) ≡ cnt n ν
enum-SYT-length zero ν with all? (λ x → x ≟ 0) (rows ν)
... | yes _ = refl
... | no  _ = refl
enum-SYT-length (suc n) ν =
  trans (length-map (syt-branch⁻¹ ν) (sigma-enum _ (fibres n ν)))
    (length-sigma-enum _ (fibres n ν) (λ k → cnt-term n ν k (corner? (rows ν) k))
      (λ k → length-term-enum n ν k (corner? (rows ν) k) (λ μ → enum-SYT-length n μ)))

------------------------------------------------------------------------
-- Completeness

sigma-enum-complete : ∀ m {P : Fin m → Set} (es : ∀ k → List (P k)) (k : Fin m) {x : P k} →
  x ∈ es k → (k , x) ∈ sigma-enum m es
sigma-enum-complete (suc m) es zero    h = ∈-++⁺ˡ (∈-map⁺ (zero ,_) h)
sigma-enum-complete (suc m) es (suc k) h =
  ∈-++⁺ʳ _ (∈-map⁺ shift (sigma-enum-complete m (λ j → es (suc j)) k h))

term-enum-complete : ∀ n (ν : Partition a) {k} (d : Dec (Corner (rows ν) k)) (c : Corner (rows ν) k)
  (t : SYT n (remove ν c)) → (∀ {m} (μ : Partition m) (s : SYT n μ) → s ∈ enum-SYT n μ) →
  (c , t) ∈ term-enum (enum-SYT n) ν _ d
term-enum-complete n ν (yes c′) c t ih with corner-irrelevant c′ c
... | refl = ∈-map⁺ (c ,_) (ih (remove ν c) t)
term-enum-complete n ν (no ¬c)  c t ih = contradiction c ¬c

enum-SYT-complete : ∀ n (ν : Partition a) (t : SYT n ν) → t ∈ enum-SYT n ν
enum-SYT-complete zero (ν) (nil z) with all? (λ x → x ≟ 0) (rows ν)
... | yes z′ = here (cong nil (All.irrelevant ≡-irrelevant z z′))
... | no ¬z  = contradiction z ¬z
enum-SYT-complete (suc n) ν (grow {k = k} c t) =
  ∈-map⁺ (syt-branch⁻¹ ν) {x = k , c , t}
    (sigma-enum-complete _ _ k (term-enum-complete n ν (corner? (rows ν) k) c t (λ μ s → enum-SYT-complete n μ s)))

------------------------------------------------------------------------
-- Uniqueness

private
  inj-zero : ∀ {m} {P : Fin (suc m) → Set} {x y : P zero} → _≡_ {A = Σ (Fin (suc m)) P} (zero , x) (zero , y) → x ≡ y
  inj-zero refl = refl

  single-unique : ∀ {A : Set} (x : A) → Unique (x ∷ [])
  single-unique x = AP._∷_ AllL.[] AP.[]

  -- Corners have at most one proof, hence at most one proof of equality (Hedberg-style, from a constant endomap on ≡).
  corner-uip : ∀ {ν : Vec ℕ a} {k : Fin a} → UIP (Corner ν k)
  corner-uip {ν = ν} {k} = CU.≡-irrelevant
    where module CU = Constant⇒UIP {A = Corner ν k} (λ {x} {y} _ → corner-irrelevant x y) (λ _ _ → refl)

  inj-pair : ∀ {A : Set} {B : A → Set} (c : A) {x y : B c} → UIP A → _≡_ {A = Σ A B} (c , x) (c , y) → x ≡ y
  inj-pair c u e = ,-injectiveʳ-UIP u e

sigma-enum-unique : ∀ m {P : Fin m → Set} (es : ∀ k → List (P k)) → (∀ k → Unique (es k)) →
  Unique (sigma-enum m es)
sigma-enum-unique zero    es u = AP.[]
sigma-enum-unique (suc m) {P} es u =
  U.++⁺ (U.map⁺ (λ e → inj-zero e) (u zero))
        (U.map⁺ (λ {x} {y} e → inj-suc {x} {y} e) (sigma-enum-unique m (λ k → es (suc k)) (λ k → u (suc k))))
        (λ {v} pq → disj {v} pq)
  where
    inj-suc : ∀ {x y : Σ (Fin m) (λ k → P (suc k))} → shift {P = P} x ≡ shift y → x ≡ y
    inj-suc {_ , _} {_ , _} refl = refl
    disj : Disjoint {A = Σ (Fin (suc m)) P} (map (zero ,_) (es zero)) (map shift (sigma-enum m (λ k → es (suc k))))
    disj {v} (p , q) with ∈-map⁻ (zero ,_) p | ∈-map⁻ shift q
    ... | _ , _ , e₁ | (_ , _) , _ , e₂ with trans (sym e₁) e₂
    ... | ()

term-enum-unique : ∀ n (ν : Partition a) {k} (d : Dec (Corner (rows ν) k)) →
  (∀ {m} (μ : Partition m) → Unique (enum-SYT n μ)) → Unique (term-enum (enum-SYT n) ν k d)
term-enum-unique n ν (yes c) ih = U.map⁺ (λ e → inj-pair c corner-uip e) (ih (remove ν c))
term-enum-unique n ν (no _)  ih = AP.[]

enum-SYT-unique : ∀ n (ν : Partition a) → Unique (enum-SYT n ν)
enum-SYT-unique zero ν with all? (λ x → x ≟ 0) (rows ν)
... | yes z = single-unique (nil z)
... | no  _ = AP.[]
enum-SYT-unique (suc n) ν =
  U.map⁺ inj (sigma-enum-unique _ (fibres n ν) (λ k → term-enum-unique n ν (corner? (rows ν) k) (λ μ → enum-SYT-unique n μ)))
  where
    inj : ∀ {x y} → syt-branch⁻¹ ν x ≡ syt-branch⁻¹ ν y → x ≡ y
    inj {x} {y} e = trans (sym (syt-branch-ε ν x)) (trans (cong (syt-branch ν) e) (syt-branch-ε ν y))
