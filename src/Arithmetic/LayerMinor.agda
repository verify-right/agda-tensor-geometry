{-# OPTIONS --safe --without-K #-}
-- Minors of convex sequences and Lemma 2.3 (LAY-2).
--
-- Windows win a K = (K_{a+m})_m and links lkS T K = (lk K_m T)_m of a
-- convex sequence are convex; minors of minors are minors
-- (lk (lk K T) T′ = lk K (T′ ∪ T) for disjoint T, T′); links and unions of
-- down-sets are down-sets.  Lemma 2.3(b): in a convex sequence of length
-- w + ℓ + w, a face T that occurs among the first w and the last w terms
-- occurs in every middle term, so the middle ℓ terms linked at T form a
-- convex minor.
-- Complexes are Bool-valued predicates on Cube n (decidable membership);
-- a link needs no membership proof since the void link is represented.
module Arithmetic.LayerMinor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _+_)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeWeighted using (Pred; DownClosed; _⊆ᶜ_; ∧-true; true-∧)
open import Arithmetic.CubePartition using (_∪ᶜ_; disj; lkP)
open import Arithmetic.LayerSystem using (Seq; Convex)

win : ∀ {n} → ℕ → Seq n → Seq n
win a K m = K (a + m)

lkS : ∀ {n} → Cube n → Seq n → Seq n
lkS T K m = lkP (K m) T

-- ⋃_{m<t} K_m
any< : ∀ {n} → ℕ → Seq n → Pred n
any< zero    K U = false
any< (suc t) K U = any< t K U ∨ K t U

------------------------------------------------------------------------
-- Windows and links of convex sequences

win-convex : ∀ {n t a len} {K : Seq n} → Convex t K → a + len ≤ t → Convex len (win a K)
win-convex {t = t} {a} {len} {K} cv a+len≤t i i<l j j<l k k<l i<j j<k =
  cv (a + i) (bd i<l) (a + j) (bd j<l) (a + k) (bd k<l) (ℕP.+-monoʳ-< a i<j) (ℕP.+-monoʳ-< a j<k)
  where bd : ∀ {x} → x < len → a + x < t
        bd x<l = ℕP.<-≤-trans (ℕP.+-monoʳ-< a x<l) a+len≤t

lkS-convex : ∀ {n t} {K : Seq n} (T : Cube n) → Convex t K → Convex t (lkS T K)
lkS-convex T cv i i<t j j<t k k<t i<j j<k U hi hk =
  true-∧ (proj₁ (∧-true hi)) (cv i i<t j j<t k k<t i<j j<k (U ∪ᶜ T) (proj₂ (∧-true hi)) (proj₂ (∧-true hk)))

------------------------------------------------------------------------
-- Down-sets

⊆-∪ᶜ : ∀ {n} {U V : Cube n} (T : Cube n) → U ⊆ᶜ V → (U ∪ᶜ T) ⊆ᶜ (V ∪ᶜ T)
⊆-∪ᶜ {zero}  {[]} {[]} [] _ = tt
⊆-∪ᶜ {suc n} {false ∷ U} {false ∷ V} (false ∷ T) h = ⊆-∪ᶜ T h
⊆-∪ᶜ {suc n} {false ∷ U} {false ∷ V} (true ∷ T)  h = ⊆-∪ᶜ T h
⊆-∪ᶜ {suc n} {false ∷ U} {true ∷ V}  (false ∷ T) h = ⊆-∪ᶜ T h
⊆-∪ᶜ {suc n} {false ∷ U} {true ∷ V}  (true ∷ T)  h = ⊆-∪ᶜ T h
⊆-∪ᶜ {suc n} {true ∷ U}  {true ∷ V}  (false ∷ T) h = ⊆-∪ᶜ T h
⊆-∪ᶜ {suc n} {true ∷ U}  {true ∷ V}  (true ∷ T)  h = ⊆-∪ᶜ T h

⊆-disj : ∀ {n} {U V : Cube n} (T : Cube n) → U ⊆ᶜ V → disj V T ≡ true → disj U T ≡ true
⊆-disj {zero}  {[]} {[]} [] _ _ = refl
⊆-disj {suc n} {false ∷ U} {false ∷ V} (t ∷ T) h d = ⊆-disj T h (proj₂ (∧-true d))
⊆-disj {suc n} {false ∷ U} {true ∷ V}  (t ∷ T) h d = ⊆-disj T h (proj₂ (∧-true d))
⊆-disj {suc n} {true ∷ U}  {true ∷ V}  (t ∷ T) h d = d′ (∧-true d)
  where d′ : _ → _
        d′ (a , b) = true-∧ a (⊆-disj T h b)

lkP-down : ∀ {n} {K : Pred n} (T : Cube n) → DownClosed K → DownClosed (lkP K T)
lkP-down T dk U V UV h =
  true-∧ (⊆-disj T UV (proj₁ (∧-true h))) (dk (U ∪ᶜ T) (V ∪ᶜ T) (⊆-∪ᶜ T UV) (proj₂ (∧-true h)))

∨-true : ∀ {a b} → a ∨ b ≡ true → a ≡ true ⊎ b ≡ true
∨-true {true}  {_}    _ = inj₁ refl
∨-true {false} {true} _ = inj₂ refl

true-∨ˡ : ∀ {a} b → a ≡ true → a ∨ b ≡ true
true-∨ˡ b refl = refl

true-∨ʳ : ∀ a {b} → b ≡ true → a ∨ b ≡ true
true-∨ʳ true  refl = refl
true-∨ʳ false refl = refl

-- A union of down-sets is a down-set.
any<-down : ∀ {n} t {K : Seq n} → (∀ m → m < t → DownClosed (K m)) → DownClosed (any< t K)
any<-down zero    dk U V UV ()
any<-down (suc t) {K} dk U V UV h with ∨-true h
... | inj₁ a = true-∨ˡ _ (any<-down t (λ m m<t → dk m (ℕP.m<n⇒m<1+n m<t)) U V UV a)
... | inj₂ b = true-∨ʳ _ (dk t (ℕP.n<1+n t) U V UV b)

-- Every term lies in the union.
any<-intro : ∀ {n} t {K : Seq n} {m} → m < t → ∀ U → K m U ≡ true → any< t K U ≡ true
any<-intro (suc t) {m = m} m<st U h with ℕP.m<1+n⇒m<n∨m≡n m<st
... | inj₁ m<t = true-∨ˡ _ (any<-intro t m<t U h)
... | inj₂ refl = true-∨ʳ _ h

------------------------------------------------------------------------
-- Minors of minors: lk (lk K T) T′ = lk K (T′ ∪ T) when T′ ∩ T = ∅

private
  bl1 : ∀ u t′ t X Y → not (u ∧ (t′ ∨ t)) ∧ (X ∧ Y) ≡ (not (u ∧ t′) ∧ X) ∧ (not (u ∧ t) ∧ Y)
  bl1 false false false false false = refl
  bl1 false false false false true = refl
  bl1 false false false true false = refl
  bl1 false false false true true = refl
  bl1 false false true false false = refl
  bl1 false false true false true = refl
  bl1 false false true true false = refl
  bl1 false false true true true = refl
  bl1 false true false false false = refl
  bl1 false true false false true = refl
  bl1 false true false true false = refl
  bl1 false true false true true = refl
  bl1 false true true false false = refl
  bl1 false true true false true = refl
  bl1 false true true true false = refl
  bl1 false true true true true = refl
  bl1 true false false false false = refl
  bl1 true false false false true = refl
  bl1 true false false true false = refl
  bl1 true false false true true = refl
  bl1 true false true false false = refl
  bl1 true false true false true = refl
  bl1 true false true true false = refl
  bl1 true false true true true = refl
  bl1 true true false false false = refl
  bl1 true true false false true = refl
  bl1 true true false true false = refl
  bl1 true true false true true = refl
  bl1 true true true false false = refl
  bl1 true true true false true = refl
  bl1 true true true true false = refl
  bl1 true true true true true = refl

  bl3 : ∀ u t′ t X Y → not ((u ∨ t′) ∧ t) ∧ (X ∧ Y) ≡ (not (u ∧ t) ∧ X) ∧ (not (t′ ∧ t) ∧ Y)
  bl3 false false false false false = refl
  bl3 false false false false true = refl
  bl3 false false false true false = refl
  bl3 false false false true true = refl
  bl3 false false true false false = refl
  bl3 false false true false true = refl
  bl3 false false true true false = refl
  bl3 false false true true true = refl
  bl3 false true false false false = refl
  bl3 false true false false true = refl
  bl3 false true false true false = refl
  bl3 false true false true true = refl
  bl3 false true true false false = refl
  bl3 false true true false true = refl
  bl3 false true true true false = refl
  bl3 false true true true true = refl
  bl3 true false false false false = refl
  bl3 true false false false true = refl
  bl3 true false false true false = refl
  bl3 true false false true true = refl
  bl3 true false true false false = refl
  bl3 true false true false true = refl
  bl3 true false true true false = refl
  bl3 true false true true true = refl
  bl3 true true false false false = refl
  bl3 true true false false true = refl
  bl3 true true false true false = refl
  bl3 true true false true true = refl
  bl3 true true true false false = refl
  bl3 true true true false true = refl
  bl3 true true true true false = refl
  bl3 true true true true true = refl

  bl2 : ∀ a b k → a ∧ ((b ∧ true) ∧ k) ≡ (a ∧ b) ∧ k
  bl2 false false false = refl
  bl2 false false true = refl
  bl2 false true false = refl
  bl2 false true true = refl
  bl2 true false false = refl
  bl2 true false true = refl
  bl2 true true false = refl
  bl2 true true true = refl

  ∧-idʳ : ∀ b → b ∧ true ≡ b
  ∧-idʳ true  = refl
  ∧-idʳ false = refl

disj-∪ʳ : ∀ {n} (U T T′ : Cube n) → disj U (T′ ∪ᶜ T) ≡ disj U T′ ∧ disj U T
disj-∪ʳ []       []       []        = refl
disj-∪ʳ (u ∷ U) (t ∷ T) (t′ ∷ T′) = trans (cong (not (u ∧ (t′ ∨ t)) ∧_) (disj-∪ʳ U T T′)) (bl1 u t′ t (disj U T′) (disj U T))

disj-∪ˡ : ∀ {n} (U T′ T : Cube n) → disj (U ∪ᶜ T′) T ≡ disj U T ∧ disj T′ T
disj-∪ˡ []       []        []       = refl
disj-∪ˡ (u ∷ U) (t′ ∷ T′) (t ∷ T) = trans (cong (not ((u ∨ t′) ∧ t) ∧_) (disj-∪ˡ U T′ T)) (bl3 u t′ t (disj U T) (disj T′ T))

∪-assoc : ∀ {n} (U T′ T : Cube n) → (U ∪ᶜ T′) ∪ᶜ T ≡ U ∪ᶜ (T′ ∪ᶜ T)
∪-assoc []       []        []       = refl
∪-assoc (u ∷ U) (t′ ∷ T′) (t ∷ T) = cong₂ _∷_ (∨-assoc u t′ t) (∪-assoc U T′ T)
  where ∨-assoc : ∀ a b c → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
        ∨-assoc true  _ _ = refl
        ∨-assoc false _ _ = refl

-- Links compose.
lk-lk : ∀ {n} (K : Pred n) (T T′ : Cube n) → disj T′ T ≡ true → ∀ U →
  lkP (lkP K T) T′ U ≡ lkP K (T′ ∪ᶜ T) U
lk-lk K T T′ d U =
  trans (cong₂ (λ x y → disj U T′ ∧ (x ∧ K y)) (trans (disj-∪ˡ U T′ T) (cong (disj U T ∧_) d)) (∪-assoc U T′ T))
        (trans (cong (disj U T′ ∧_) (cong (_∧ K (U ∪ᶜ (T′ ∪ᶜ T))) (∧-idʳ (disj U T))))
               (trans (cong (λ x → disj U T′ ∧ (x ∧ K (U ∪ᶜ (T′ ∪ᶜ T)))) refl) (trans (bl2′ (disj U T′) (disj U T) (K (U ∪ᶜ (T′ ∪ᶜ T)))) (cong (_∧ K (U ∪ᶜ (T′ ∪ᶜ T))) (sym (disj-∪ʳ U T T′))))))
  where bl2′ : ∀ a b k → a ∧ (b ∧ k) ≡ (a ∧ b) ∧ k
        bl2′ true  b k = refl
        bl2′ false b k = refl

------------------------------------------------------------------------
-- Lemma 2.3(b)

-- A convex sequence of length w + ℓ + w; T occurs among the first w and last w terms.
middle-has : ∀ {n w len} {K : Seq n} → Convex (w + len + w) K → ∀ (T : Cube n) →
  (∃ λ i → i < w × K i T ≡ true) → (∃ λ k → w + len ≤ k × k < w + len + w × K k T ≡ true) →
  ∀ m → m < len → K (w + m) T ≡ true
middle-has {w = w} {len} {K} cv T (i , i<w , ki) (k , w+len≤k , k<t , kk) m m<l =
  cv i (bound i<w) (w + m) (mid) k k<t (ℕP.<-≤-trans i<w (ℕP.m≤m+n w m)) (ℕP.<-≤-trans (ℕP.+-monoʳ-< w m<l) w+len≤k) T ki kk
  where
  bound : ∀ {x} → x < w → x < w + len + w
  bound x<w = ℕP.<-≤-trans x<w (ℕP.≤-trans (ℕP.m≤m+n w len) (ℕP.m≤m+n (w + len) w))
  mid : w + m < w + len + w
  mid = ℕP.<-≤-trans (ℕP.+-monoʳ-< w m<l) (ℕP.m≤m+n (w + len) w)

-- The middle ℓ terms linked at T form a convex minor (a convex sequence of
-- down-sets whose union is again a down-set).
lemma-2-3 : ∀ {n w len} {K : Seq n} → Convex (w + len + w) K → ∀ (T : Cube n) →
  (∃ λ i → i < w × K i T ≡ true) → (∃ λ k → w + len ≤ k × k < w + len + w × K k T ≡ true) →
  (∀ m → m < len → K (w + m) T ≡ true) × Convex len (win w (lkS T K))
lemma-2-3 {w = w} {len} {K} cv T L R =
  middle-has cv T L R ,
  win-convex {a = w} {K = lkS T K} (lkS-convex T cv) (ℕP.m≤m+n (w + len) w)
  where _ = len

-- The union of the linked terms lies in the link of the union.
link-union : ∀ {n t m} {K : Seq n} (T : Cube n) → m < t → ∀ U →
  lkP (K m) T U ≡ true → lkP (any< t K) T U ≡ true
link-union {t = t} T m<t U h =
  true-∧ (proj₁ (∧-true h)) (any<-intro t m<t (U ∪ᶜ T) (proj₂ (∧-true h)))
