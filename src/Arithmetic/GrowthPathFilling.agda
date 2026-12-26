{-# OPTIONS --safe --without-K #-}
-- Growth paths and standard fillings of a Young diagram.
--
-- A growth path t : SYT n ν (`Arithmetic.YoungDiagram`) lists the removable corners of ν from the last box to the first.  It
-- fills the box (r, j), row r and column j < ν_r, with the number of steps that precede it (`entry`); the last box gets n − 1.
-- A function E on boxes is a standard filling of ν with n entries (`IsFilling`) if it is a bijection from the boxes of ν to
-- 0, …, n − 1 and increases along rows and down columns.
--
-- Results, for every partition ν.
--   * `filling`:      the entries of a growth path are a standard filling.
--   * `build`, `entry-build`:  every standard filling is the filling of a growth path.
--   * `unique`:       a growth path is determined by its entries.
-- So growth paths and standard fillings, compared box by box, are in bijection.
-- `Arithmetic.GrowthPathExchange` shows that legal swaps of paths are exchanges of consecutive entries.
--
-- Proof of `build`.  The box with the entry n − 1 has no box to its right or below, so it is a removable corner; remove it.
-- Reference: B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §2.8 and §3.10.
module Arithmetic.GrowthPathFilling where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Arithmetic.YoungDiagram
open import Arithmetic.SYTConnect using (Corner-irrelevant; all-zero-irrelevant)

private variable
  a n : ℕ

------------------------------------------------------------------------
-- Boxes of a shape and of the shape without a corner

decreasing-lookup : ∀ {ν : Vec ℕ a} → Decreasing ν → ∀ {r s} → r Fin.< s → lookup ν s ≤ lookup ν r
decreasing-lookup {ν = x ∷ y ∷ ν} (h ∷ d) {zero} {suc zero} _ = h
decreasing-lookup {ν = x ∷ y ∷ ν} (h ∷ d) {zero} {suc (suc s)} _ = NP.≤-trans (decreasing-lookup d {zero} {suc s} (s≤s z≤n)) h
decreasing-lookup {ν = x ∷ y ∷ ν} (h ∷ d) {suc r} {suc s} (s≤s lt) = decreasing-lookup d lt
decreasing-lookup [-] {zero} {zero} ()

-- The column of the last box of row k.
end : Vec ℕ a → Fin a → ℕ
end ν k = lookup (dec ν k) k

dec-same : ∀ {ν : Vec ℕ a} {k} → Corner ν k → lookup ν k ≡ suc (end ν k)
dec-same here-last = refl
dec-same (here _) = refl
dec-same (there c) = dec-same c

dec-other : ∀ (ν : Vec ℕ a) {k r} → ¬ r ≡ k → lookup (dec ν k) r ≡ lookup ν r
dec-other (x ∷ ν) {zero} {zero} ne = ⊥-elim (ne refl)
dec-other (x ∷ ν) {zero} {suc r} ne = refl
dec-other (x ∷ ν) {suc k} {zero} ne = refl
dec-other (x ∷ ν) {suc k} {suc r} ne = dec-other ν (λ e → ne (cong suc e))

module _ {ν : Vec ℕ a} {k : Fin a} (c : Corner ν k) where

  end-in : end ν k < lookup ν k
  end-in = NP.≤-reflexive (sym (dec-same c))

  -- A box of ν is the corner or a box of the smaller shape.
  place : ∀ {r j} → j < lookup ν r → (r ≡ k × j ≡ end ν k) ⊎ j < lookup (dec ν k) r
  place {r} {j} lt = go (r ≟ k)
    where
    go : Dec (r ≡ k) → (r ≡ k × j ≡ end ν k) ⊎ j < lookup (dec ν k) r
    go (no ne) = inj₂ (subst (j <_) (sym (dec-other ν ne)) lt)
    go (yes refl) = split (NP.m≤n⇒m<n∨m≡n (NP.≤-pred (subst (j <_) (dec-same c) lt)))
      where
      split : j < end ν k ⊎ j ≡ end ν k → (k ≡ k × j ≡ end ν k) ⊎ j < end ν k
      split (inj₁ l) = inj₂ l
      split (inj₂ e) = inj₁ (refl , e)

  widen : ∀ {r j} → j < lookup (dec ν k) r → j < lookup ν r
  widen {r} {j} lt = go (r ≟ k)
    where
    go : Dec (r ≡ k) → j < lookup ν r
    go (no ne) = subst (j <_) (dec-other ν ne) lt
    go (yes refl) = NP.<-trans lt end-in

  not-end : ∀ {r j} → j < lookup (dec ν k) r → ¬ (r ≡ k × j ≡ end ν k)
  not-end lt (refl , refl) = NP.<-irrefl refl lt

  -- The box above the corner belongs to the smaller shape.
  above-end : Decreasing ν → ∀ {r} → r Fin.< k → end ν k < lookup (dec ν k) r
  above-end d {r} lt = subst (end ν k <_) (sym (dec-other ν (λ e → NP.<-irrefl (cong toℕ e) lt))) (NP.<-≤-trans end-in (decreasing-lookup d lt))

make-corner : ∀ (ν : Vec ℕ a) k → 0 < lookup ν k → (∀ s → k Fin.< s → lookup ν s < lookup ν k) → Corner ν k
make-corner (suc x ∷ []) zero _ _ = here-last
make-corner (suc x ∷ y ∷ ν) zero _ h = here (NP.≤-pred (h (suc zero) (s≤s z≤n)))
make-corner (x ∷ ν) (suc k) pos h = there (make-corner ν k pos (λ s lt → h (suc s) (s≤s lt)))

all-zero : ∀ (ν : Vec ℕ a) → (∀ r → ¬ 0 < lookup ν r) → All (_≡ 0) ν
all-zero [] h = []
all-zero (x ∷ ν) h = NP.n≤0⇒n≡0 (NP.≮⇒≥ (h zero)) ∷ all-zero ν (λ r → h (suc r))

all-zero-lookup : ∀ {ν : Vec ℕ a} → All (_≡ 0) ν → ∀ r → lookup ν r ≡ 0
all-zero-lookup (z ∷ zs) zero = z
all-zero-lookup (z ∷ zs) (suc r) = all-zero-lookup zs r

------------------------------------------------------------------------
-- The entries of a growth path

Filling : ℕ → Set
Filling a = Fin a → ℕ → ℕ

-- x if both propositions hold, y otherwise.
choose : {A B : Set} → Dec A → Dec B → ℕ → ℕ → ℕ
choose (yes _) (yes _) x y = x
choose (yes _) (no _) x y = y
choose (no _) _ x y = y

choose-yes : {A B : Set} (p : Dec A) (q : Dec B) {x y : ℕ} → A → B → choose p q x y ≡ x
choose-yes (yes _) (yes _) h h′ = refl
choose-yes (yes _) (no n) h h′ = ⊥-elim (n h′)
choose-yes (no n) _ h h′ = ⊥-elim (n h)

choose-no : {A B : Set} (p : Dec A) (q : Dec B) {x y : ℕ} → ¬ (A × B) → choose p q x y ≡ y
choose-no (yes h) (yes h′) n = ⊥-elim (n (h , h′))
choose-no (yes _) (no _) n = refl
choose-no (no _) _ n = refl

entry : ∀ {ν : Partition a} → SYT n ν → Filling a
entry (nil _) r j = 0
entry (grow {n} {ν = ν} {k} c t) r j = choose (r ≟ k) (j NP.≟ end (rows ν) k) n (entry t r j)

module _ {ν : Partition a} {k : Fin a} (c : Corner (rows ν) k) (t : SYT n (remove ν c)) where

  entry-end : ∀ {r j} → r ≡ k × j ≡ end (rows ν) k → entry (grow {ν = ν} c t) r j ≡ n
  entry-end {r} {j} (h , h′) = choose-yes (r ≟ k) (j NP.≟ end (rows ν) k) h h′

  entry-smaller : ∀ {r j} → ¬ (r ≡ k × j ≡ end (rows ν) k) → entry (grow {ν = ν} c t) r j ≡ entry t r j
  entry-smaller {r} {j} = choose-no (r ≟ k) (j NP.≟ end (rows ν) k)

  entry-below : ∀ {r j} → j < lookup (dec (rows ν) k) r → entry (grow {ν = ν} c t) r j ≡ entry t r j
  entry-below lt = entry-smaller (not-end c lt)

record IsFilling (n : ℕ) (ν : Vec ℕ a) (E : Filling a) : Set where
  field
    bound     : ∀ {r j} → j < lookup ν r → E r j < n
    right     : ∀ {r j j′} → j < j′ → j′ < lookup ν r → E r j < E r j′
    down      : ∀ {r s j} → r Fin.< s → j < lookup ν s → E r j < E s j
    injective : ∀ {r s j j′} → j < lookup ν r → j′ < lookup ν s → E r j ≡ E s j′ → r ≡ s × j ≡ j′
    onto      : ∀ {i} → i < n → Σ (Fin a) λ r → Σ ℕ λ j → j < lookup ν r × E r j ≡ i

-- The filling of a path, one step.
module _ {ν : Partition a} {k : Fin a} (c : Corner (rows ν) k) (t : SYT n (remove ν c)) (F : IsFilling n (dec (rows ν) k) (entry t)) where
  private
    module F = IsFilling F
    E = entry (grow {ν = ν} c t)
    R = rows ν

    below : ∀ {r j} → j < lookup (dec R k) r → E r j ≡ entry t r j
    below = entry-below {ν = ν} c t

    at-end : ∀ {r j} → r ≡ k × j ≡ end R k → E r j ≡ n
    at-end = entry-end {ν = ν} c t

    small : ∀ {r j} → j < lookup (dec R k) r → E r j < n
    small lt = subst (_< n) (sym (below lt)) (F.bound lt)

  filling-grow : IsFilling (suc n) R E
  filling-grow = record { bound = λ lt → bound (place c lt) ; right = λ l lt → right l (place c lt) ; down = λ l lt → down l (place c lt)
    ; injective = λ lt lt′ → injective (place c lt) (place c lt′) ; onto = λ lt → onto (NP.m≤n⇒m<n∨m≡n (NP.≤-pred lt)) }
    where
    bound : ∀ {r j} → (r ≡ k × j ≡ end R k) ⊎ j < lookup (dec R k) r → E r j < suc n
    bound (inj₁ h) = NP.≤-reflexive (cong suc (at-end h))
    bound (inj₂ lt) = NP.m≤n⇒m≤1+n (small lt)
    right : ∀ {r j j′} → j < j′ → (r ≡ k × j′ ≡ end R k) ⊎ j′ < lookup (dec R k) r → E r j < E r j′
    right {r} {j} l (inj₁ (refl , refl)) = subst (E r j <_) (sym (at-end {r} (refl , refl))) (small {r} {j} l)
    right l (inj₂ lt) = subst₂ _<_ (sym (below (NP.<-trans l lt))) (sym (below lt)) (F.right l lt)
    down : ∀ {r s j} → r Fin.< s → (s ≡ k × j ≡ end R k) ⊎ j < lookup (dec R k) s → E r j < E s j
    down {r} {s} {j} l (inj₁ (refl , refl)) = subst (E r j <_) (sym (at-end {s} (refl , refl))) (small {r} {j} (above-end c (decr ν) l))
    down l (inj₂ lt) = subst₂ _<_ (sym (below (NP.<-≤-trans lt (decreasing-lookup (dec-decr c (decr ν)) l)))) (sym (below lt)) (F.down l lt)
    injective : ∀ {r s j j′} → (r ≡ k × j ≡ end R k) ⊎ j < lookup (dec R k) r → (s ≡ k × j′ ≡ end R k) ⊎ j′ < lookup (dec R k) s →
      E r j ≡ E s j′ → r ≡ s × j ≡ j′
    injective (inj₁ (p , q)) (inj₁ (p′ , q′)) _ = trans p (sym p′) , trans q (sym q′)
    injective (inj₁ h) (inj₂ lt) e = ⊥-elim (NP.<-irrefl (trans (sym e) (at-end h)) (small lt))
    injective (inj₂ lt) (inj₁ h) e = ⊥-elim (NP.<-irrefl (trans e (at-end h)) (small lt))
    injective (inj₂ lt) (inj₂ lt′) e = F.injective lt lt′ (trans (sym (below lt)) (trans e (below lt′)))
    onto : ∀ {i} → i < n ⊎ i ≡ n → Σ (Fin a) λ r → Σ ℕ λ j → j < lookup R r × E r j ≡ i
    onto (inj₁ lt) = go (F.onto lt)
      where
      go : ∀ {i} → (Σ (Fin a) λ r → Σ ℕ λ j → j < lookup (dec R k) r × entry t r j ≡ i) → Σ (Fin a) λ r → Σ ℕ λ j → j < lookup R r × E r j ≡ i
      go (r , j , l , e) = r , j , widen c l , trans (below l) e
    onto (inj₂ e) = k , end R k , end-in c , trans (at-end (refl , refl)) (sym e)

filling : ∀ {ν : Partition a} (t : SYT n ν) → IsFilling n (rows ν) (entry t)
filling {ν = ν} (nil z) = record { bound = λ {r} lt → ⊥-elim (empty r lt) ; right = λ {r} _ lt → ⊥-elim (empty r lt) ; down = λ {r} {s} _ lt → ⊥-elim (empty s lt)
  ; injective = λ {r} lt → ⊥-elim (empty r lt) ; onto = λ () }
  where
  empty : ∀ r {j} → ¬ j < lookup (rows ν) r
  empty r lt = NP.n≮0 (subst (_ <_) (all-zero-lookup z r) lt)
filling {ν = ν} (grow c t) = filling-grow {ν = ν} c t (filling t)

------------------------------------------------------------------------
-- Every filling comes from a path

module _ {ν : Vec ℕ a} {E : Filling a} (F : IsFilling (suc n) ν E) where
  private module F = IsFilling F

  -- The box with the largest entry is a removable corner.
  record Largest : Set where
    field
      k      : Fin a
      corner : Corner ν k
      value  : E k (end ν k) ≡ n

  largest : Largest
  largest = go (F.onto (NP.n<1+n n))
    where
    go : (Σ (Fin a) λ r → Σ ℕ λ j → j < lookup ν r × E r j ≡ n) → Largest
    go (k , j , lt , e) = record { k = k ; corner = corner ; value = trans (cong (E k) (sym column)) e }
      where
      last : suc j ≡ lookup ν k
      last = NP.≤-antisym lt (NP.≮⇒≥ (λ l → NP.<⇒≱ (subst (_< E k (suc j)) e (F.right (NP.n<1+n j) l)) (NP.≤-pred (F.bound l))))
      corner : Corner ν k
      corner = make-corner ν k (NP.≤-<-trans z≤n lt) (λ s l → subst (lookup ν s <_) last
        (s≤s (NP.≮⇒≥ (λ l′ → NP.<⇒≱ (subst (_< E s j) e (F.down l l′)) (NP.≤-pred (F.bound l′))))))
      column : j ≡ end ν k
      column = NP.suc-injective (trans last (dec-same corner))

  restrict : (L : Largest) → IsFilling n (dec ν (Largest.k L)) E
  restrict L = record
    { bound = λ {r} {j} lt → NP.≤∧≢⇒< (NP.≤-pred (F.bound (widen corner lt)))
        (λ e → not-end corner lt (F.injective (widen corner lt) (end-in corner) (trans e (sym value))))
    ; right = λ l lt → F.right l (widen corner lt)
    ; down = λ l lt → F.down l (widen corner lt)
    ; injective = λ lt lt′ → F.injective (widen corner lt) (widen corner lt′)
    ; onto = λ lt → go lt (F.onto (NP.m≤n⇒m≤1+n lt)) }
    where
    open Largest L
    go : ∀ {i} → i < n → (Σ (Fin a) λ r → Σ ℕ λ j → j < lookup ν r × E r j ≡ i) → Σ (Fin a) λ r → Σ ℕ λ j → j < lookup (dec ν k) r × E r j ≡ i
    go lt (r , j , l , e) = split (place corner l)
      where
      split : (r ≡ k × j ≡ end ν k) ⊎ j < lookup (dec ν k) r → _
      split (inj₁ (refl , refl)) = ⊥-elim (NP.<-irrefl (trans (sym e) value) lt)
      split (inj₂ l′) = r , j , l′ , e

build : ∀ n (ν : Partition a) {E} → IsFilling n (rows ν) E → SYT n ν
build zero ν F = nil (all-zero (rows ν) (λ r lt → NP.n≮0 (IsFilling.bound F lt)))
build (suc n) ν F = grow (Largest.corner L) (build n (remove ν (Largest.corner L)) (restrict F L))
  where L = largest F

entry-build : ∀ n (ν : Partition a) {E} (F : IsFilling n (rows ν) E) → ∀ {r j} → j < lookup (rows ν) r → entry (build n ν F) r j ≡ E r j
entry-build zero ν F lt = ⊥-elim (NP.n≮0 (IsFilling.bound F lt))
entry-build (suc n) ν {E} F {r} {j} lt = go (place corner lt)
  where
  L = largest F
  open Largest L
  t = build n (remove ν corner) (restrict F L)
  go : (r ≡ k × j ≡ end (rows ν) k) ⊎ j < lookup (dec (rows ν) k) r → entry (grow {ν = ν} corner t) r j ≡ E r j
  go (inj₁ (refl , refl)) = trans (entry-end {ν = ν} corner t (refl , refl)) (sym value)
  go (inj₂ l) = trans (entry-below {ν = ν} corner t l) (entry-build n (remove ν corner) (restrict F L) l)

------------------------------------------------------------------------
-- A path is determined by its entries

Agree : (ν : Vec ℕ a) (E E′ : Filling a) → Set
Agree {a} ν E E′ = ∀ {r j} → j < lookup ν r → E r j ≡ E′ r j

-- A box of the shape with the largest entry is the last corner.
top-box : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) (t : SYT n (remove ν c)) {r j} → j < lookup (rows ν) r →
  entry (grow {ν = ν} c t) r j ≡ n → r ≡ k × j ≡ end (rows ν) k
top-box {ν = ν} c t lt e = go (place c lt)
  where
  go : _ ⊎ _ → _
  go (inj₁ h) = h
  go (inj₂ l) = ⊥-elim (NP.<-irrefl (trans (sym (entry-below {ν = ν} c t l)) e) (IsFilling.bound (filling t) l))

unique : ∀ {ν : Partition a} (t u : SYT n ν) → Agree (rows ν) (entry t) (entry u) → t ≡ u
unique (nil z) (nil z′) h = cong nil (all-zero-irrelevant z z′)
unique {ν = ν} (grow {k = k} c t) (grow {k = k′} c′ u) h = go (proj₁ corners) c′ u h
  where
  corners : k ≡ k′ × end (rows ν) k ≡ end (rows ν) k′
  corners = top-box {ν = ν} c′ u (end-in c) (trans (sym (h (end-in c))) (entry-end {ν = ν} c t (refl , refl)))
  go : ∀ {k′} → k ≡ k′ → (c′ : Corner (rows ν) k′) (u : SYT _ (remove ν c′)) → Agree (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u)) →
    grow {ν = ν} c t ≡ grow c′ u
  go refl c′ u h = same (Corner-irrelevant c c′) u h
    where
    same : ∀ {c′} → c ≡ c′ → (u : SYT _ (remove ν c′)) → Agree (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u)) → grow {ν = ν} c t ≡ grow c′ u
    same refl u h = cong (grow c) (unique t u (λ lt → trans (sym (entry-below {ν = ν} c t lt)) (trans (h (widen c lt)) (entry-below {ν = ν} c u lt))))
