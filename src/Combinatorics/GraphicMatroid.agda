{-# OPTIONS --safe --without-K #-}
-- The graphic matroid on an indexed edge set, as a `Matroid` on `Fin m`.
--
-- Edge k joins `e k : Fin v × Fin v`.  A mask S is independent when the edges
-- `map e (maskList S)` form a forest (Combinatorics.GraphicRank).  The axioms follow from
--   hereditary     `forest-part` (a sub-selection of a forest is a forest),
--   augmentation   `GraphicRank.augment` (an edge of the larger forest joins two components),
--   reordering     forests are the lists of full rank and rank depends only on the edge set.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
module Combinatorics.GraphicMatroid (v m : ℕ) (e : Fin m → Fin v × Fin v) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_)
open import Data.Nat.Properties using (_≟_; ≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Properties using (length-map)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet
open import Combinatorics.Matroid
open import Combinatorics.GraphicRank v renaming (augment to forest-augment)
open import Combinatorics.GraphicIntersection v {Fin m} e e

------------------------------------------------------------------------
-- Selecting the indices of a mask

kp : ∀ {K : Set} → Bool → K → List K → List K
kp true x l = x ∷ l
kp false x l = l

sel : ∀ {K : Set} → (K → Bool) → List K → List K
sel p [] = []
sel p (x ∷ L) = kp (p x) x (sel p L)

kp≡keep : ∀ b x l → kp b x l ≡ keep b x l
kp≡keep true x l = refl
kp≡keep false x l = refl

sel-eq : ∀ p L → sel p L ≡ part p L
sel-eq p [] = refl
sel-eq p (x ∷ L) = trans (cong (kp (p x) x) (sel-eq p L)) (kp≡keep (p x) x (part p L))

kp-map : ∀ {K K' : Set} b (f : K → K') x l → kp b (f x) (map f l) ≡ map f (kp b x l)
kp-map true f x l = refl
kp-map false f x l = refl

sel-map : ∀ {K K' : Set} (p : K' → Bool) (f : K → K') L → sel p (map f L) ≡ map f (sel (λ x → p (f x)) L)
sel-map p f [] = refl
sel-map p f (x ∷ L) = trans (cong (kp (p (f x)) (f x)) (sel-map p f L)) (kp-map (p (f x)) f x _)

sel-sel : ∀ {K : Set} {A B : K → Bool} → (∀ x → A x ≡ true → B x ≡ true) → ∀ L → sel A (sel B L) ≡ sel A L
sel-sel {A = A} {B} h [] = refl
sel-sel {A = A} {B} h (x ∷ L) = go (B x) refl
  where
  ih = sel-sel {A = A} {B} h L
  go : ∀ b → B x ≡ b → sel A (kp b x (sel B L)) ≡ kp (A x) x (sel A L)
  go true eb = cong (kp (A x) x) ih
  go false eb = trans ih (no-A (A x) refl)
    where no-A : ∀ a → A x ≡ a → sel A L ≡ kp a x (sel A L)
          no-A true ea = ⊥-elim (false≢true (trans (sym eb) (h x ea)))
          no-A false ea = refl

sel-false : ∀ {K : Set} (L : List K) → sel (λ _ → false) L ≡ []
sel-false [] = refl
sel-false (x ∷ L) = sel-false L

len-kp : ∀ {K : Set} b (x : K) l → length (kp b x l) ≡ ind b + length l
len-kp true x l = refl
len-kp false x l = refl

-- Enumeration of Fin k.
fins : ∀ k → List (Fin k)
fins zero = []
fins (suc k) = fz ∷ map fs (fins k)

∈-fins : ∀ {k} (x : Fin k) → x ∈ fins k
∈-fins {suc k} fz = here refl
∈-fins {suc k} (fs x) = there (∈-map⁺ fs (∈-fins x))

len-sel : ∀ k (S : Mask k) → length (sel S (fins k)) ≡ cnt S
len-sel zero S = refl
len-sel (suc k) S =
  trans (len-kp (S fz) fz (sel S (map fs (fins k))))
        (cong₂ _+_ refl (trans (cong length (sel-map S fs (fins k))) (trans (length-map fs (sel (λ i → S (fs i)) (fins k))) (len-sel k (λ i → S (fs i))))))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

mem-sel : ∀ (S : Mask m) x → x ∈ sel S (fins m) → S x ≡ true
mem-sel S x mem = part-sel S (fins m) (subst (x ∈_) (sel-eq S (fins m)) mem)

mem-sel⁻ : ∀ (S : Mask m) x → S x ≡ true → x ∈ sel S (fins m)
mem-sel⁻ S x sx = subst (x ∈_) (sym (sel-eq S (fins m))) (part-in S (fins m) sx (∈-fins x))

------------------------------------------------------------------------
-- Forests depend only on the edge set and the length

forest-idx : ∀ L L' → (∀ i → i ∈ L → i ∈ L') → (∀ i → i ∈ L' → i ∈ L) → length L ≡ length L'
  → Forest (map e L) → Forest (map e L')
forest-idx L L' f g len F = rank≡length⇒forest (map e L') (trans rk (trans rkL (trans (length-map e L) (trans len (sym (length-map e L'))))))
  where
  r1 : rank (map e L') ≤ rank (map e L)
  r1 = rank-mono (λ {ed} mem → h (∈-map⁻ e mem))
    where h : ∀ {ed} → Σ _ (λ i → i ∈ L' × ed ≡ e i) → ed ∈ map e L
          h (i , mi , refl) = ∈-map⁺ e (g i mi)
  r2 : rank (map e L) ≤ rank (map e L')
  r2 = rank-mono (λ {ed} mem → h (∈-map⁻ e mem))
    where h : ∀ {ed} → Σ _ (λ i → i ∈ L × ed ≡ e i) → ed ∈ map e L'
          h (i , mi , refl) = ∈-map⁺ e (f i mi)
  rk : rank (map e L') ≡ rank (map e L)
  rk = ≤-antisym r1 r2
  rkL : rank (map e L) ≡ length (map e L)
  rkL = forest⇒rank≡length F

------------------------------------------------------------------------
-- The matroid

Indep : Mask m → Set
Indep S = Forest (map e (sel S (fins m)))

Indep? : ∀ S → Dec (Indep S)
Indep? S = map′ (rank≡length⇒forest E) forest⇒rank≡length (rank E ≟ length E)
  where E = map e (sel S (fins m))

Indep-ext : ∀ {A B : Mask m} → A ≈ B → Indep A → Indep B
Indep-ext {A} {B} h = forest-idx _ _
  (λ i mem → mem-sel⁻ B i (trans (sym (h i)) (mem-sel A i mem)))
  (λ i mem → mem-sel⁻ A i (trans (h i) (mem-sel B i mem)))
  (trans (len-sel m A) (trans (cnt-cong h) (sym (len-sel m B))))

Indep-hered : ∀ {A B : Mask m} → A ⊆ B → Indep B → Indep A
Indep-hered {A} {B} h F =
  subst (λ L → Forest (map e L)) (trans (sym (sel-eq A (sel B (fins m)))) (sel-sel h (fins m)))
    (forest-part e A (sel B (fins m)) F)

Indep-empty : Indep (λ _ → false)
Indep-empty = subst (λ L → Forest (map e L)) (sym (sel-false (fins m))) nil

Indep-augment : ∀ {A B : Mask m} → Indep A → Indep B → cnt A < cnt B
  → Σ (Fin m) λ x → B x ≡ true × A x ≡ false × Indep (add A x)
Indep-augment {A} {B} hA hB lt = finish (forest-augment hA hB lt')
  where
  lt' : length (map e (sel A (fins m))) < length (map e (sel B (fins m)))
  lt' = subst₂' (length-map e (sel A (fins m))) (length-map e (sel B (fins m))) (subst₂'' lt)
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    subst₂' : ∀ {a b c d : ℕ} → a ≡ c → b ≡ d → c < d → a < b
    subst₂' refl refl h = h
    subst₂'' : cnt A < cnt B → length (sel A (fins m)) < length (sel B (fins m))
    subst₂'' h = subst₂ _<_ (sym (len-sel m A)) (sym (len-sel m B)) h
  finish : (Σ (Fin v × Fin v) λ ed → ed ∈ map e (sel B (fins m)) × Forest (ed ∷ map e (sel A (fins m))))
         → Σ (Fin m) λ x → B x ≡ true × A x ≡ false × Indep (add A x)
  finish (ed , mem , F) = pick-idx (∈-map⁻ e mem) F
    where
    pick-idx : Σ (Fin m) (λ i → i ∈ sel B (fins m) × ed ≡ e i) → Forest (ed ∷ map e (sel A (fins m)))
         → Σ (Fin m) λ x → B x ≡ true × A x ≡ false × Indep (add A x)
    pick-idx (i , mi , refl) F' = i , mem-sel B i mi , ai , indA
      where
      ai : A i ≡ false
      ai = go (A i) refl
        where go : ∀ b → A i ≡ b → A i ≡ false
              go false q = q
              go true q = ⊥-elim (proj₂ (forest-inv (e i) F') (edge-conn (∈-map⁺ e (mem-sel⁻ A i q))))
      indA : Indep (add A i)
      indA = forest-idx (i ∷ sel A (fins m)) (sel (add A i) (fins m)) fwd bwd len F'
        where
        fwd : ∀ j → j ∈ i ∷ sel A (fins m) → j ∈ sel (add A i) (fins m)
        fwd j (here q) = mem-sel⁻ (add A i) j (add-in⁻ A i (inj₁ q))
        fwd j (there mj) = mem-sel⁻ (add A i) j (add-in⁻ A i (inj₂ (mem-sel A j mj)))
        bwd : ∀ j → j ∈ sel (add A i) (fins m) → j ∈ i ∷ sel A (fins m)
        bwd j mj with add-in A i j (mem-sel (add A i) j mj)
        ... | inj₁ q = here q
        ... | inj₂ q = there (mem-sel⁻ A j q)
        len : length (i ∷ sel A (fins m)) ≡ length (sel (add A i) (fins m))
        len = trans (cong suc (len-sel m A)) (sym (trans (len-sel m (add A i)) (cnt-add A i ai)))

graphic : Matroid m
graphic = record
  { Ind = Indep ; Ind? = Indep? ; ext = Indep-ext ; hered = Indep-hered
  ; empty = Indep-empty ; augment = Indep-augment }
