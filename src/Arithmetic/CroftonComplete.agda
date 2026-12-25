{-# OPTIONS --safe --without-K #-}
-- Completeness of the sector enumeration of the finite Crofton price.
--
-- Theorem `sectors-complete`. Let e ≠ 0 be a pair difference of the sites
-- (e ∈ pairDiffs sites). Every sector (A , B) of `sectors sites` satisfies
-- `Compat A B e`: ⟨u,e⟩ does not change sign on the closed sector, so the
-- order of the projections of the sites is constant on its interior.
--
-- Proof. With J the quarter turn, ⟨u,e⟩ = − cross (J e) u. The ray
-- m = toUpper (J e) is in `rawRays`; sorting keeps it (`sort-any`) and
-- merging parallel rays replaces it by a parallel ray m′ of the list U
-- (`dedup-cover`, `SE`). U is sorted by `Sorted` (`CroftonSorted`).
-- In a list T with `AllPairs Sorted T` and m′ ∈ T, every pair of consecutive
-- elements has cross m′ · of one weak sign (`core`): pairs after m′ are
-- nonnegative, pairs before are nonpositive. The circle is
-- U ++ (−U), closed by the first ray f; the pairs split into
-- (U , −f) and (−U , f), both sorted lists (`T₁`, `T₂`).
module Arithmetic.CroftonComplete where

open import Arithmetic.CroftonSectors
open import Arithmetic.CroftonSorted
open import Arithmetic.ProjectionChain using (Vec; cross; dot; neg; Upper; Sorted)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (⌊_⌋; Dec; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Small facts

cross-self : ∀ a → cross a a ≡ 0ℚ
cross-self (a₁ , a₂) = go a₁ a₂ where
  go : ∀ a₁ a₂ → a₁ * a₂ - a₂ * a₁ ≡ 0ℚ
  go = solve-∀

cross-negˡ : ∀ m a → cross (neg m) a ≡ - cross m a
cross-negˡ (m₁ , m₂) (a₁ , a₂) = go m₁ m₂ a₁ a₂ where
  go : ∀ m₁ m₂ a₁ a₂ → (- m₁) * a₂ - (- m₂) * a₁ ≡ - (m₁ * a₂ - m₂ * a₁)
  go = solve-∀

cross-negʳ : ∀ x f → cross x (neg f) ≡ cross f x
cross-negʳ (x₁ , x₂) (f₁ , f₂) = go x₁ x₂ f₁ f₂ where
  go : ∀ x₁ x₂ f₁ f₂ → x₁ * (- f₂) - x₂ * (- f₁) ≡ f₁ * x₂ - f₂ * x₁
  go = solve-∀

cross-neg² : ∀ x y → cross (neg x) (neg y) ≡ cross x y
cross-neg² (x₁ , x₂) (y₁ , y₂) = go x₁ x₂ y₁ y₂ where
  go : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) - (- x₂) * (- y₁) ≡ x₁ * y₂ - x₂ * y₁
  go = solve-∀

cross-J : ∀ e a → cross (J e) a ≡ - dot a e
cross-J (e₁ , e₂) (a₁ , a₂) = go e₁ e₂ a₁ a₂ where
  go : ∀ e₁ e₂ a₁ a₂ → (- e₂) * a₂ - e₁ * a₁ ≡ - (a₁ * e₁ + a₂ * e₂)
  go = solve-∀

le0⁻ : ∀ {c} → 0ℚ ≤ - c → c ≤ 0ℚ
le0⁻ {c} h = subst (_≤ 0ℚ) (nn c) (Q.neg-antimono-≤ h)
  where nn : ∀ c → - (- c) ≡ c
        nn = solve-∀

ge0⁻ : ∀ {c} → - c ≤ 0ℚ → 0ℚ ≤ c
ge0⁻ {c} h = subst (0ℚ ≤_) (nn c) (Q.neg-antimono-≤ h)
  where nn : ∀ c → - (- c) ≡ c
        nn = solve-∀

------------------------------------------------------------------------
-- Sign pattern of a ray on a pair

Ok : Vec → Vec × Vec → Set
Ok m (A , B) = (0ℚ ≤ cross m A × 0ℚ ≤ cross m B) ⊎ (cross m A ≤ 0ℚ × cross m B ≤ 0ℚ)

Ok-neg : ∀ {m p} → Ok (neg m) p → Ok m p
Ok-neg {m} {A , B} (inj₁ (h₁ , h₂)) =
  inj₂ (le0⁻ (subst (0ℚ ≤_) (cross-negˡ m A) h₁) , le0⁻ (subst (0ℚ ≤_) (cross-negˡ m B) h₂))
Ok-neg {m} {A , B} (inj₂ (h₁ , h₂)) =
  inj₁ (ge0⁻ (subst (_≤ 0ℚ) (cross-negˡ m A) h₁) , ge0⁻ (subst (_≤ 0ℚ) (cross-negˡ m B) h₂))

Ok-SE : ∀ {m m′ p} → SE m m′ → Ok m′ p → Ok m p
Ok-SE {p = A , B} s (inj₁ (h₁ , h₂)) = inj₁ (proj₁ (s A) h₁ , proj₁ (s B) h₂)
Ok-SE {p = A , B} s (inj₂ (h₁ , h₂)) = inj₂ (proj₂ (s A) h₁ , proj₂ (s B) h₂)

Ok-J : ∀ {e p} → Ok (J e) p → Compat (proj₁ p) (proj₂ p) e
Ok-J {e} {A , B} (inj₁ (h₁ , h₂)) =
  inj₂ (le0⁻ (subst (0ℚ ≤_) (cross-J e A) h₁) , le0⁻ (subst (0ℚ ≤_) (cross-J e B) h₂))
Ok-J {e} {A , B} (inj₂ (h₁ , h₂)) =
  inj₁ (ge0⁻ (subst (_≤ 0ℚ) (cross-J e A) h₁) , ge0⁻ (subst (_≤ 0ℚ) (cross-J e B) h₂))

Ok-if : ∀ b {v p} → Ok (if b then v else neg v) p → Ok v p
Ok-if true  h = h
Ok-if false {v} h = Ok-neg {v} h

------------------------------------------------------------------------
-- Consecutive pairs of a sorted list

≤0-of-sorted : ∀ {x m} → Sorted x m → cross m x ≤ 0ℚ
≤0-of-sorted {x} {m} s = subst (_≤ 0ℚ) (sym (cross-anti x m)) (le0⁻ (subst (0ℚ ≤_) (sym (nn (cross x m))) s))
  where nn : ∀ c → - (- c) ≡ c
        nn = solve-∀

all-mem : ∀ {a m L} → All (Sorted a) L → m ∈ L → Sorted a m
all-mem {a} {.x} {x ∷ L} (s ∷ _)  (here refl) = s
all-mem {a} {m} {x ∷ L} (_ ∷ ss) (there h)   = all-mem {a} {m} {L} ss h

-- the head of a sorted list precedes every member
head-mem : ∀ {b bs m} → AllPairs Sorted (b ∷ bs) → m ∈ (b ∷ bs) → Sorted b m
head-mem {b} {bs} {.b} _        (here refl) = Q.≤-reflexive (sym (cross-self b))
head-mem {b} {bs} {m} (s ∷ _)  (there h)   = all-mem {b} {m} {bs} s h

pairs-pos : ∀ {m T} → All (Sorted m) T → All (Ok m) (adj T)
pairs-pos {m} {[]}        []             = []
pairs-pos {m} {a ∷ []}    (_ ∷ [])       = []
pairs-pos {m} {a ∷ b ∷ bs} (sa ∷ st@(sb ∷ sbs)) = inj₁ (sa , sb) ∷ pairs-pos {m} {b ∷ bs} st

core : ∀ {m T} → AllPairs Sorted T → m ∈ T → All (Ok m) (adj T)
core {m} {[]}     _ ()
core {m} {a ∷ []} _ _ = []
core {.a} {a ∷ b ∷ bs} (sa@(sab ∷ sabs) ∷ st) (here refl) =
  inj₁ (Q.≤-reflexive (sym (cross-self a)) , sab) ∷ pairs-pos {a} {b ∷ bs} sa
core {m} {a ∷ b ∷ bs} (sa@(sab ∷ sabs) ∷ st) (there h) =
  inj₂ (≤0-of-sorted {a} {m} (all-mem {a} {m} {b ∷ bs} sa h) , ≤0-of-sorted {b} {m} (head-mem {b} {bs} {m} st h)) ∷ core {m} {b ∷ bs} st h

------------------------------------------------------------------------
-- Lists

adj-++ : ∀ {P : Vec × Vec → Set} {X y Y} → All P (adj (X ++ y ∷ [])) → All P (adj (y ∷ Y)) → All P (adj (X ++ y ∷ Y))
adj-++ {P} {[]}         h₁ h₂ = h₂
adj-++ {P} {a ∷ []}     {y} {Y} (p ∷ _) h₂ = p ∷ h₂
adj-++ {P} {a ∷ b ∷ X}  {y} {Y} (p ∷ h₁) h₂ = p ∷ adj-++ {P} {b ∷ X} {y} {Y} h₁ h₂

all-snoc : ∀ {R : Vec → Set} {xs z} → All R xs → R z → All R (xs ++ z ∷ [])
all-snoc {R} {[]}     []       r = r ∷ []
all-snoc {R} {x ∷ xs} (p ∷ ps) r = p ∷ all-snoc {R} {xs} ps r

ap-snoc : ∀ {R : Vec → Vec → Set} {xs z} → AllPairs R xs → All (λ x → R x z) xs → AllPairs R (xs ++ z ∷ [])
ap-snoc {R} {[]}     []       []       = [] ∷ []
ap-snoc {R} {x ∷ xs} {z} (a ∷ as) (r ∷ rs) = all-snoc {R x} {xs} {z} a r ∷ ap-snoc {R} {xs} as rs

all-neg : ∀ {x ys} → All (Sorted x) ys → All (Sorted (neg x)) (map neg ys)
all-neg {x} {[]}     []       = []
all-neg {x} {y ∷ ys} (s ∷ ss) = subst (0ℚ ≤_) (sym (cross-neg² x y)) s ∷ all-neg {x} {ys} ss

ap-neg : ∀ {xs} → AllPairs Sorted xs → AllPairs Sorted (map neg xs)
ap-neg {[]}     []       = []
ap-neg {x ∷ xs} (a ∷ as) = all-neg {x} {xs} a ∷ ap-neg {xs} as

mem-map : ∀ {x : Vec} {xs : List Vec} → x ∈ xs → neg x ∈ map neg xs
mem-map {x} {.x ∷ xs} (here refl) = here refl
mem-map {x} {y ∷ xs}  (there h)   = there (mem-map {x} {xs} h)

mem-++ˡ : ∀ {x : Vec} {xs ys : List Vec} → x ∈ xs → x ∈ xs ++ ys
mem-++ˡ {x} {.x ∷ xs} {ys} (here refl) = here refl
mem-++ˡ {x} {y ∷ xs}  {ys} (there h)   = there (mem-++ˡ {x} {xs} {ys} h)

head-all : ∀ {f us} → AllPairs Sorted (f ∷ us) → All (Sorted f) (f ∷ us)
head-all {f} (a ∷ _) = Q.≤-reflexive (sym (cross-self f)) ∷ a

to-neg-f : ∀ {f L} → All (Sorted f) L → All (λ x → Sorted x (neg f)) L
to-neg-f {f} {[]}     []       = []
to-neg-f {f} {x ∷ L} (s ∷ ss) = subst (0ℚ ≤_) (sym (cross-negʳ x f)) s ∷ to-neg-f {f} {L} ss

neg-to-f : ∀ {f L} → All (Sorted f) L → All (λ y → Sorted y f) (map neg L)
neg-to-f {f} {[]}     []       = []
neg-to-f {f} {x ∷ L} (s ∷ ss) = subst (0ℚ ≤_) (sym (trans (cross-negˡ x f) (sym (cross-anti x f)))) s ∷ neg-to-f {f} {L} ss

-- Sectors of the circle U ++ −U closed by the head of U.
circle : ∀ {P : Vec × Vec → Set} {f us m′} → AllPairs Sorted (f ∷ us) → m′ ∈ (f ∷ us) →
  (∀ {p} → Ok m′ p → P p) → (∀ {p} → Ok (neg m′) p → P p) →
  All P (adj (((f ∷ us) ++ map neg (f ∷ us)) ++ f ∷ []))
circle {P} {f} {us} {m′} ap mem h₁ h₂ =
  subst (λ L → All P (adj L)) (sym (++-assoc (f ∷ us) (map neg (f ∷ us)) (f ∷ [])))
    (adj-++ {P} {f ∷ us} {neg f} {map neg us ++ f ∷ []} part₁ part₂)
  where
  T₁ : AllPairs Sorted ((f ∷ us) ++ neg f ∷ [])
  T₁ = ap-snoc {Sorted} {f ∷ us} {neg f} ap (to-neg-f {f} (head-all ap))
  T₂ : AllPairs Sorted (map neg (f ∷ us) ++ f ∷ [])
  T₂ = ap-snoc {Sorted} {map neg (f ∷ us)} {f} (ap-neg ap) (neg-to-f {f} (head-all ap))
  part₁ : All P (adj ((f ∷ us) ++ neg f ∷ []))
  part₁ = All.map h₁ (core {m′} T₁ (mem-++ˡ {m′} {f ∷ us} mem))
  part₂ : All P (adj (neg f ∷ (map neg us ++ f ∷ [])))
  part₂ = All.map h₂ (core {neg m′} T₂ (mem-++ˡ {neg m′} {map neg (f ∷ us)} (mem-map mem)))

------------------------------------------------------------------------
-- The rays are Upper and contain the perpendicular of each pair difference

J-nz : ∀ {e} → e ≢ 0v → J e ≢ 0v
J-nz {x , y} h eq = h (cong₂ _,_ (cong proj₂ eq) (trans (sym (nn y)) (cong -_ (cong proj₁ eq))))
  where nn : ∀ c → - (- c) ≡ c
        nn = solve-∀

toUpper-Upper : ∀ x y → (x , y) ≢ 0v → Upper (toUpper (x , y))
toUpper-Upper x y nz = go (0ℚ Q.<? y) (y Q.≟ 0ℚ) (0ℚ Q.<? x)
  where
  go : (d₁ : Dec (0ℚ < y)) (d₂ : Dec (y ≡ 0ℚ)) (d₃ : Dec (0ℚ < x)) →
       Upper (if ⌊ d₁ ⌋ ∨ (⌊ d₂ ⌋ ∧ ⌊ d₃ ⌋) then (x , y) else neg (x , y))
  go (yes h) _ _ = inj₁ h
  go (no n₁) (yes y0) (yes h₃) = inj₂ (y0 , h₃)
  go (no n₁) (yes y0) (no n₃) with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = inj₂ (cong -_ y0 , Q.neg-antimono-< x<0)
  ... | tri≈ _ x0 _  = ⊥-elim (nz (cong₂ _,_ x0 y0))
  ... | tri> _ _ 0<x = ⊥-elim (n₃ 0<x)
  go (no n₁) (no n₂) _ with Q.<-cmp y 0ℚ
  ... | tri< y<0 _ _ = inj₁ (Q.neg-antimono-< y<0)
  ... | tri≈ _ y0 _  = ⊥-elim (n₂ y0)
  ... | tri> _ _ 0<y = ⊥-elim (n₁ 0<y)

kn-nz : ∀ vs → All (λ v → v ≢ 0v) (keepNonzero vs)
kn-nz []             = []
kn-nz ((x , y) ∷ vs) = go (x Q.≟ 0ℚ) (y Q.≟ 0ℚ) (kn-nz vs)
  where
  go : (d₁ : Dec (x ≡ 0ℚ)) (d₂ : Dec (y ≡ 0ℚ)) → All (λ v → v ≢ 0v) (keepNonzero vs) →
       All (λ v → v ≢ 0v) (if ⌊ d₁ ⌋ ∧ ⌊ d₂ ⌋ then keepNonzero vs else (x , y) ∷ keepNonzero vs)
  go (yes _) (yes _) ih = ih
  go (yes _) (no n)  ih = (λ eq → n (cong proj₂ eq)) ∷ ih
  go (no n)  _       ih = (λ eq → n (cong proj₁ eq)) ∷ ih

kn-mem : ∀ {e : Vec} {vs} → e ∈ vs → e ≢ 0v → e ∈ keepNonzero vs
kn-mem {e} {(x , y) ∷ vs} h nz = go (x Q.≟ 0ℚ) (y Q.≟ 0ℚ) h
  where
  ih : e ∈ vs → e ∈ keepNonzero vs
  ih h′ = kn-mem {e} {vs} h′ nz
  go : (d₁ : Dec (x ≡ 0ℚ)) (d₂ : Dec (y ≡ 0ℚ)) → e ∈ ((x , y) ∷ vs) →
       e ∈ (if ⌊ d₁ ⌋ ∧ ⌊ d₂ ⌋ then keepNonzero vs else (x , y) ∷ keepNonzero vs)
  go (yes p) (yes q) (here refl) = ⊥-elim (nz (cong₂ _,_ p q))
  go (yes p) (yes q) (there h′)  = ih h′
  go (yes p) (no n)  (here refl) = here refl
  go (yes p) (no n)  (there h′)  = there (ih h′)
  go (no n)  _       (here refl) = here refl
  go (no n)  _       (there h′)  = there (ih h′)

mem-++ʳ : ∀ {x : Vec} (xs : List Vec) {ys} → x ∈ ys → x ∈ xs ++ ys
mem-++ʳ []       h = h
mem-++ʳ (_ ∷ xs) h = there (mem-++ʳ xs h)

mem-mapᶠ : ∀ {A B : Set} (f : A → B) {x : A} {xs} → x ∈ xs → f x ∈ map f xs
mem-mapᶠ f (here refl) = here refl
mem-mapᶠ f (there h)   = there (mem-mapᶠ f h)

up-map : ∀ {L} → All (λ v → v ≢ 0v) L → All Upper (map (λ e → toUpper (J e)) L)
up-map []                     = []
up-map {(x , y) ∷ L} (nz ∷ nzs) = toUpper-Upper (proj₁ (J (x , y))) (proj₂ (J (x , y))) (J-nz nz) ∷ up-map nzs

rawRays-upper : ∀ sites → All Upper (rawRays sites)
rawRays-upper sites = inj₂ (refl , Q.positive⁻¹ 1ℚ) ∷ inj₁ (Q.positive⁻¹ 1ℚ) ∷ up-map (kn-nz (pairDiffs sites))

mem→SE : ∀ {m : Vec} {L : List Vec} → m ∈ L → Any (SE m) L
mem→SE {m} {.m ∷ L} (here refl) = here (SE-refl m)
mem→SE {m} {x ∷ L}  (there h)   = there (mem→SE {m} {L} h)

witness : ∀ {P : Vec → Set} {L : List Vec} → Any P L → ∃ λ x → x ∈ L × P x
witness {P} {x ∷ L} (here p)  = x , here refl , p
witness {P} {x ∷ L} (there a) = let y , h , p = witness {P} {L} a in y , there h , p

-- U = f ∷ us: the closed circle
finish : ∀ {P : Vec × Vec → Set} {m′ : Vec} (U : List Vec) → AllPairs Sorted U → m′ ∈ U →
  (∀ {p} → Ok m′ p → P p) → (∀ {p} → Ok (neg m′) p → P p) → All P (cyc (U ++ map neg U))
finish []      _  ()
finish (f ∷ us) ap mem h₁ h₂ = circle {f = f} {us} ap mem h₁ h₂

-- The ray m = toUpper (J e) of a pair difference e is covered by a ray m′ of
-- the merged list: m′ ∈ upRays sites with the same weak sign pattern.
cover-ray : ∀ sites {e : Vec} → e ∈ pairDiffs sites → e ≢ 0v →
  ∃ λ m′ → m′ ∈ upRays sites × SE (toUpper (J e)) m′
cover-ray sites {e} mem nz = m′ , memU , se
  where
  m : Vec
  m = toUpper (J e)
  raw-up = rawRays-upper sites
  memRaw : m ∈ rawRays sites
  memRaw = mem-++ʳ axes (mem-mapᶠ (λ e → toUpper (J e)) (kn-mem mem nz))
  cov : Any (SE m) (upRays sites)
  cov = dedup-cover {m} {sort (rawRays sites)} (sort-upper raw-up) (sort-any {SE m} {rawRays sites} (mem→SE {m} {rawRays sites} memRaw))
  w : ∃ λ x → x ∈ upRays sites × SE m x
  w = witness cov
  m′ : Vec
  m′ = proj₁ w
  memU : m′ ∈ upRays sites
  memU = proj₁ (proj₂ w)
  se : SE m m′
  se = proj₂ (proj₂ w)

upRays-upper : ∀ sites → All Upper (upRays sites)
upRays-upper sites = dedup-all (sort-upper (rawRays-upper sites))

upRays-sorted : ∀ sites → AllPairs Sorted (upRays sites)
upRays-sorted sites = dedup-sorted (sort-sorted (rawRays-upper sites))

-- Theorem. Every sector is Compat with every nonzero pair difference.
sectors-complete : ∀ sites {e : Vec} → e ∈ pairDiffs sites → e ≢ 0v →
  All (λ p → Compat (proj₁ p) (proj₂ p) e) (sectors sites)
sectors-complete sites {e} mem nz =
  finish {P} {m′} (upRays sites) (upRays-sorted sites) memU (λ {p} ok → toCompat {p} (Ok-SE {m} {m′} {p} se ok))
    (λ {p} ok → toCompat {p} (Ok-SE {m} {m′} {p} se (Ok-neg {m′} {p} ok)))
  where
  P : Vec × Vec → Set
  P p = Compat (proj₁ p) (proj₂ p) e
  m : Vec
  m = toUpper (J e)
  c = cover-ray sites mem nz
  m′ : Vec
  m′ = proj₁ c
  memU : m′ ∈ upRays sites
  memU = proj₁ (proj₂ c)
  se : SE m m′
  se = proj₂ (proj₂ c)
  toCompat : ∀ {p} → Ok m p → P p
  toCompat {p} ok = Ok-J {e} {p} (Ok-if (isUpperᵇ (J e)) ok)
