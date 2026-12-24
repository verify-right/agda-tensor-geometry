{-# OPTIONS --safe --without-K #-}
-- Rank above a threshold determines a reduced non-increasing profile.
--
-- For a profile [(r₀,g₀), (r₁,g₁), …] let `rankGE t` be the total rank of the pieces of grade ≥ t.
-- Generic over the profile; no lattice is involved.
--   * `normalize-rankGE`      `HN.TypeNormalForm.normalize` preserves `rankGE t` for every t;
--   * `normalize-nonincreasing`  it also preserves `NonInc` (every grade is ≤ all earlier ones);
--   * `strict-desc`           a reduced non-increasing profile is strictly decreasing (`StrictDesc`);
--   * `rankGE-injective`      two reduced non-increasing profiles with the same `rankGE t` for all t are equal.
-- Hence a reduced non-increasing profile is the "rank distribution function" t ↦ rankGE t read off
-- at its jump points (compare the layer-cake representation of a decreasing step function).
module HN.TypeRank where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Nat.Properties as NP using (+-assoc; +-identityʳ; +-cancelˡ-≡; suc-injective)
open import Data.Integer.Base using (ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ZP using (_≤?_; _≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import HN.TypeNormalForm

------------------------------------------------------------------------
-- Rank above a threshold

gate : ℤ → ℤ → ℕ → ℕ
gate t g r with t ≤? g
... | yes _ = r
... | no _ = 0

gate-yes : ∀ {t g} r → t ≤ᶻ g → gate t g r ≡ r
gate-yes {t} {g} r t≤g with t ≤? g
... | yes _ = PE.refl
... | no ¬t≤g = ⊥-elim (¬t≤g t≤g)

gate-no : ∀ {t g} r → g <ᶻ t → gate t g r ≡ 0
gate-no {t} {g} r g<t with t ≤? g
... | yes t≤g = ⊥-elim (ZP.<-irrefl PE.refl (ZP.≤-<-trans t≤g g<t))
... | no _ = PE.refl

gate-zero : ∀ t g → gate t g 0 ≡ 0
gate-zero t g with t ≤? g
... | yes _ = PE.refl
... | no _ = PE.refl

gate-+ : ∀ t g a b → gate t g (a +ₙ b) ≡ gate t g a +ₙ gate t g b
gate-+ t g a b with t ≤? g
... | yes _ = PE.refl
... | no _ = PE.refl

rankGE : ℤ → Profile → ℕ
rankGE t [] = 0
rankGE t ((r , g) ∷ ps) = gate t g r +ₙ rankGE t ps

------------------------------------------------------------------------
-- (a) normalize preserves rankGE

cons-rankGE : ∀ t p ps → rankGE t (cons p ps) ≡ rankGE t (p ∷ ps)
cons-rankGE t (zero , g) ps = PE.sym (PE.cong (_+ₙ rankGE t ps) (gate-zero t g))
cons-rankGE t (suc r , g) [] = PE.refl
cons-rankGE t (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes PE.refl = PE.trans (PE.cong (_+ₙ rankGE t ps) (gate-+ t g (suc r) r′))
                      (+-assoc (gate t g (suc r)) (gate t g r′) (rankGE t ps))
... | no _ = PE.refl

normalize-rankGE : ∀ t ps → rankGE t (normalize ps) ≡ rankGE t ps
normalize-rankGE t [] = PE.refl
normalize-rankGE t (p ∷ ps) = PE.trans (cons-rankGE t p (normalize ps))
  (PE.cong (gate t (proj₂ p) (proj₁ p) +ₙ_) (normalize-rankGE t ps))

------------------------------------------------------------------------
-- Non-increasing profiles

-- every grade is ≤ every earlier grade
data NonInc : Profile → Set where
  []  : NonInc []
  _∷_ : ∀ {r g ps} → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps → NonInc ps → NonInc ((r , g) ∷ ps)

-- every grade is < every earlier grade
data StrictDesc : Profile → Set where
  []  : StrictDesc []
  _∷_ : ∀ {r g ps} → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps → StrictDesc ps → StrictDesc ((r , g) ∷ ps)

private
  cons-all : ∀ {B : ℕ × ℤ → Set} → (∀ r r′ g → B (r , g) → B (r′ , g)) → ∀ p {ps} → B p → All B ps → All B (cons p ps)
  cons-all cg (zero , g) bp bps = bps
  cons-all cg (suc r , g) bp [] = bp ∷ []
  cons-all cg (suc r , g) bp (_∷_ {x = r′ , g′} bp′ bps) with g ≟ g′
  ... | yes PE.refl = cg _ _ _ bp ∷ bps
  ... | no _ = bp ∷ (bp′ ∷ bps)

  normalize-all : ∀ {B : ℕ × ℤ → Set} {ps} → (∀ r r′ g → B (r , g) → B (r′ , g)) → All B ps → All B (normalize ps)
  normalize-all {ps = []} _ [] = []
  normalize-all {ps = p ∷ ps} cg (bp ∷ bps) = cons-all cg p bp (normalize-all cg bps)

  cons-nonInc : ∀ r g {ps} → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps → NonInc ps → NonInc (cons (r , g) ps)
  cons-nonInc zero g bs ni = ni
  cons-nonInc (suc r) g [] [] = [] ∷ []
  cons-nonInc (suc r) g (_∷_ {x = r′ , g′} b bs) (_∷_ {g = _} b′ ni) with g ≟ g′
  ... | yes PE.refl = bs ∷ ni
  ... | no _ = (b ∷ bs) ∷ (b′ ∷ ni)

normalize-nonInc : ∀ {ps} → NonInc ps → NonInc (normalize ps)
normalize-nonInc [] = []
normalize-nonInc (_∷_ {r} {g} bs ni) = cons-nonInc r g (normalize-all (λ _ _ _ b → b) bs) (normalize-nonInc ni)

------------------------------------------------------------------------
-- (b) reduced and non-increasing implies strictly decreasing

private
  all-<-trans′ : ∀ {g t ps} → g <ᶻ t → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ t) ps
  all-<-trans′ g<t [] = []
  all-<-trans′ g<t (b ∷ bs) = ZP.<-trans b g<t ∷ all-<-trans′ g<t bs

  all-<-trans : ∀ {g g′ ps} → g′ <ᶻ g → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g′) ps → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps
  all-<-trans g′<g [] = []
  all-<-trans g′<g (b ∷ bs) = ZP.≤-<-trans b g′<g ∷ all-<-trans g′<g bs

  ≤-≢-<  : ∀ {a b} → a ≤ᶻ b → ¬ (b ≡ a) → a <ᶻ b
  ≤-≢-< a≤b b≢a = ZP.≤∧≢⇒< a≤b (λ a≡b → b≢a (PE.sym a≡b))

  step : ∀ {r′ g g′ ps} → ¬ (g ≡ g′) → g′ ≤ᶻ g → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g′) ps
       → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ((r′ , g′) ∷ ps)
  step ne b b′ = ≤-≢-< b ne ∷ all-<-trans (≤-≢-< b ne) b′

strict-desc : ∀ {ps} → Reduced ps → NonInc ps → StrictDesc ps
strict-desc [] [] = []
strict-desc [_] (_ ∷ _) = [] ∷ []
strict-desc (ne ∷ rd) ((b ∷ _) ∷ ni@(b′ ∷ _)) = step ne b b′ ∷ strict-desc rd ni

------------------------------------------------------------------------
-- (c) rankGE determines a reduced non-increasing profile

private
  rankGE-big : ∀ {t ps} → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ t) ps → rankGE t ps ≡ 0
  rankGE-big [] = PE.refl
  rankGE-big {t} {(r , g) ∷ _} (b ∷ bs) =
    PE.trans (PE.cong (_+ₙ _) (gate-no r b)) (rankGE-big bs)

  rankGE-low : ∀ {t g ps} r → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps → g <ᶻ t → rankGE t ((r , g) ∷ ps) ≡ 0
  rankGE-low r bs g<t = rankGE-big (g<t ∷ all-<-trans g<t bs)

  rankGE-head : ∀ {t g ps} r → t ≤ᶻ g → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ t) ps → rankGE t ((r , g) ∷ ps) ≡ r
  rankGE-head r t≤g bs = PE.trans (PE.cong₂ _+ₙ_ (gate-yes r t≤g) (rankGE-big bs)) (+-identityʳ r)

  rankGE-cons : ∀ {t g ps} r → t ≤ᶻ g → rankGE t ((r , g) ∷ ps) ≡ r +ₙ rankGE t ps
  rankGE-cons r t≤g = PE.cong (_+ₙ _) (gate-yes r t≤g)

  suc-nz : ∀ a b → suc a +ₙ b ≡ 0 → ⊥
  suc-nz a b ()

  -- the head grade of q is at most the head grade of p
  grade-≥ : ∀ {r g ps s h qs} → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps
          → rankGE h ((r , g) ∷ ps) ≡ rankGE h ((suc s , h) ∷ qs) → h ≤ᶻ g
  grade-≥ {r} {g} {ps} {s} {h} {qs} bs eq = dec (h ≤? g)
    where
    dec : Dec (h ≤ᶻ g) → h ≤ᶻ g
    dec (yes h≤g) = h≤g
    dec (no ¬h≤g) = ⊥-elim (suc-nz s (rankGE h qs)
      (PE.trans (PE.sym (rankGE-cons {ps = qs} (suc s) ZP.≤-refl))
                (PE.trans (PE.sym eq) (rankGE-low {ps = ps} r bs (ZP.≰⇒> ¬h≤g)))))

  data View : Profile → Set where
    vnil : View []
    vcons : ∀ r g ps → View ((suc r , g) ∷ ps)

  view : ∀ {p} → Reduced p → View p
  view [] = vnil
  view ([_] {r} {g}) = vcons r g []
  view (_∷_ {r} {g} {r′} {g′} {ps} _ _) = vcons r g ((suc r′ , g′) ∷ ps)

red-tail : ∀ {r g ps} → Reduced ((suc r , g) ∷ ps) → Reduced ps
red-tail [_] = []
red-tail (_ ∷ rd) = rd

nonInc-tail : ∀ {r g ps} → NonInc ((r , g) ∷ ps) → NonInc ps
nonInc-tail (_ ∷ ni) = ni

nonInc-bound : ∀ {r g ps} → NonInc ((r , g) ∷ ps) → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps
nonInc-bound (b ∷ _) = b

strict-bound : ∀ {r g ps} → StrictDesc ((r , g) ∷ ps) → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps
strict-bound (b ∷ _) = b

rankGE-injective : ∀ {p q} → Reduced p → NonInc p → Reduced q → NonInc q
  → (∀ t → rankGE t p ≡ rankGE t q) → p ≡ q

private
  -- both profiles nonempty
  both : ∀ {r g ps s h qs} → Reduced ((suc r , g) ∷ ps) → NonInc ((suc r , g) ∷ ps)
       → Reduced ((suc s , h) ∷ qs) → NonInc ((suc s , h) ∷ qs)
       → (∀ t → rankGE t ((suc r , g) ∷ ps) ≡ rankGE t ((suc s , h) ∷ qs))
       → (suc r , g) ∷ ps ≡ (suc s , h) ∷ qs
  both {r} {g} {ps} {s} {h} {qs} rp np rq nq eq = go (ZP.≤-antisym (grade-≥ {r = suc r} {g} {ps} {s} {h} {qs} (nonInc-bound np) (eq h))
                                                                    (grade-≥ {r = suc s} {h} {qs} {r} {g} {ps} (nonInc-bound nq) (PE.sym (eq g))))
    where
    go : h ≡ g → (suc r , g) ∷ ps ≡ (suc s , h) ∷ qs
    go PE.refl = PE.cong₂ _∷_ (PE.cong (λ n → (n , g)) rs) (rankGE-injective (red-tail rp) (nonInc-tail np) (red-tail rq) (nonInc-tail nq) tails)
      where
      sp = strict-bound (strict-desc rp np)
      sq = strict-bound (strict-desc rq nq)
      rs : suc r ≡ suc s
      rs = PE.trans (PE.sym (rankGE-head {ps = ps} (suc r) ZP.≤-refl sp)) (PE.trans (eq g) (rankGE-head {ps = qs} (suc s) ZP.≤-refl sq))
      tails : ∀ t → rankGE t ps ≡ rankGE t qs
      tails t = dec′ t (t ≤? g)
        where
        dec′ : ∀ t → Dec (t ≤ᶻ g) → rankGE t ps ≡ rankGE t qs
        dec′ t (yes t≤g) = +-cancelˡ-≡ (suc r) (rankGE t ps) (rankGE t qs)
          (PE.trans (PE.sym (rankGE-cons {ps = ps} (suc r) t≤g))
            (PE.trans (eq t)
              (PE.trans (rankGE-cons {ps = qs} (suc s) t≤g)
                        (PE.cong (_+ₙ rankGE t qs) (PE.sym rs)))))
        dec′ t (no ¬t≤g) = PE.trans (rankGE-big (all-<-trans′ (ZP.≰⇒> ¬t≤g) sp)) (PE.sym (rankGE-big (all-<-trans′ (ZP.≰⇒> ¬t≤g) sq)))

rankGE-injective {p} {q} rp np rq nq eq with view rp | view rq
... | vnil | vnil = PE.refl
... | vnil | vcons s h qs = ⊥-elim (suc-nz s (rankGE h qs) (PE.trans (PE.sym (rankGE-cons {ps = qs} (suc s) ZP.≤-refl)) (PE.sym (eq h))))
... | vcons r g ps | vnil = ⊥-elim (suc-nz r (rankGE g ps) (PE.trans (PE.sym (rankGE-cons {ps = ps} (suc r) ZP.≤-refl)) (eq g)))
... | vcons r g ps | vcons s h qs = both rp np rq nq eq

------------------------------------------------------------------------
-- (d) rank above a threshold of a telescoping profile
--
-- For a monotone `v` the profile with pieces (v (i+1) ∸ v i , gg i), i < n, has
-- rankGE t + v 0 = v p, where p is the number of leading pieces of grade ≥ t
-- (the remaining pieces have grade < t).

open import Data.Nat.Base using (_≤_; _<_; z≤n; s≤s; _∸_)
open import Data.List.Base using (applyUpTo)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)

tele-zero : ∀ n (v : ℕ → ℕ) (gg : ℕ → ℤ) t
          → (∀ i → i < n → gg i <ᶻ t)
          → rankGE t (applyUpTo (λ i → v (suc i) ∸ v i , gg i) n) ≡ 0
tele-zero zero v gg t hi = PE.refl
tele-zero (suc n) v gg t hi =
  trans (cong (λ x → x +ₙ rankGE t (applyUpTo (λ i → v (suc (suc i)) ∸ v (suc i) , gg (suc i)) n))
              (gate-no {t} {gg 0} (v 1 ∸ v 0) (hi 0 (s≤s z≤n))))
        (tele-zero n (λ i → v (suc i)) (λ i → gg (suc i)) t (λ i i<n → hi (suc i) (s≤s i<n)))

tele : ∀ n (v : ℕ → ℕ) (gg : ℕ → ℤ) t p → p ≤ n
     → (∀ i → v i ≤ v (suc i))
     → (∀ i → i < p → t ≤ᶻ gg i)
     → (∀ i → p ≤ i → i < n → gg i <ᶻ t)
     → rankGE t (applyUpTo (λ i → v (suc i) ∸ v i , gg i) n) +ₙ v 0 ≡ v p
tele zero v gg t zero z≤n mono lo hi = PE.refl
tele (suc n) v gg t zero z≤n mono lo hi =
  trans (cong (λ y → y +ₙ v 0)
          (trans (cong (λ x → x +ₙ rankGE t (applyUpTo (λ i → v (suc (suc i)) ∸ v (suc i) , gg (suc i)) n))
                       (gate-no {t} {gg 0} (v 1 ∸ v 0) (hi 0 z≤n (s≤s z≤n))))
                 (tele-zero n (λ i → v (suc i)) (λ i → gg (suc i)) t (λ i i<n → hi (suc i) z≤n (s≤s i<n)))))
        PE.refl
tele (suc n) v gg t (suc p) (s≤s p≤n) mono lo hi =
  trans (cong (λ y → y +ₙ v 0) (cong (λ x → x +ₙ R) (gate-yes {t} {gg 0} (v 1 ∸ v 0) (lo 0 (s≤s z≤n)))))
        (arith (v 1 ∸ v 0) R (v 0) (v 1) (NP.m∸n+n≡m (mono 0)) ⟨trans⟩ ih)
  where
    R = rankGE t (applyUpTo (λ i → v (suc (suc i)) ∸ v (suc i) , gg (suc i)) n)
    ih : R +ₙ v 1 ≡ v (suc p)
    ih = tele n (λ i → v (suc i)) (λ i → gg (suc i)) t p p≤n (λ i → mono (suc i))
           (λ i i<p → lo (suc i) (s≤s i<p)) (λ i p≤i i<n → hi (suc i) (s≤s p≤i) (s≤s i<n))
    arith : ∀ a r c d → a +ₙ c ≡ d → (a +ₙ r) +ₙ c ≡ r +ₙ d
    arith a r c d eq =
      trans (+-assoc a r c)
      (trans (cong (λ x → a +ₙ x) (NP.+-comm r c))
      (trans (sym (+-assoc a c r))
      (trans (cong (λ x → x +ₙ r) eq) (NP.+-comm d r))))
    _⟨trans⟩_ : ∀ {x y z : ℕ} → x ≡ y → y ≡ z → x ≡ z
    _⟨trans⟩_ = trans
