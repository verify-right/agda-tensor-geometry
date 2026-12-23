{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 for a finite set S on the line y = cy (a segment), from 1-D price laws.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- For S on the line y = cy the set S′ = S ∪ {L, R} lies on that line, and
-- the width of a set Z on the line is the length of the segment conv Z,
-- w Z = ι (max x − min x) (the 1-D case of Arithmetic.WidthMask.wMask-flat).
-- The trace from S′ to S has two cuts, at the end points a = min S and
-- c = max S:  S′ ⇒ S ∪ {R} ⇒ S.  The hexagon bound is
-- 2t ≤ 2ρ + 2a′ for a′ the length of (t − ρ, ρ).
--
-- Price laws used (`PriceLaws1D`), for sets on the line:
--   cut-sub  price Z ≤ price Z′ + price Z⁻ when Z ⊆ Z′ ∪ Z⁻ and the widths add up
--            (Lemma A.8, one dimension);
--   flat≤    price Z ≤ w Z                  (Lemma A.9, one dimension).
-- Together they give e Z′ ≤ e Z, e = w − price, for each cut.
module Arithmetic.A10Collinear where

open import Arithmetic.A10Compare using (module Excess)
open import Arithmetic.A10Finite using (InSquare; far-set)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_; _++_; []; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _⊔_; _⊓_)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Extent of a finite set of points along the x-axis

hiS loS : ℚ → List Vec → ℚ
hiS s = foldr (λ z m → proj₁ z ⊔ m) s
loS s = foldr (λ z m → proj₁ z ⊓ m) s

hiS-seed : ∀ s Zs → s ≤ℚ hiS s Zs
hiS-seed s [] = Q.≤-refl
hiS-seed s (z ∷ Zs) = Q.≤-trans (hiS-seed s Zs) (Q.p≤q⊔p (proj₁ z) _)

hiS-ub : ∀ {s Zs z} → z ∈ Zs → proj₁ z ≤ℚ hiS s Zs
hiS-ub (here refl) = Q.p≤p⊔q _ _
hiS-ub {s} {z ∷ Zs} (there h) = Q.≤-trans (hiS-ub {s} h) (Q.p≤q⊔p (proj₁ z) _)

hiS-lub : ∀ {s B} Zs → s ≤ℚ B → (∀ {z} → z ∈ Zs → proj₁ z ≤ℚ B) → hiS s Zs ≤ℚ B
hiS-lub [] s≤B h = s≤B
hiS-lub (z ∷ Zs) s≤B h = Q.⊔-lub (h (here refl)) (hiS-lub Zs s≤B (h ∘ there))

loS-seed : ∀ s Zs → loS s Zs ≤ℚ s
loS-seed s [] = Q.≤-refl
loS-seed s (z ∷ Zs) = Q.≤-trans (Q.p⊓q≤q (proj₁ z) _) (loS-seed s Zs)

loS-lb : ∀ {s Zs z} → z ∈ Zs → loS s Zs ≤ℚ proj₁ z
loS-lb (here refl) = Q.p⊓q≤p _ _
loS-lb {s} {z ∷ Zs} (there h) = Q.≤-trans (Q.p⊓q≤q (proj₁ z) _) (loS-lb {s} h)

loS-glb : ∀ {s B} Zs → B ≤ℚ s → (∀ {z} → z ∈ Zs → B ≤ℚ proj₁ z) → B ≤ℚ loS s Zs
loS-glb [] B≤s h = B≤s
loS-glb (z ∷ Zs) B≤s h = Q.⊓-glb (h (here refl)) (loS-glb Zs B≤s (h ∘ there))

-- The minimum is attained.
loS-attained : ∀ s Zs → (loS s Zs ≡ s) ⊎ Σ Vec (λ z → z ∈ Zs × proj₁ z ≡ loS s Zs)
loS-attained s [] = inj₁ refl
loS-attained s (z ∷ Zs) with Q.⊓-sel (proj₁ z) (loS s Zs)
... | inj₁ e = inj₂ (z , here refl , sym e)
... | inj₂ e with loS-attained s Zs
...   | inj₁ e′ = inj₁ (trans e e′)
...   | inj₂ (z′ , m , e′) = inj₂ (z′ , there m , trans e′ (sym e))

hi lo width : List Vec → ℚ
hi [] = 0ℚ
hi (p ∷ Zs) = hiS (proj₁ p) Zs
lo [] = 0ℚ
lo (p ∷ Zs) = loS (proj₁ p) Zs
width Z = hi Z -ℚ lo Z

hi-ub : ∀ {Z z} → z ∈ Z → proj₁ z ≤ℚ hi Z
hi-ub {p ∷ Zs} (here refl) = hiS-seed _ Zs
hi-ub {p ∷ Zs} (there h) = hiS-ub h

hi-lub : ∀ {B} p Zs → (∀ {z} → z ∈ (p ∷ Zs) → proj₁ z ≤ℚ B) → hi (p ∷ Zs) ≤ℚ B
hi-lub p Zs h = hiS-lub Zs (h (here refl)) (h ∘ there)

lo-lb : ∀ {Z z} → z ∈ Z → lo Z ≤ℚ proj₁ z
lo-lb {p ∷ Zs} (here refl) = loS-seed _ Zs
lo-lb {p ∷ Zs} (there h) = loS-lb h

lo-glb : ∀ {B} p Zs → (∀ {z} → z ∈ (p ∷ Zs) → B ≤ℚ proj₁ z) → B ≤ℚ lo (p ∷ Zs)
lo-glb p Zs h = loS-glb Zs (h (here refl)) (h ∘ there)

lo-attained : ∀ p Zs → Σ Vec (λ z → z ∈ (p ∷ Zs) × proj₁ z ≡ lo (p ∷ Zs))
lo-attained p Zs with loS-attained (proj₁ p) Zs
... | inj₁ e = p , here refl , sym e
... | inj₂ (z , m , e) = z , there m , e

private
  sub-mono : ∀ {a b c d} → a ≤ℚ b → c ≤ℚ d → a -ℚ d ≤ℚ b -ℚ c
  sub-mono a≤b c≤d = Q.+-mono-≤ a≤b (Q.neg-antimono-≤ c≤d)

  -- Two pieces of a segment: widths add up.
  sum-le : ∀ {h1 l1 h2 l2 q1 p1 q2 p2 h l} →
    h1 ≤ℚ q1 → p1 ≤ℚ l1 → h2 ≤ℚ q2 → p2 ≤ℚ l2 →
    (q1 -ℚ p1) +ℚ (q2 -ℚ p2) ≤ℚ h -ℚ l → (h1 -ℚ l1) +ℚ (h2 -ℚ l2) ≤ℚ h -ℚ l
  sum-le a b c d tot = Q.≤-trans (Q.+-mono-≤ (sub-mono a b) (sub-mono c d)) tot

  -- E − a + (a − E⁻) = E − E⁻ and (c − a) + (E − c) = E − a
  tele : ∀ E a E⁻ → (E -ℚ a) +ℚ (a -ℚ E⁻) ≡ E -ℚ E⁻
  tele = solve-∀

  ordered-pair : ∀ cx t → 0ℚ ≤ℚ t → cx -ℚ t ≤ℚ cx +ℚ t
  ordered-pair cx t 0≤t = Q.≤-trans (Q.+-monoʳ-≤ cx (Q.≤-trans (Q.neg-antimono-≤ 0≤t) (Q.≤-reflexive refl))) (Q.+-monoʳ-≤ cx 0≤t)

  tele2 : ∀ c a E → (c -ℚ a) +ℚ (E -ℚ c) ≡ E -ℚ a
  tele2 = solve-∀

  split-2t : ∀ cx ρ t → (cx +ℚ t) -ℚ (cx -ℚ t) ≡ (ρ +ℚ ρ) +ℚ ((t -ℚ ρ) +ℚ (t -ℚ ρ))
  split-2t = solve-∀

hi-++ : ∀ {B} S Es → (∀ {z} → z ∈ S → proj₁ z ≤ℚ B) → (∀ {z} → z ∈ Es → proj₁ z ≤ℚ B) →
  ∀ {x xs} → S ≡ x ∷ xs → hi (S ++ Es) ≤ℚ B
hi-++ ._ Es hS hE {x} {xs} refl = hi-lub x (xs ++ Es) h
  where
  h : ∀ {z} → z ∈ (x ∷ xs) ++ Es → proj₁ z ≤ℚ _
  h m with ∈-++⁻ (x ∷ xs) m
  ... | inj₁ i = hS i
  ... | inj₂ i = hE i

lo-++ : ∀ {B} S Es → (∀ {z} → z ∈ S → B ≤ℚ proj₁ z) → (∀ {z} → z ∈ Es → B ≤ℚ proj₁ z) →
  ∀ {x xs} → S ≡ x ∷ xs → B ≤ℚ lo (S ++ Es)
lo-++ ._ Es hS hE {x} {xs} refl = lo-glb x (xs ++ Es) h
  where
  h : ∀ {z} → z ∈ (x ∷ xs) ++ Es → _ ≤ℚ proj₁ z
  h m with ∈-++⁻ (x ∷ xs) m
  ... | inj₁ i = hS i
  ... | inj₂ i = hE i

------------------------------------------------------------------------
-- The collinear case in an ordered domain M

module Line (M : OrderedDomain) (EM : Embedding M) (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where
  open Assemble M EM cx cy ρ 0<ρ
  open OrderedDomain M using (Carrier; _≤_; _+_; -_; +-mono-≤; 0#; _*_)
  open Lemmas M hiding (_<_)
  open Embedding EM using (ι; ι-+; ι-*; ι-≤)
  open Lengths M EM using (IsLenK; mkLen)

  OnLine : List Vec → Set
  OnLine Z = ∀ {z} → z ∈ Z → proj₂ z ≡ cy

  -- Width of a set on the line: the length of its segment.
  w : List Vec → Carrier
  w Z = ι (width Z)

  -- Z ⊆ Z′ ∪ Z⁻, all on the line, and the widths of Z′ and Z⁻ add up to at most that of Z.
  record Cut (Z Z′ Z⁻ : List Vec) : Set where
    field
      cover : ∀ {z} → z ∈ Z → z ∈ Z′ ⊎ z ∈ Z⁻
      on-Z : OnLine Z
      on-Z′ : OnLine Z′
      on-Z⁻ : OnLine Z⁻
      widths : width Z′ +ℚ width Z⁻ ≤ℚ width Z

  R1 : List Vec → List Vec → Set
  R1 Z Z′ = Σ (List Vec) (Cut Z Z′)

  -- Lemmas A.8 and A.9 in one dimension, for a price.
  record PriceLaws1D (P : Price) : Set where
    open Price P
    field
      cut-sub : ∀ {Z Z′ Z⁻} → Cut Z Z′ Z⁻ → price Z ≤ price Z′ + price Z⁻
      flat≤ : ∀ {Z} → OnLine Z → price Z ≤ w Z

  -- e Z′ ≤ e Z for a cut: w′ + w⁻ ≤ w and price Z ≤ price Z′ + w⁻.
  step1 : ∀ {P} → PriceLaws1D P → ∀ {Z Z′} → R1 Z Z′ →
    (w Z′ + - Price.price P Z′) ≤ (w Z + - Price.price P Z)
  step1 {P} laws {Z} {Z′} (Z⁻ , c) =
    ≤-trans (≤-reflexive (solve 3 (λ a b d → (a :+ (:- d)) := ((a :+ b) :+ (:- (d :+ b)))) refl (w Z′) (w Z⁻) (price Z′)))
      (+-mono-≤ wsum (neg-antimono-≤ ps))
    where
    open S using (solve; _:+_; :-_; _:=_)
    open Price P
    open PriceLaws1D laws
    open Cut c
    wsum : w Z′ + w Z⁻ ≤ w Z
    wsum = ≤-trans (≤-reflexive (sym (ι-+ _ _))) (ι-≤ widths)
    ps : price Z ≤ price Z′ + w Z⁻
    ps = ≤-trans (cut-sub c) (+-mono-≤ ≤-refl (flat≤ on-Z⁻))

  -- ι u ≤ a for a length a of (u, r).
  len-lower : ∀ u r {a} → 0# ≤ a → a * a ≡ ι (u *ℚ u +ℚ r *ℚ r) → ι u ≤ a
  len-lower u r {a} 0≤a sq with ≤-total (ι u) a
  ... | inj₁ h = h
  ... | inj₂ a≤u = ≤-reflexive (sym (sq-eq-nonneg 0≤a 0≤u eq))
    where
    open S using (solve; _:+_; :-_; _:=_)
    0≤u = ≤-trans 0≤a a≤u
    sq′ : a * a ≡ ι u * ι u + ι r * ι r
    sq′ = trans sq (trans (ι-+ _ _) (cong₂ _+_ (ι-* u u) (ι-* r r)))
    eq : a * a ≡ ι u * ι u
    eq = ≤-antisym (sq-le {u = ι u} {v = a} 0≤a a≤u)
      (≤-trans (≤-trans (≤-reflexive (sym (+-identityʳ (ι u * ι u)))) (+-mono-≤ ≤-refl (square≥0 (ι r)))) (≤-reflexive (sym sq′)))

  ----------------------------------------------------------------
  -- S = x ∷ xs on the line, inside the square

  module For (x : Vec) (xs : List Vec) (inbox : InSquare cx cy ρ (x ∷ xs)) (onl : OnLine (x ∷ xs)) where
    S : List Vec
    S = x ∷ xs

    a c : ℚ
    a = lo S
    c = hi S

    S-lo : ∀ {z} → z ∈ S → cx -ℚ ρ ≤ℚ proj₁ z
    S-lo {z} m = proj₁ (proj₁ (inbox {proj₁ z} {proj₂ z} m))
    S-hi : ∀ {z} → z ∈ S → proj₁ z ≤ℚ cx +ℚ ρ
    S-hi {z} m = proj₂ (proj₁ (inbox {proj₁ z} {proj₂ z} m))

    a-lb : ∀ {z} → z ∈ S → a ≤ℚ proj₁ z
    a-lb = lo-lb
    c-ub : ∀ {z} → z ∈ S → proj₁ z ≤ℚ c
    c-ub = hi-ub
    a-glb : cx -ℚ ρ ≤ℚ a
    a-glb = lo-glb x xs S-lo
    c-lub : c ≤ℚ cx +ℚ ρ
    c-lub = hi-lub x xs S-hi
    a≤x : a ≤ℚ cx +ℚ ρ
    a≤x = Q.≤-trans (a-lb (here refl)) (S-hi (here refl))

    online-++ : ∀ {Es} → (∀ {z} → z ∈ Es → proj₂ z ≡ cy) → OnLine (S ++ Es)
    online-++ {Es} h m with ∈-++⁻ S m
    ... | inj₁ i = onl i
    ... | inj₂ i = h i

    ----------------------------------------------------------------
    -- The cuts of S′ = S ∪ {L, R} at t

    module Cuts (t : ℚ) (ρ<t : ρ <ℚ t) where
      Lp Rp : Vec
      Lp = L cx cy ρ t 0<ρ ρ<t
      Rp = R cx cy ρ t 0<ρ ρ<t

      E E⁻ : ℚ
      E = cx +ℚ t
      E⁻ = cx -ℚ t

      ρ≤t : ρ ≤ℚ t
      ρ≤t = Q.<⇒≤ ρ<t
      0≤t : 0ℚ ≤ℚ t
      0≤t = Q.≤-trans (Q.<⇒≤ 0<ρ) ρ≤t
      S≤E : ∀ {z} → z ∈ S → proj₁ z ≤ℚ E
      S≤E m = Q.≤-trans (S-hi m) (Q.+-monoʳ-≤ cx ρ≤t)
      E⁻≤S : ∀ {z} → z ∈ S → E⁻ ≤ℚ proj₁ z
      E⁻≤S m = Q.≤-trans (Q.+-monoʳ-≤ cx (Q.neg-antimono-≤ ρ≤t)) (S-lo m)
      E⁻≤a : E⁻ ≤ℚ a
      E⁻≤a = Q.≤-trans (Q.+-monoʳ-≤ cx (Q.neg-antimono-≤ ρ≤t)) a-glb
      a≤E : a ≤ℚ E
      a≤E = Q.≤-trans a≤x (Q.+-monoʳ-≤ cx ρ≤t)
      c≤E : c ≤ℚ E
      c≤E = Q.≤-trans c-lub (Q.+-monoʳ-≤ cx ρ≤t)
      E⁻≤E : E⁻ ≤ℚ E
      E⁻≤E = ordered-pair cx t 0≤t

      S′ S₁ Lm Rm : List Vec
      S′ = S ++ Lp ∷ Rp ∷ []
      S₁ = S ++ Rp ∷ []
      Lm = Lp ∷ (a , cy) ∷ []
      Rm = (c , cy) ∷ Rp ∷ []

      cut1 : Cut S′ S₁ Lm
      cut1 = record
        { cover = cov
        ; on-Z = online-++ λ { (here refl) → refl ; (there (here refl)) → refl }
        ; on-Z′ = online-++ λ { (here refl) → refl }
        ; on-Z⁻ = λ { (here refl) → refl ; (there (here refl)) → refl }
        ; widths = sum-le {h1 = hi S₁} {l1 = lo S₁} {h2 = hi Lm} {l2 = lo Lm} {q1 = E} {p1 = a} {q2 = a} {p2 = E⁻} {h = hi S′} {l = lo S′} h1 p1 h2 p2 fin }
        where
        cov : ∀ {z} → z ∈ S′ → z ∈ S₁ ⊎ z ∈ Lm
        cov m with ∈-++⁻ S m
        ... | inj₁ i = inj₁ (∈-++⁺ˡ i)
        ... | inj₂ (here refl) = inj₂ (here refl)
        ... | inj₂ (there (here refl)) = inj₁ (∈-++⁺ʳ S (here refl))
        h1 : hi S₁ ≤ℚ E
        h1 = hi-++ S (Rp ∷ []) S≤E (λ { (here refl) → Q.≤-refl }) refl
        p1 : a ≤ℚ lo S₁
        p1 = lo-++ S (Rp ∷ []) a-lb (λ { (here refl) → a≤E }) refl
        h2 : hi Lm ≤ℚ a
        h2 = hi-lub Lp ((a , cy) ∷ []) λ { (here refl) → E⁻≤a ; (there (here refl)) → Q.≤-refl }
        p2 : E⁻ ≤ℚ lo Lm
        p2 = lo-glb Lp ((a , cy) ∷ []) λ { (here refl) → Q.≤-refl ; (there (here refl)) → E⁻≤a }
        fin : (E -ℚ a) +ℚ (a -ℚ E⁻) ≤ℚ hi S′ -ℚ lo S′
        fin = Q.≤-trans (Q.≤-reflexive (tele E a E⁻))
          (sub-mono (hi-ub {S′} (∈-++⁺ʳ S (there (here refl)))) (lo-lb {S′} (∈-++⁺ʳ S (here refl))))

      cut2 : Cut S₁ S Rm
      cut2 = record
        { cover = cov
        ; on-Z = online-++ λ { (here refl) → refl }
        ; on-Z′ = onl
        ; on-Z⁻ = λ { (here refl) → refl ; (there (here refl)) → refl }
        ; widths = sum-le {h1 = hi S} {l1 = lo S} {h2 = hi Rm} {l2 = lo Rm} {q1 = c} {p1 = a} {q2 = E} {p2 = c} {h = hi S₁} {l = lo S₁} Q.≤-refl Q.≤-refl h2 p2 fin }
        where
        cov : ∀ {z} → z ∈ S₁ → z ∈ S ⊎ z ∈ Rm
        cov m with ∈-++⁻ S m
        ... | inj₁ i = inj₁ i
        ... | inj₂ (here refl) = inj₂ (there (here refl))
        h2 : hi Rm ≤ℚ E
        h2 = hi-lub (c , cy) (Rp ∷ []) λ { (here refl) → c≤E ; (there (here refl)) → Q.≤-refl }
        p2 : c ≤ℚ lo Rm
        p2 = lo-glb (c , cy) (Rp ∷ []) λ { (here refl) → Q.≤-refl ; (there (here refl)) → c≤E }
        a-att : Σ Vec (λ z → z ∈ S × proj₁ z ≡ a)
        a-att = lo-attained x xs
        lo₁ : lo S₁ ≤ℚ a
        lo₁ = Q.≤-trans (lo-lb {S₁} (∈-++⁺ˡ (proj₁ (proj₂ a-att)))) (Q.≤-reflexive (proj₂ (proj₂ a-att)))
        eq : (c -ℚ a) +ℚ (E -ℚ c) ≡ E -ℚ a
        eq = tele2 c a E
        fin : (c -ℚ a) +ℚ (E -ℚ c) ≤ℚ hi S₁ -ℚ lo S₁
        fin = Q.≤-trans (Q.≤-reflexive eq) (sub-mono (hi-ub {S₁} (∈-++⁺ʳ S (here refl))) lo₁)

      -- hexagon bound for a segment: width S′ ≤ 2t = 2ρ + 2(t − ρ)
      width-S′ : width S′ ≤ℚ (ρ +ℚ ρ) +ℚ ((t -ℚ ρ) +ℚ (t -ℚ ρ))
      width-S′ = Q.≤-trans (sub-mono hh ll) (Q.≤-reflexive (split-2t cx ρ t))
        where
        hh : hi S′ ≤ℚ E
        hh = hi-++ S (Lp ∷ Rp ∷ []) S≤E (λ { (here refl) → E⁻≤E ; (there (here refl)) → Q.≤-refl }) refl
        ll : E⁻ ≤ℚ lo S′
        ll = lo-++ S (Lp ∷ Rp ∷ []) E⁻≤S (λ { (here refl) → Q.≤-refl ; (there (here refl)) → E⁻≤E }) refl

    ----------------------------------------------------------------
    -- The collinear data

    colData-of : ∀ (P : Price) → PriceLaws1D P → Col.ColData P S
    colData-of P laws = record
      { w = w
      ; R′ = R1
      ; step = step1 laws
      ; trace = λ e 0<e → trace e 0<e
      ; hex = λ e 0<e {a′} la → hex e 0<e la
      }
      where
      trace : ∀ (e : ℚ) (0<e : 0ℚ <ℚ e) → Excess.CutTrace M (λ Z → w Z + - Price.price P Z) R1 S (far-set cx cy ρ 0<ρ S e 0<e)
      trace e 0<e = record
        { Z_k = S
        ; cuts = (Cuts.Lm t ρ<t , Cuts.cut1 t ρ<t) ◅ (Cuts.Rm t ρ<t , Cuts.cut2 t ρ<t) ◅ ε
        ; same = refl }
        where
        t = farT⁺ ρ e 0<e
        ρ<t = farT⁺-> ρ e 0<e 0<ρ
      hex : ∀ (e : ℚ) (0<e : 0ℚ <ℚ e) {a′} → IsLenK (farT⁺ ρ e 0<e -ℚ ρ , ρ) a′ →
        w (far-set cx cy ρ 0<ρ S e 0<e) ≤ ι (ρ +ℚ ρ) + (a′ + a′)
      hex e 0<e {a′} (mkLen 0≤a sq) =
        ≤-trans (ι-≤ (Cuts.width-S′ t ρ<t))
        (≤-trans (≤-reflexive (trans (ι-+ _ _) (cong (ι (ρ +ℚ ρ) +_) (ι-+ _ _))))
          (+-mono-≤ ≤-refl (+-mono-≤ u≤a u≤a)))
        where
        t = farT⁺ ρ e 0<e
        ρ<t = farT⁺-> ρ e 0<e 0<ρ
        u≤a : ι (t -ℚ ρ) ≤ a′
        u≤a = len-lower (t -ℚ ρ) ρ 0≤a sq

    -- Lemma A.10 for S on the line y = cy: the width of the segment is at most the price.
    a10-collinear : ∀ (P : Price) → PriceLaws1D P → HasRoots M EM →
      NoInfinitesimals (Lengths.group M EM) ι → ι (width S) ≤ Price.price P S
    a10-collinear P laws hr NI = Col.Of.a10-col P S (colData-of P laws) hr NI
