{-# OPTIONS --safe --without-K #-}
-- A greatest-maximal-slope producer by scanning a finite enumeration.
--
-- Given a list xs containing every element of the lattice (up to ≈) and decidable ≤, the
-- scan keeps a candidate c ∈ (a, b] that is maximal for the lexicographic key (slope, rank):
-- slope first, ties broken by larger rank (TauCeti's `DegreeMaxAttained.exists_isMaxDestabilizing`
-- argument, with the maximum found by a single pass instead of collecting all ties).
-- Slopes are compared as unnormalised rationals mkℚᵘ (D x − D a) (rank gap − 1), whose order is
-- cross multiplication, so `HN.Slope.G` ≤ 0 is exactly “slope ≤ best slope”.
-- The result is a `HN.Series.Producer`, hence an HN series by `HN.Series.hn`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.FiniteProducer {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Properties as ℕP using ()
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; 1ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties as ℤP using (i-j≡0⇒i≡j; *-comm; ≤-trans; ≤-reflexive; ≤-antisym; i≤j⇒i-j≤0; i-j≤0⇒i≤j; i≤j⇒0≤j-i)
open import Data.Integer.Tactic.RingSolver
open import Data.Rational.Unnormalised.Base as ℚ using (ℚᵘ; mkℚᵘ; ↥_; ↧_) renaming (_≤_ to _≤q_; *≤* to *≤q*)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Lattice.Valued L using (Valuation; Strict; val-cong; module Valuation)
import HN.Slope L as S
import HN.Series L as H

module _ (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y))
         (dec≤ : ∀ x y → Dec (x ≤ y))
         (xs : List A) (cover : ∀ y → Any (y ≈_) xs) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open H.Core V strict D D-cong D-super

  sq : A → A → ℚᵘ
  sq a x = mkℚᵘ (D x - D a) (rk a x ∸ 1)

  -- The key order: slope, then rank.
  Key : A → A → A → Set
  Key a x c = (sq a x ≤q sq a c) × (sq a c ≤q sq a x → val x ≤ₙ val c)

  key-refl : ∀ {a x} → Key a x x
  key-refl = ℚP.≤-refl , λ _ → ℕP.≤-refl

  key-trans : ∀ {a x c d} → Key a x c → Key a c d → Key a x d
  key-trans (xc , xc′) (cd , cd′) =
    ℚP.≤-trans xc cd ,
    λ dx → ℕP.≤-trans (xc′ (ℚP.≤-trans cd dx)) (cd′ (ℚP.≤-trans dx xc))

  key-total : ∀ a x c → Key a x c ⊎ Key a c x
  key-total a x c with sq a x ℚP.≤? sq a c | sq a c ℚP.≤? sq a x | val x ℕP.≤? val c
  ... | yes A | yes B | yes C = inj₁ (A , λ _ → C)
  ... | yes A | yes B | no ¬C = inj₂ (B , λ _ → ℕP.<⇒≤ (ℕP.≰⇒> ¬C))
  ... | yes A | no ¬B | _     = inj₁ (A , λ B → ⊥-elim (¬B B))
  ... | no ¬A | yes B | _     = inj₂ (B , λ A → ⊥-elim (¬A A))
  ... | no ¬A | no ¬B | _     with ℚP.≤-total (sq a x) (sq a c)
  ...   | inj₁ A = ⊥-elim (¬A A)
  ...   | inj₂ B = ⊥-elim (¬B B)

  Cand : A → A → A → Set ℓ₂
  Cand a b x = (a ◁ x) × (x ≤ b)

  sq-≈ : ∀ {a x y} → y ≈ x → sq a y ≡ sq a x
  sq-≈ {a} e = PE.cong₂ (λ u v → mkℚᵘ (u - D a) ((v ∸ val a) ∸ 1)) (D-cong e) (val-cong V e)

  key-≈ : ∀ {a x y d} → y ≈ x → Key a x d → Key a y d
  key-≈ {a} {d = d} e (k₁ , k₂) =
    PE.subst (λ q → q ≤q sq a d) (PE.sym (sq-≈ e)) k₁ ,
    λ h → PE.subst (_≤ₙ val d) (PE.sym (val-cong V e)) (k₂ (PE.subst (λ q → sq a d ≤q q) (sq-≈ e) h))

  cand-≈ : ∀ {a b x y} → y ≈ x → Cand a b x → Cand a b y
  cand-≈ {a} e ((a≤x , a<x) , x≤b) =
    (trans a≤x (reflexive (Eq.sym e)) , PE.subst (val a <ₙ_) (PE.sym (val-cong V e)) a<x) ,
    trans (reflexive e) x≤b

  -- Scan the list, keeping a best candidate for the key order.
  scan : ∀ a b ys c → Cand a b c →
         Σ A λ d → Cand a b d × Key a c d × (∀ y → Any (y ≈_) ys → Cand a b y → Key a y d)
  scan a b [] c cc = c , cc , key-refl , λ y ()
  scan a b (x ∷ ys) c cc with dec≤ a x | val a ℕP.<? val x | dec≤ x b
  ... | yes a≤x | yes a<x | yes x≤b with key-total a x c
  ...   | inj₁ xc with scan a b ys c cc
  ...     | d , cd , kcd , all = d , cd , kcd ,
            λ { y (here e) _ → key-≈ e (key-trans xc kcd) ; y (there h) cy → all y h cy }
  scan a b (x ∷ ys) c cc | yes a≤x | yes a<x | yes x≤b | inj₂ cx with scan a b ys x ((a≤x , a<x) , x≤b)
  ... | d , cd , kxd , all = d , cd , key-trans cx kxd ,
            λ { y (here e) _ → key-≈ e kxd ; y (there h) cy → all y h cy }
  scan a b (x ∷ ys) c cc | no ¬ | _ | _ with scan a b ys c cc
  ... | d , cd , kcd , all = d , cd , kcd ,
        λ { y (here e) cy → ⊥-elim (¬ (proj₁ (proj₁ (cand-≈ (Eq.sym e) cy)))) ; y (there h) cy → all y h cy }
  scan a b (x ∷ ys) c cc | yes _ | no ¬ | _ with scan a b ys c cc
  ... | d , cd , kcd , all = d , cd , kcd ,
        λ { y (here e) cy → ⊥-elim (¬ (proj₂ (proj₁ (cand-≈ (Eq.sym e) cy)))) ; y (there h) cy → all y h cy }
  scan a b (x ∷ ys) c cc | yes _ | yes _ | no ¬ with scan a b ys c cc
  ... | d , cd , kcd , all = d , cd , kcd ,
        λ { y (here e) cy → ⊥-elim (¬ (proj₂ (cand-≈ (Eq.sym e) cy))) ; y (there h) cy → all y h cy }

  ------------------------------------------------------------------
  -- Slope order versus the cross-multiplied function G.

  private
    sucp : ∀ {n} → 0 <ₙ n → suc (n ∸ 1) ≡ n
    sucp {suc n} _ = PE.refl

    pos-rk : ∀ {a x} → a ◁ x → 0 <ₙ rk a x
    pos-rk (_ , a<x) = ℕP.m<n⇒0<n∸m a<x

    comm1 : ∀ r u w s → r * u - w * s ≡ u * r - w * s
    comm1 = solve-∀

  link₁ : ∀ {a x d} → a ◁ x → a ◁ d → sq a x ≤q sq a d → G a (dg a d) (rk a d) x ≤ᶻ 0ℤ
  link₁ {a} {x} {d} ax ad (*≤q* h) = ≤-trans (≤-reflexive (PE.sym G≡)) (i≤j⇒i-j≤0 h′)
    where
    h′ : (D x - D a) * (+ rk a d) ≤ᶻ dg a d * (+ rk a x)
    h′ = PE.subst₂ _≤ᶻ_ (PE.cong (λ n → (D x - D a) * (+ n)) (sucp (pos-rk ad)))
                         (PE.cong (λ n → dg a d * (+ n)) (sucp (pos-rk ax))) h
    G≡ : (D x - D a) * (+ rk a d) - dg a d * (+ rk a x) ≡ G a (dg a d) (rk a d) x
    G≡ = PE.trans (PE.sym (comm1 (+ rk a d) (D x - D a) (dg a d) (+ rk a x)))
           (PE.cong (λ w → (+ rk a d) * (D x - D a) - dg a d * w) (cast (proj₁ ax)))

  link₂ : ∀ {a x d} → a ◁ x → a ◁ d → G a (dg a d) (rk a d) x ≡ 0ℤ → sq a d ≤q sq a x
  link₂ {a} {x} {d} ax ad g0 = *≤q* (PE.subst₂ _≤ᶻ_ (PE.cong (λ n → dg a d * (+ n)) (PE.sym (sucp (pos-rk ax))))
                                                   (PE.cong (λ n → (D x - D a) * (+ n)) (PE.sym (sucp (pos-rk ad)))) h)
    where
    -- G = 0 means (+ rd)(Dx − Da) = dg · (ρx − ρa) = dg · (+ rx).
    e₁ : (+ rk a d) * (D x - D a) - dg a d * (+ rk a x) ≡ 0ℤ
    e₁ = PE.trans (PE.cong (λ w → (+ rk a d) * (D x - D a) - dg a d * w) (cast (proj₁ ax))) g0
    e₂ : (+ rk a d) * (D x - D a) ≡ dg a d * (+ rk a x)
    e₂ = i-j≡0⇒i≡j _ _ e₁
    h : dg a d * (+ rk a x) ≤ᶻ (D x - D a) * (+ rk a d)
    h = ≤-reflexive (PE.trans (PE.sym e₂) (*-comm (+ rk a d) (D x - D a)))

  -- Elements not above a (i.e. ≈ a) have G = 0.
  trivial-G : ∀ {a x p q} → a ≤ x → val x ≤ₙ val a → G a p q x ≡ 0ℤ
  trivial-G {a} {x} {p} {q} a≤x vx≤va = PE.trans (PE.cong₂ (λ u v → (+ q) * u - p * v) dz rz) (zero-lemma (+ q) p)
    where
    x≈a : a ≈ x
    x≈a = strict a≤x (ℕP.≤-antisym (val-mono a≤x) vx≤va)
    dz : D x - D a ≡ 0ℤ
    dz = ℤP.i≡j⇒i-j≡0 (PE.sym (D-cong x≈a))
    rz : ρ x - ρ a ≡ 0ℤ
    rz = ℤP.i≡j⇒i-j≡0 (PE.cong (λ n → + n) (PE.sym (val-cong V x≈a)))
    zero-lemma : ∀ q p → q * 0ℤ - p * 0ℤ ≡ 0ℤ
    zero-lemma = solve-∀

  -- The scan yields a producer.
  producer : H.Core.Producer V strict D D-cong D-super
  producer a b a◁b = record
    { top = d ; above = proj₁ cd ; below = proj₂ cd ; maximal = mx ; greatest = gr }
    where
    r = scan a b xs b (a◁b , reflexive Eq.refl)
    d = proj₁ r
    cd = proj₁ (proj₂ r)
    all = proj₂ (proj₂ (proj₂ r))
    a◁d = proj₁ cd

    mx : Max a b (dg a d) (rk a d)
    mx x a≤x x≤b with ℕP.<-cmp (val a) (val x)
    ... | tri< lt _ _ = link₁ (a≤x , lt) a◁d (proj₁ (key-of x (a≤x , lt) x≤b))
      where
      key-of : ∀ y → a ◁ y → y ≤ b → Key a y d
      key-of y ay y≤b = anyKey y (cover y) (ay , y≤b)
        where anyKey : ∀ y → Any (y ≈_) xs → Cand a b y → Key a y d
              anyKey y _ cy = all y (cover y) cy
    ... | tri≈ _ eq _ = ≤-reflexive (trivial-G {a} {x} {dg a d} {rk a d} a≤x (ℕP.≤-reflexive (PE.sym eq)))
    ... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt (val-mono a≤x))

    attd : Attain a b (dg a d) (rk a d) d
    attd = proj₁ a◁d , proj₂ cd , PE.trans (PE.cong (λ w → w * (D d - D a) - dg a d * (ρ d - ρ a)) (cast (proj₁ a◁d))) (self-G (D d) (D a) (ρ d) (ρ a))
      where
      self-G : ∀ Dd Da rd ra → (rd - ra) * (Dd - Da) - (Dd - Da) * (rd - ra) ≡ 0ℤ
      self-G = solve-∀

    best : ∀ c′ → Attain a b (dg a d) (rk a d) c′ → val c′ ≤ₙ val d
    best c′ (a≤c′ , c′≤b , g0) with val a ℕP.<? val c′
    ... | yes lt = proj₂ (all c′ (cover c′) ((a≤c′ , lt) , c′≤b)) (link₂ (a≤c′ , lt) a◁d g0)
    ... | no ¬lt = ℕP.≤-trans (ℕP.≮⇒≥ ¬lt) (val-mono (proj₁ a◁d))

    gr : ∀ c′ → Attain a b (dg a d) (rk a d) c′ → c′ ≤ d
    gr = greatest-dominates {a} {b} {dg a d} {rk a d} {d} mx attd best
