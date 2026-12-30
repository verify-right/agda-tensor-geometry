{-# OPTIONS --safe --without-K #-}
-- Prices of (3 , j) on the product Strassen preorder ℕ × ℕ with base κ = (2 , 1).
--
-- (3 , 1) ≲ κ², so 2 is an upper price. (3 , 1)³ = (27 , 1) ≲ (32 , 1) = κ⁵, so 5/3 is
-- also a price and the lower bound 2 fails. If b > 0 and 2^a ≤ 3^b, every price of (3 , j)
-- is at least a/b: the first component of the asymptotic comparison is 3^(q n) ≤ f(n) 2^(p n),
-- a gap 3^q > 2^p contradicts the subexponential bound on f, and 2^(a q) ≤ 3^(b q) ≤ 2^(b p)
-- gives a q ≤ b p. `CostSatLift.lb-lift` is the saturation form of that bound.
-- The greatest a ≤ 2b with 2^a ≤ 3^b is computed by a finite scan. The resulting lower bound
-- is available to a pin in the saturation. It is not cancellation in the original relation.
-- No witness relation W is postulated.
module Algebra.CostPinSecond where

open import Algebra.StrassenPreorderProduct using (ℕ²; isStrassenPreorder; _≲_; cast)
open import Algebra.Bundles using (CommutativeSemiring; CommutativeMonoid)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticCostRelation using (module NatLemmas; asymptoticCost)
open import Algebra.SubexponentialSequence using (Subexp)
open import Algebra.SubexponentialConstant using (subexp-const)
open import Algebra.CostSaturation using (CostRelation; module Saturation)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; _^_; nonZero)
  renaming (_*_ to _*ℕ_)
open import Data.Nat.Properties as NP
  using ( ≤-trans; ≤-reflexive; *-monoʳ-≤; *-monoˡ-≤; ^-monoˡ-≤; ^-monoʳ-<; ^-monoˡ-<
        ; ^-*-assoc; ^-distribʳ-*; *-assoc; *-comm; 1+n≰n; n≤1+n; <⇒≱; ≰⇒> )
  renaming (*-identityˡ to *-idˡℕ; *-identityʳ to *-idʳℕ)
open import Data.Nat.Properties using () renaming (_≤?_ to _≤ℕ?_)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ; Positive; NonZero; _/_; 1/_)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Rational.Properties as QP
  using ( ≤-refl; *-monoʳ-≤-nonNeg; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos
        ; *-inverseʳ; +-mono-≤
        ; pos+nonNeg⇒pos; pos⇒nonZero; nonNegative⁻¹; _≤?_ )
  renaming (≤-trans to ≤ℚ-trans; ≤-reflexive to ≤ℚ-reflexive; *-identityʳ to *-idʳℚ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Nullary.Negation.Core using (¬_)

open CommutativeSemiring ℕ² renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans; *-assoc to *-assocˡ; *-comm to *-commˡ)
open IsStrassenPreorder isStrassenPreorder

private
  κ : Carrier
  κ = 2 , 1

  MM : CommutativeMonoid _ _
  MM = *-commutativeMonoid

open NatLemmas MM using (nq; nq-*; nq-nn)

price : CostRelation MM _
price = asymptoticCost ℕ² isStrassenPreorder κ

open CostRelation price using () renaming (C to Price)

-- A componentwise inequality is asymptotic, with constant overhead 1.
≲-AL : ∀ {x y} → x ≲ y → AsymptoticLe ℕ² isPreorder mul-mono x y
≲-AL h = (λ _ → 1) , subexp-const 1 (s≤s z≤n) ,
  λ n _ → ≲-trans (pw n) (≲-reflexive (≈sym (≈trans (*-cong (+-identityʳ 1#) (refl , refl)) (*-identityˡ _))))
  where
  pw : ∀ n → pow ℕ² _ n ≲ pow ℕ² _ n
  pw zero = ≲-refl
  pw (suc n) = mul-mono h (pw n)

2ℚ : ℚ
2ℚ = 1ℚ +ℚ 1ℚ

-- Upper price. (3 , 1) ≲ (4 , 1) = κ · κ, denominator 1.
price-2 : Price (3 , 1) 2ℚ
price-2 = 2 , 0 , ≤ℚ-reflexive refl , ≲-AL (s≤s (s≤s (s≤s z≤n)) , s≤s z≤n)

fiveThirds : ℚ
fiveThirds = + 5 / 3

-- (27 , 1) ≲ (32 , 1) is the representation 5/3.
price-5/3 : Price (3 , 1) fiveThirds
price-5/3 = 5 , 2 , from-yes (nq 5 ≤? (nq 3 *ℚ fiveThirds)) , ≲-AL (from-yes (27 ≤ℕ? 32) , s≤s z≤n)

-- 5/3 is a price and 2 is not ≤ 5/3, so 2 is not a lower bound.
not-lb-2 : ¬ (∀ u → Price (3 , 1) u → 2ℚ ℚ.≤ u)
not-lb-2 h = from-no (2ℚ ≤? fiveThirds) (h fiveThirds price-5/3)

private
  pow-proj₁ : ∀ x n → proj₁ (pow ℕ² x n) ≡ proj₁ x ℕ.^ n
  pow-proj₁ x zero = refl
  pow-proj₁ x (suc n) = cong (proj₁ x ℕ.*_) (pow-proj₁ x n)

  cast₁ : ∀ m → proj₁ (natCast ℕ² m) ≡ m
  cast₁ m = proj₁ (cast m)

  nq-mono : ∀ {a b} → a ≤ b → nq a ℚ.≤ nq b
  nq-mono {b = b} z≤n = nonNegative⁻¹ (nq b) {{nq-nn b}}
  nq-mono (s≤s p) = +-mono-≤ (≤-refl {1ℚ}) (nq-mono p)

  nq-pos : ∀ q → Positive (nq (suc q))
  nq-pos q = pos+nonNeg⇒pos 1ℚ (nq q) {{nq-nn q}}

  instance
    nq-suc-pos : ∀ {q} → Positive (nq (suc q))
    nq-suc-pos {q} = nq-pos q
    pos-nz : ∀ {q} → {{Positive q}} → NonZero q
    pos-nz {q} = pos⇒nonZero q

  pow-inv : ∀ {a b n} → 1 ≤ n → a ℕ.^ n ≤ b ℕ.^ n → a ≤ b
  pow-inv {a} {b} {suc n} _ h with a ≤ℕ? b
  ... | yes p = p
  ... | no ¬p = ⊥-elim (<⇒≱ (^-monoˡ-< (suc n) {{nonZero}} (≰⇒> ¬p)) h)

  exp2-inv : ∀ {m n} → 2 ℕ.^ m ≤ 2 ℕ.^ n → m ≤ n
  exp2-inv {m} {n} h with m ≤ℕ? n
  ... | yes p = p
  ... | no ¬p = ⊥-elim (<⇒≱ (^-monoʳ-< 2 (s≤s (s≤s z≤n)) (≰⇒> ¬p)) h)

  open +-*-Solver

  sq : ∀ B → suc B *ℕ suc B ≡ suc (B *ℕ suc (suc B))
  sq = solve 1 (λ B → (con 1 :+ B) :* (con 1 :+ B) := con 1 :+ (B :* (con 2 :+ B))) refl

  push* : ∀ f b k → (f *ℕ b) *ℕ k ≡ (f *ℕ k) *ℕ b
  push* f b k = trans (*-assoc f b k) (trans (cong (f *ℕ_) (*-comm b k)) (sym (*-assoc f k b)))

  no-gap : ∀ {Q p} (f : ℕ → ℕ) → Subexp f
         → (∀ n → 1 ≤ n → 3 ℕ.^ (Q *ℕ n) ≤ f n *ℕ 2 ℕ.^ (p *ℕ n))
         → 3 ℕ.^ Q ≤ 2 ℕ.^ p
  no-gap {Q} {p} f sf h with (3 ℕ.^ Q) ≤ℕ? (2 ℕ.^ p)
  ... | yes ok = ok
  ... | no ¬ok =
    let A = 3 ℕ.^ Q
        B = 2 ℕ.^ p
        k = suc B
        A≥k : k ≤ A
        A≥k = ≰⇒> ¬ok
        N , above = sf k (s≤s z≤n)
        n = suc N
        fn≤ : f n *ℕ k ℕ.^ n ≤ suc k ℕ.^ n
        fn≤ = proj₁ (above n (n≤1+n N))
        An≤ : A ℕ.^ n ≤ f n *ℕ B ℕ.^ n
        An≤ = ≤-trans (≤-reflexive (^-*-assoc 3 Q n))
               (≤-trans (h n (s≤s z≤n)) (*-monoʳ-≤ (f n) (≤-reflexive (sym (^-*-assoc 2 p n)))))
        step : (A *ℕ k) ℕ.^ n ≤ (suc k *ℕ B) ℕ.^ n
        step = ≤-trans (≤-reflexive (^-distribʳ-* n A k))
              (≤-trans (*-monoˡ-≤ (k ℕ.^ n) An≤)
              (≤-trans (≤-reflexive (push* (f n) (B ℕ.^ n) (k ℕ.^ n)))
              (≤-trans (*-monoˡ-≤ (B ℕ.^ n) fn≤)
                       (≤-reflexive (sym (^-distribʳ-* n (suc k) B))))))
        Ak≤ : A *ℕ k ≤ B *ℕ suc k
        Ak≤ = ≤-trans (pow-inv {a = A *ℕ k} {b = suc k *ℕ B} {n = n} (s≤s z≤n) step)
                      (≤-reflexive (*-comm (suc k) B))
        big : suc (B *ℕ suc k) ≤ A *ℕ k
        big = ≤-trans (≤-reflexive (sym (sq B))) (*-monoˡ-≤ k A≥k)
    in ⊥-elim (1+n≰n (≤-trans big Ak≤))

  first≤ : ∀ j Q p n f →
      pow ℕ² (pow ℕ² (3 , j) Q) n ≲ (natCast ℕ² f * pow ℕ² (pow ℕ² κ p) n)
    → 3 ℕ.^ (Q *ℕ n) ≤ f *ℕ 2 ℕ.^ (p *ℕ n)
  first≤ j Q p n f (le , _) = subst₂ _≤_ lhs rhs le
    where
    lhs : proj₁ (pow ℕ² (pow ℕ² (3 , j) Q) n) ≡ 3 ℕ.^ (Q *ℕ n)
    lhs = trans (pow-proj₁ (pow ℕ² (3 , j) Q) n)
            (trans (cong (ℕ._^ n) (pow-proj₁ (3 , j) Q)) (^-*-assoc 3 Q n))
    rhs : proj₁ (natCast ℕ² f * pow ℕ² (pow ℕ² κ p) n) ≡ f *ℕ 2 ℕ.^ (p *ℕ n)
    rhs = cong₂ _*ℕ_ (cast₁ f)
            (trans (pow-proj₁ (pow ℕ² κ p) n)
              (trans (cong (ℕ._^ n) (pow-proj₁ κ p)) (^-*-assoc 2 p n)))

  div-≤ : ∀ {p q r} {{_ : Positive q}} → p ℚ.≤ q *ℚ r → p *ℚ (1/_ q {{pos⇒nonZero q}}) ℚ.≤ r
  div-≤ {p} {q} {r} h =
    *-cancelˡ-≤-pos q (≤ℚ-trans (≤ℚ-reflexive re) h)
    where
    swap : ∀ q p inv → q *ℚ (p *ℚ inv) ≡ p *ℚ (q *ℚ inv)
    swap = solve-∀
    re : q *ℚ (p *ℚ (1/_ q {{pos⇒nonZero q}})) ≡ p
    re = trans (swap q p (1/_ q {{pos⇒nonZero q}})) (trans (cong (p *ℚ_) (*-inverseʳ q {{pos⇒nonZero q}})) (*-idʳℚ p))

-- a/b as a rational, for b = suc b₀.
ratio : ℕ → ℕ → ℚ
ratio a b = nq a *ℚ (1/_ (nq (suc b)) {{pos⇒nonZero (nq (suc b)) {{pos+nonNeg⇒pos 1ℚ (nq b) {{nq-nn b}}}}}})

-- Every price of (3 , j) is at least a/(b+1) when 2^a ≤ 3^(b+1).
price-lb : ∀ a b j u → 2 ℕ.^ a ≤ 3 ℕ.^ suc b → Price (3 , j) u → ratio a b ℚ.≤ u
price-lb a b j u 2a≤3 (p , q , ple , f , sf , hf) =
  div-≤ {{pos+nonNeg⇒pos 1ℚ (nq b) {{nq-nn b}}}} (cleared ple)
  where
  Q = suc q
  3Q≤2p : 3 ℕ.^ Q ≤ 2 ℕ.^ p
  3Q≤2p = no-gap {Q = Q} {p = p} f sf (λ n n≥1 → first≤ j Q p n (f n) (hf n n≥1))
  exp : 2 ℕ.^ (a *ℕ Q) ≤ 2 ℕ.^ (suc b *ℕ p)
  exp = ≤-trans (≤-reflexive (sym (^-*-assoc 2 a Q)))
       (≤-trans (^-monoˡ-≤ Q 2a≤3)
       (≤-trans (≤-reflexive (trans (^-*-assoc 3 (suc b) Q) (cong (3 ℕ.^_) (*-comm (suc b) Q))))
       (≤-trans (≤-reflexive (sym (^-*-assoc 3 Q (suc b))))
       (≤-trans (^-monoˡ-≤ (suc b) 3Q≤2p)
                (≤-reflexive (trans (^-*-assoc 2 p (suc b)) (cong (2 ℕ.^_) (*-comm p (suc b)))))))))
  aQ≤bp : a *ℕ Q ≤ suc b *ℕ p
  aQ≤bp = exp2-inv exp
  cleared : nq p ℚ.≤ nq Q *ℚ u → nq a ℚ.≤ nq (suc b) *ℚ u
  cleared ple =
    *-cancelˡ-≤-pos (nq Q) {{pos+nonNeg⇒pos 1ℚ (nq q) {{nq-nn q}}}}
      (≤ℚ-trans (≤ℚ-reflexive (left (nq a) (nq Q)))
        (≤ℚ-trans (≤ℚ-reflexive (sym (nq-* a Q)))
          (≤ℚ-trans (nq-mono aQ≤bp)
            (≤ℚ-trans (≤ℚ-reflexive (nq-* (suc b) p))
              (≤ℚ-trans (*-monoˡ-≤-nonNeg (nq (suc b)) {{nq-nn (suc b)}} ple)
                       (≤ℚ-reflexive (right (nq (suc b)) (nq Q) u)))))))
    where
    left : ∀ x y → y *ℚ x ≡ x *ℚ y
    left = solve-∀
    right : ∀ b q u → b *ℚ (q *ℚ u) ≡ q *ℚ (b *ℚ u)
    right = solve-∀

open import Algebra.CostSatLift MM price using (lb-lift)

-- The same numbers, as a lower bound of the saturation.
lb-ratio : ∀ a b j → 2 ℕ.^ a ≤ 3 ℕ.^ suc b → Saturation.LowerBound MM price (3 , j) (ratio a b)
lb-ratio a b j hyp = lb-lift (λ u pr → price-lb a b j u hyp pr)

-- 8 ≤ 9, so 3/2 is a saturation lower bound of (3 , 1), and of (3 , 0).
lb-3/2 : ∀ j → Saturation.LowerBound MM price (3 , j) (ratio 3 1)
lb-3/2 j = lb-ratio 3 1 j (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))

-- Largest a ≤ 2b with 2^a ≤ 3^b. One more exponent fails, or a has reached 2b.
largest : ∀ b → Σ ℕ λ a → a ≤ 2 *ℕ b × (2 ℕ.^ a ≤ 3 ℕ.^ b) × (a ≡ 2 *ℕ b ⊎ 3 ℕ.^ b < 2 ℕ.^ suc a)
largest b = go (2 *ℕ b)
  where
  one≤ : ∀ n → 1 ≤ 3 ℕ.^ n
  one≤ zero = s≤s z≤n
  one≤ (suc n) =
    ≤-trans (one≤ n)
      (≤-trans (≤-reflexive (sym (*-idˡℕ (3 ℕ.^ n))))
               (*-monoˡ-≤ (3 ℕ.^ n) (s≤s (z≤n {2}))))
  go : ∀ bound → Σ ℕ λ a → a ≤ bound × (2 ℕ.^ a ≤ 3 ℕ.^ b) × (a ≡ bound ⊎ 3 ℕ.^ b < 2 ℕ.^ suc a)
  go zero = 0 , z≤n , one≤ b , inj₁ refl
  go (suc bound) with go bound
  ... | a , a≤ , p , inj₂ gt = a , ≤-trans a≤ (n≤1+n bound) , p , inj₂ gt
  ... | a , a≤ , p , inj₁ refl with (2 ℕ.^ suc a) ≤ℕ? (3 ℕ.^ b)
  ...   | yes q = suc a , s≤s a≤ , q , inj₁ refl
  ...   | no ¬q = a , ≤-trans a≤ (n≤1+n bound) , p , inj₂ (≰⇒> ¬q)
