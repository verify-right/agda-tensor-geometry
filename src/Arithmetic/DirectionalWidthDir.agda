{-# OPTIONS --safe --without-K #-}
-- Directional width of lists of rational points in directions u ∈ K², K an ordered domain.
--
-- Points stay in ℚ²; a direction u = (u₁,u₂) ∈ K² gives ⟨u,p⟩ = u₁ ι p₁ + u₂ ι p₂ ∈ K, with
-- ι : ℚ → K an `Embedding`. With ⟨u,·⟩ in K the laws of Arithmetic.DirectionalWidth hold with
-- the same proofs:
--
--   wid u A = max ⟨u,A⟩ − min ⟨u,A⟩ = supp u A + supp (−u) A
--   wid-hull, wid-point, wid-mono, wid-sub          (hull invariance, submodularity)
--   wid-vertices   wid u V = ½ Σᵢ |⟨u,eᵢ⟩|           (V = vertices of a rational polygon P)
--   wDirD-vertices wDirD D V = ½ Σᵢ cabD D eᵢ
--
-- `wid-vertices` is the projection identity of Arithmetic.ProjectionChainOver applied to the
-- embedding of P (Arithmetic.ProjectionChainEmbed).  Directions in ℚ² are the special case
-- (ι u₁, ι u₂): Arithmetic.DirectionalWidthK is then recovered up to ι.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.OrderedOperations using (standard; module Laws)
module Arithmetic.DirectionalWidthDir (K : OrderedDomain) (E : Embedding K) where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PlanarHull using (InHull; hull-point; hull-empty; comb; mass; Admissible)
import Arithmetic.ChainSpreadOver K (standard K) as C
import Arithmetic.ProjectionChain as R
import Arithmetic.ProjectionChainEmbed K E as Em
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Arithmetic.RadicalArchimedean using (module Over)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open OrderedDomain K
open Lemmas K
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Arithmetic.OrderedOperations using (Operations)
open Operations (standard K) using (_⊔_; ∣_∣)
private module Q = Laws K (standard K)
open Over K E using (ι-neg)

Dir : Set
Dir = Carrier × Carrier

-- ⟨u,p⟩ for u ∈ K², p ∈ ℚ².
dotP : Dir → Point → Carrier
dotP u p = P.dot u (Em.embedVec p)

negD : Dir → Dir
negD = P.neg

dotP-neg : ∀ u q → dotP (negD u) q ≡ - dotP u q
dotP-neg (u₁ , u₂) (q₁ , q₂) = solve 4 (λ u₁ u₂ a b → ((:- u₁) :* a :+ (:- u₂) :* b) := (:- (u₁ :* a :+ u₂ :* b))) refl u₁ u₂ (ι q₁) (ι q₂)

------------------------------------------------------------------------
-- Maximum of ⟨u,·⟩ over a finite list

record IsMax (u : Dir) (A : List Point) (m : Carrier) : Set where
  constructor ismax
  field
    attained : ∃ λ p → p ∈ A × dotP u p ≡ m
    bound    : ∀ {p} → p ∈ A → dotP u p ≤ m

max-exists : ∀ u x A → ∃ λ m → IsMax u (x ∷ A) m
max-exists u x [] = dotP u x , ismax (x , here refl , refl) (λ { (here refl) → ≤-refl })
max-exists u x (y ∷ A) with max-exists u y A
... | m , M = dotP u x ⊔ m , ismax att bd
  where
  att : ∃ λ p → p ∈ (x ∷ y ∷ A) × dotP u p ≡ dotP u x ⊔ m
  att with Q.⊔-sel (dotP u x) m
  ... | inj₁ eq = x , here refl , sym eq
  ... | inj₂ eq with IsMax.attained M
  ...   | p , p∈ , e = p , there p∈ , trans e (sym eq)
  bd : ∀ {p} → p ∈ (x ∷ y ∷ A) → dotP u p ≤ dotP u x ⊔ m
  bd (here refl) = Q.p≤p⊔q _ _
  bd (there q) = ≤-trans (IsMax.bound M q) (Q.p≤q⊔p (dotP u x) m)

support-union : ∀ {u A B a b} → IsMax u A a → IsMax u B b → IsMax u (A ++ B) (a ⊔ b)
support-union {u} {A} {B} {a} {b} MA MB = ismax att bd
  where
  att : ∃ λ p → p ∈ (A ++ B) × dotP u p ≡ a ⊔ b
  att with Q.⊔-sel a b
  ... | inj₁ eq with IsMax.attained MA
  ...   | p , p∈ , e = p , ∈-++⁺ˡ p∈ , trans e (sym eq)
  att | inj₂ eq with IsMax.attained MB
  ...   | p , p∈ , e = p , ∈-++⁺ʳ A p∈ , trans e (sym eq)
  bd : ∀ {p} → p ∈ (A ++ B) → dotP u p ≤ a ⊔ b
  bd {p} m with ∈-++⁻ A m
  ... | inj₁ q = ≤-trans (IsMax.bound MA q) (Q.p≤p⊔q a b)
  ... | inj₂ q = ≤-trans (IsMax.bound MB q) (Q.p≤q⊔p a b)

support-mono : ∀ {u A B a b} → IsMax u A a → IsMax u B b → (∀ {p} → p ∈ A → p ∈ B) → a ≤ b
support-mono MA MB sub with IsMax.attained MA
... | p , p∈ , e = subst (λ t → t ≤ _) e (IsMax.bound MB (sub p∈))

support-sub : ∀ {u A B I a b i} → IsMax u A a → IsMax u B b → IsMax u I i →
  (∀ {p} → p ∈ I → p ∈ A) → (∀ {p} → p ∈ I → p ∈ B) → (a ⊔ b) + i ≤ a + b
support-sub {a = a} {b} {i} MA MB MI IA IB with Q.⊔-sel a b
... | inj₁ eq = ≤-trans (+-monoˡ-≤ i (≤-reflexive eq)) (+-monoʳ-≤ a (support-mono MI MB IB))
... | inj₂ eq = ≤-trans (+-monoˡ-≤ i (≤-reflexive eq)) (≤-trans (+-monoʳ-≤ b (support-mono MI MA IA)) (≤-reflexive (+-comm b a)))

IsMax-unique : ∀ {u A a b} → IsMax u A a → IsMax u A b → a ≡ b
IsMax-unique Ma Mb = ≤-antisym (support-mono Ma Mb (λ p → p)) (support-mono Mb Ma (λ p → p))

------------------------------------------------------------------------
-- Total support value and width

supp : Dir → List Point → Carrier
supp u [] = 0#
supp u (x ∷ A) = proj₁ (max-exists u x A)

maxOf : ∀ u {A x} → x ∈ A → IsMax u A (supp u A)
maxOf u {[]} ()
maxOf u {y ∷ A} _ = proj₂ (max-exists u y A)

supp-IsMax : ∀ {u A a x} → x ∈ A → IsMax u A a → supp u A ≡ a
supp-IsMax x∈A M = IsMax-unique (maxOf _ x∈A) M

wid : Dir → List Point → Carrier
wid u A = supp u A + supp (negD u) A

private
  rearr : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  rearr = λ p q r s → solve 4 (λ p q r s → ((p :+ q) :+ (r :+ s)) := ((p :+ r) :+ (q :+ s))) refl p q r s

  ≤-cast : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x′ ≤ y′ → x ≤ y
  ≤-cast refl refl h = h

wid-point : ∀ u x → wid u (x ∷ []) ≡ 0#
wid-point u x = trans (cong₂ _+_ (supp-IsMax (here refl) (single u)) (supp-IsMax (here refl) (single (negD u))))
  (trans (cong (λ t → dotP u x + t) (dotP-neg u x)) (+-inverseʳ (dotP u x)))
  where
  single : ∀ v → IsMax v (x ∷ []) (dotP v x)
  single v = ismax (x , here refl , refl) (λ { (here refl) → ≤-refl })

supp-mono : ∀ u {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → supp u A ≤ supp u B
supp-mono u {x = x} x∈A AB = support-mono (maxOf u x∈A) (maxOf u (AB x∈A)) AB

wid-mono : ∀ u {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wid u A ≤ wid u B
wid-mono u x∈A AB = +-mono-≤ (supp-mono u x∈A AB) (supp-mono (negD u) x∈A AB)

supp-++ : ∀ u {A B x y} → x ∈ A → y ∈ B → supp u (A ++ B) ≡ supp u A ⊔ supp u B
supp-++ u x∈A y∈B = supp-IsMax (∈-++⁺ˡ x∈A) (support-union (maxOf u x∈A) (maxOf u y∈B))

wid-sub : ∀ u {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wid u (A ++ B) + wid u I ≤ wid u A + wid u B
wid-sub u {A} {B} {I} x∈I IA IB = ≤-cast eqL (rearr (supp u A) (supp (negD u) A) (supp u B) (supp (negD u) B)) (+-mono-≤ (sup u) (sup (negD u)))
  where
  xA = IA x∈I
  xB = IB x∈I
  sup : ∀ v → (supp v A ⊔ supp v B) + supp v I ≤ supp v A + supp v B
  sup v = support-sub (maxOf v xA) (maxOf v xB) (maxOf v x∈I) IA IB
  eqL : wid u (A ++ B) + wid u I ≡ ((supp u A ⊔ supp u B) + supp u I) + ((supp (negD u) A ⊔ supp (negD u) B) + supp (negD u) I)
  eqL = trans (cong₂ (λ a b → (a + b) + wid u I) (supp-++ u xA xB) (supp-++ (negD u) xA xB))
              (rearr (supp u A ⊔ supp u B) (supp (negD u) A ⊔ supp (negD u) B) (supp u I) (supp (negD u) I))

------------------------------------------------------------------------
-- A half-plane containing a list contains its hull (hull invariance)

private
  ι-lin : ∀ w a c → ι (w *ℚ a +ℚ c) ≡ ι w * ι a + ι c
  ι-lin w a c = trans (ι-+ _ _) (cong (_+ ι c) (ι-* w a))

  dot-comb : ∀ u w p c → dotP u (add (scale w p) c) ≡ ι w * dotP u p + dotP u c
  dot-comb (u₁ , u₂) w (p₁ , p₂) (c₁ , c₂) =
    trans (cong₂ _+_ (cong (u₁ *_) (ι-lin w p₁ c₁)) (cong (u₂ *_) (ι-lin w p₂ c₂)))
      (solve 7 (λ u₁ u₂ w a b c d → (u₁ :* (w :* a :+ c) :+ u₂ :* (w :* b :+ d)) := (w :* (u₁ :* a :+ u₂ :* b) :+ (u₁ :* c :+ u₂ :* d)))
        refl u₁ u₂ (ι w) (ι p₁) (ι p₂) (ι c₁) (ι c₂))

  dot-zero : ∀ u → dotP u (0ℚ , 0ℚ) ≡ 0#
  dot-zero (u₁ , u₂) = trans (cong₂ _+_ (cong (u₁ *_) ι-0) (cong (u₂ *_) ι-0))
    (trans (cong₂ _+_ (*-zeroʳ u₁) (*-zeroʳ u₂)) (+-identityˡ 0#))

  go-hull : ∀ {A} u k → (∀ {a} → a ∈ A → dotP u a ≤ k) → ∀ ws → All (Admissible A) ws →
    dotP u (comb ws) ≤ ι (mass ws) * k
  go-hull u k h [] [] = ≤-reflexive (trans (dot-zero u) (sym (trans (cong (_* k) ι-0) (*-zeroˡ k))))
  go-hull u k h ((w , p) ∷ ws) ((0≤w , p∈A) ∷ al) =
    subst (_≤ ι (w +ℚ mass ws) * k) (sym (dot-comb u w p (comb ws)))
      (subst (ι w * dotP u p + dotP u (comb ws) ≤_) (sym (trans (cong (_* k) (ι-+ w (mass ws))) (distribʳ (ι w) (ι (mass ws)) k)))
        (+-mono-≤ (*-monoˡ-≤-nonneg (ι w) (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤w)) (h p∈A)) (go-hull u k h ws al)))
    where distribʳ : ∀ a b c → (a + b) * c ≡ a * c + b * c
          distribʳ = λ a b c → solve 3 (λ a b c → ((a :+ b) :* c) := (a :* c :+ b :* c)) refl a b c

hull-halfplane : ∀ {A x} u k → (∀ {a} → a ∈ A → dotP u a ≤ k) → InHull A x → dotP u x ≤ k
hull-halfplane {A} {x} u k h (ws , al , m1 , c) =
  subst (λ y → dotP u y ≤ k) c (subst (dotP u (comb ws) ≤_) (trans (cong (λ t → ι t * k) m1) (trans (cong (_* k) ι-1) (*-identityˡ′ k))) (go-hull u k h ws al))
  where *-identityˡ′ : ∀ k → 1# * k ≡ k
        *-identityˡ′ = λ k → solve 1 (λ k → (con (+ 1) :* k) := k) refl k

supp-hull : ∀ u {A B x} → x ∈ A → (∀ {y} → y ∈ A → InHull B y) → supp u A ≤ supp u B
supp-hull u {A} {[]} x∈A h = ⊥-elim (hull-empty (h x∈A))
supp-hull u {A} {y ∷ B} x∈A h with IsMax.attained (maxOf u x∈A)
... | p , p∈A , e = subst (_≤ supp u (y ∷ B)) e
  (hull-halfplane u (supp u (y ∷ B)) (IsMax.bound (maxOf u (here refl))) (h p∈A))

wid-hull : ∀ u {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wid u A ≡ wid u B
wid-hull u {[]} {[]} _ _ = refl
wid-hull u {[]} {y ∷ B} _ BA = ⊥-elim (hull-empty (BA (hull-point (here refl))))
wid-hull u {x ∷ A} {[]} AB _ = ⊥-elim (hull-empty (AB (hull-point (here refl))))
wid-hull u {x ∷ A} {y ∷ B} AB BA = cong₂ _+_ (one u) (one (negD u))
  where
  one : ∀ v → supp v (x ∷ A) ≡ supp v (y ∷ B)
  one v = ≤-antisym (supp-hull v (here refl) (λ m → AB (hull-point m))) (supp-hull v (here refl) (λ m → BA (hull-point m)))
