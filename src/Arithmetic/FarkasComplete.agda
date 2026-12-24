{-# OPTIONS --safe --without-K #-}
-- Constructive Farkas lemma over ℚ by Fourier–Motzkin elimination.
--
-- A row  (a , b)  is the inequality  a·x ≤ b  on x : Vec ℚ n.  `Der S r`
-- says that r is a non-negative combination of the rows of S (the cone of S).
--
--   der-sound    If x satisfies S and Der S r, then x satisfies r.
--   farkas       For every finite system S either some x satisfies S, or
--                Der S (0 , b) for some b < 0, i.e. 0 ≤ b < 0 is derived.
--
-- This is the alternative form of Farkas' lemma for systems of inequalities
-- (Schrijver, Theory of Linear and Integer Programming, Wiley 1986, §7.1,
-- Corollary 7.1e).  The proof is the classical one by Fourier–Motzkin
-- elimination (loc. cit. §12.2): normalise the coefficient of the first
-- variable to 1, -1 or 0, add every pair of rows with coefficients 1 and -1
-- to eliminate it, and apply induction.  A solution of the smaller system
-- extends to the first variable because every lower bound is at most every
-- upper bound (`between`).  Derivations in the smaller system embed
-- (`der-map`) in the larger one.  The certificate of infeasibility is a
-- derivation tree, so the result is a program computing a solution or a
-- certificate; `Arithmetic.FarkasCertificate.farkas-sound` is the converse.
module Arithmetic.FarkasComplete where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties as AllP using (++⁺; ++⁻; map⁺; map⁻)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
import Data.Vec.Base as Vec
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _+_; _*_; _-_; _≤_; _<_; 1/_; nonNegative)
import Data.Rational.Base as Q
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)

------------------------------------------------------------------------
-- Vectors, rows, the cone

0ᵛ : ∀ {n} → Vec ℚ n
0ᵛ {zero} = []
0ᵛ {suc n} = 0ℚ ∷ 0ᵛ

_+ᵛ_ : ∀ {n} → Vec ℚ n → Vec ℚ n → Vec ℚ n
_+ᵛ_ = zipWith _+_

scaleᵛ : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
scaleᵛ q = Vec.map (q *_)

dot : ∀ {n} → Vec ℚ n → Vec ℚ n → ℚ
dot [] [] = 0ℚ
dot (c ∷ a) (t ∷ x) = c * t + dot a x

ring₁ : ∀ c c' t d d' → (c + c') * t + (d + d') ≡ (c * t + d) + (c' * t + d')
ring₁ = solve-∀

ring₂ : ∀ q c t d → q * c * t + q * d ≡ q * (c * t + d)
ring₂ = solve-∀

dot-+ : ∀ {n} (a a' x : Vec ℚ n) → dot (a +ᵛ a') x ≡ dot a x + dot a' x
dot-+ [] [] [] = refl
dot-+ (c ∷ a) (c' ∷ a') (t ∷ x) =
  trans (cong₂ _+_ (refl {x = (c + c') * t}) (dot-+ a a' x)) (ring₁ c c' t (dot a x) (dot a' x))

dot-scale : ∀ {n} q (a x : Vec ℚ n) → dot (scaleᵛ q a) x ≡ q * dot a x
dot-scale q [] [] = sym (Q.*-zeroʳ q)
dot-scale q (c ∷ a) (t ∷ x) =
  trans (cong₂ _+_ (refl {x = q * c * t}) (dot-scale q a x)) (ring₂ q c t (dot a x))

dot-0 : ∀ {n} (x : Vec ℚ n) → dot 0ᵛ x ≡ 0ℚ
dot-0 [] = refl
dot-0 (t ∷ x) = trans (cong₂ _+_ (Q.*-zeroˡ t) (dot-0 x)) refl

scale-1 : ∀ {n} (a : Vec ℚ n) → scaleᵛ 1ℚ a ≡ a
scale-1 [] = refl
scale-1 (c ∷ a) = cong₂ _∷_ (Q.*-identityˡ c) (scale-1 a)

record Row (n : ℕ) : Set where
  constructor row
  field
    a : Vec ℚ n
    b : ℚ
open Row

Sat : ∀ {n} → Vec ℚ n → Row n → Set
Sat x r = dot (a r) x ≤ b r

_⊕_ : ∀ {n} → Row n → Row n → Row n
row a b ⊕ row a' b' = row (a +ᵛ a') (b + b')

_⊙_ : ∀ {n} → ℚ → Row n → Row n
q ⊙ row a b = row (scaleᵛ q a) (q * b)

data Der {n} (S : List (Row n)) : Row n → Set where
  ax   : ∀ {r} → r ∈ S → Der S r
  zero : Der S (row 0ᵛ 0ℚ)
  add  : ∀ {r s} → Der S r → Der S s → Der S (r ⊕ s)
  scl  : ∀ {q r} → 0ℚ ≤ q → Der S r → Der S (q ⊙ r)

der-sound : ∀ {n} {S : List (Row n)} {x} {r} → All (Sat x) S → Der S r → Sat x r
der-sound sat (ax m) = All.lookup sat m
der-sound {x = x} sat zero = Q.≤-reflexive (dot-0 x)
der-sound {x = x} sat (add {row a b} {row a' b'} d e) =
  subst (_≤ _) (sym (dot-+ a a' x)) (Q.+-mono-≤ (der-sound sat d) (der-sound sat e))
der-sound {x = x} sat (scl {q} {row a b} q≥0 d) =
  subst (_≤ _) (sym (dot-scale q a x))
    (Q.*-monoˡ-≤-nonNeg q {{nonNegative q≥0}} (der-sound sat d))

-- Derivations transported along a map that preserves the cone operations.
der-map : ∀ {m k} (φ : Row m → Row k) {S : List (Row m)} {T : List (Row k)}
  → φ (row 0ᵛ 0ℚ) ≡ row 0ᵛ 0ℚ
  → (∀ r s → φ (r ⊕ s) ≡ φ r ⊕ φ s)
  → (∀ q r → φ (q ⊙ r) ≡ q ⊙ φ r)
  → (∀ {r} → r ∈ S → Der T (φ r))
  → ∀ {r} → Der S r → Der T (φ r)
der-map φ hz ha hs h (ax m) = h m
der-map φ hz ha hs h zero = subst (Der _) (sym hz) zero
der-map φ hz ha hs h (add {r} {s} d e) =
  subst (Der _) (sym (ha r s)) (add (der-map φ hz ha hs h d) (der-map φ hz ha hs h e))
der-map φ hz ha hs h (scl {q} {r} q≥0 d) =
  subst (Der _) (sym (hs q r)) (scl q≥0 (der-map φ hz ha hs h d))

------------------------------------------------------------------------
-- Embedding of rows in one more variable (coefficient 0)

ι : ∀ {n} → Row n → Row (suc n)
ι (row a b) = row (0ℚ ∷ a) b

ι-zero : ∀ {n} → ι (row (0ᵛ {n}) 0ℚ) ≡ row 0ᵛ 0ℚ
ι-zero = refl

ι-⊕ : ∀ {n} (r s : Row n) → ι (r ⊕ s) ≡ ι r ⊕ ι s
ι-⊕ (row a b) (row a' b') = cong₂ row (cong (_∷ (a +ᵛ a')) (sym (Q.+-identityˡ 0ℚ))) refl

ι-⊙ : ∀ {n} q (r : Row n) → ι (q ⊙ r) ≡ q ⊙ ι r
ι-⊙ q (row a b) = cong₂ row (cong (_∷ scaleᵛ q a) (sym (Q.*-zeroʳ q))) refl

------------------------------------------------------------------------
-- Normal form: first coefficient 1, -1 or 0

-- Systems in n+1 variables with the first coefficient classified.
record Sys (n : ℕ) : Set where
  constructor sys
  field
    P N Z : List (Vec ℚ n × ℚ)

⟦_⟧ʳ : ∀ {n} → ℚ → Vec ℚ n × ℚ → Row (suc n)
⟦ h ⟧ʳ (a , b) = row (h ∷ a) b

AllS : ∀ {n} → (Row (suc n) → Set) → Sys n → Set
AllS Q (sys P N Z) = All (Q ∘ ⟦ 1ℚ ⟧ʳ) P × All (Q ∘ ⟦ - 1ℚ ⟧ʳ) N × All (Q ∘ ⟦ 0ℚ ⟧ʳ) Z

data HCls (h : ℚ) : Set where
  h1 : h ≡ 1ℚ → HCls h
  hm : h ≡ - 1ℚ → HCls h
  h0 : h ≡ 0ℚ → HCls h

insH : ∀ {n} (h : ℚ) → HCls h → Vec ℚ n → ℚ → Sys n → Sys n
insH _ (h1 refl) a b (sys P N Z) = sys ((a , b) ∷ P) N Z
insH _ (hm refl) a b (sys P N Z) = sys P ((a , b) ∷ N) Z
insH _ (h0 refl) a b (sys P N Z) = sys P N ((a , b) ∷ Z)

insH-all : ∀ {n} {Q : Row (suc n) → Set} h (c : HCls h) a b {s : Sys n}
  → Q (row (h ∷ a) b) → AllS Q s → AllS Q (insH h c a b s)
insH-all _ (h1 refl) a b q (p , n , z) = (q ∷ p) , n , z
insH-all _ (hm refl) a b q (p , n , z) = p , (q ∷ n) , z
insH-all _ (h0 refl) a b q (p , n , z) = p , n , (q ∷ z)

insH-inv : ∀ {n} {Q : Row (suc n) → Set} h (c : HCls h) a b {s : Sys n}
  → AllS Q (insH h c a b s) → Q (row (h ∷ a) b) × AllS Q s
insH-inv _ (h1 refl) a b {sys P N Z} ((q ∷ p) , n , z) = q , p , n , z
insH-inv _ (hm refl) a b {sys P N Z} (p , (q ∷ n) , z) = q , p , n , z
insH-inv _ (h0 refl) a b {sys P N Z} (p , n , (q ∷ z)) = q , p , n , z

-- r' = q ⊙ r with q > 0 and the first coefficient of r' is 1, -1 or 0.
record Norm {n} (r : Row (suc n)) : Set where
  constructor norm
  field
    h : ℚ
    cls : HCls h
    a' : Vec ℚ n
    b' : ℚ
    q : ℚ
    q>0 : 0ℚ < q
    eq : row (h ∷ a') b' ≡ q ⊙ r

recip : (c : ℚ) → 0ℚ < c → ℚ
recip c p = (1/ c) {{Q.pos⇒nonZero c {{Q.positive p}}}}

recip>0 : ∀ c (p : 0ℚ < c) → 0ℚ < recip c p
recip>0 c p = Q.positive⁻¹ (recip c p) {{Q.1/pos⇒pos c {{Q.positive p}}}}

recip-inv : ∀ c (p : 0ℚ < c) → recip c p * c ≡ 1ℚ
recip-inv c p = Q.*-inverseˡ c {{Q.pos⇒nonZero c {{Q.positive p}}}}

neg-lemma : ∀ q c → q * (- c) ≡ 1ℚ → q * c ≡ - 1ℚ
neg-lemma q c h = trans (ring q c) (cong -_ h)
  where ring : ∀ q c → q * c ≡ - (q * (- c))
        ring = solve-∀

row≡ : ∀ {n} {h h' : ℚ} {a a' : Vec ℚ n} {b b'} → h ≡ h' → a ≡ a' → b ≡ b' → row (h ∷ a) b ≡ row (h' ∷ a') b'
row≡ refl refl refl = refl

normC : ∀ {n} c (a : Vec ℚ n) b → Tri (0ℚ < c) (0ℚ ≡ c) (c < 0ℚ) → Norm (row (c ∷ a) b)
normC c a b (tri< p _ _) =
  norm 1ℚ (h1 refl) (scaleᵛ (recip c p) a) (recip c p * b) (recip c p) (recip>0 c p)
    (row≡ (sym (recip-inv c p)) refl refl)
normC c a b (tri> _ _ p) =
  norm (- 1ℚ) (hm refl) (scaleᵛ (recip (- c) p') a) (recip (- c) p' * b) (recip (- c) p') (recip>0 (- c) p')
    (row≡ (sym (neg-lemma (recip (- c) p') c (recip-inv (- c) p'))) refl refl)
  where p' = Q.neg-antimono-< p
normC c a b (tri≈ _ e _) =
  norm 0ℚ (h0 refl) a b 1ℚ (Q.positive⁻¹ 1ℚ)
    (row≡ (sym (trans (Q.*-identityˡ c) (sym e))) (sym (scale-1 a)) (sym (Q.*-identityˡ b)))

normRow : ∀ {n} (r : Row (suc n)) → Norm r
normRow (row (c ∷ a) b) = normC c a b (Q.<-cmp 0ℚ c)

ins : ∀ {n} → Row (suc n) → Sys n → Sys n
ins r s = go (normRow r) s
  where go : Norm r → Sys _ → Sys _
        go w = insH (Norm.h w) (Norm.cls w) (Norm.a' w) (Norm.b' w)

nsys : ∀ {n} → List (Row (suc n)) → Sys n
nsys [] = sys [] [] []
nsys (r ∷ S) = ins r (nsys S)

sat-⊙ : ∀ {n} {x : Vec ℚ n} q (r : Row n) → 0ℚ < q → Sat x (q ⊙ r) → Sat x r
sat-⊙ {x = x} q (row a b) p s =
  Q.*-cancelˡ-≤-pos q {{Q.positive p}} (subst (_≤ q * b) (dot-scale q a x) s)

ins-inv : ∀ {n} {Q : Row (suc n) → Set} (r : Row (suc n)) (s : Sys n) → AllS Q (ins r s)
  → Q (row (Norm.h (normRow r) ∷ Norm.a' (normRow r)) (Norm.b' (normRow r))) × AllS Q s
ins-inv {Q = Q} r s = insH-inv {Q = Q} (Norm.h (normRow r)) (Norm.cls (normRow r)) (Norm.a' (normRow r)) (Norm.b' (normRow r))

ins-all : ∀ {n} {Q : Row (suc n) → Set} (r : Row (suc n)) (s : Sys n)
  → Q (row (Norm.h (normRow r) ∷ Norm.a' (normRow r)) (Norm.b' (normRow r))) → AllS Q s → AllS Q (ins r s)
ins-all {Q = Q} r s = insH-all {Q = Q} (Norm.h (normRow r)) (Norm.cls (normRow r)) (Norm.a' (normRow r)) (Norm.b' (normRow r))

nsys-sat : ∀ {n} {x : Vec ℚ (suc n)} (S : List (Row (suc n))) → AllS (Sat x) (nsys S) → All (Sat x) S
nsys-sat [] _ = []
nsys-sat {x = x} (r ∷ S) h =
  sat-⊙ (Norm.q (normRow r)) r (Norm.q>0 (normRow r))
    (subst (Sat x) (Norm.eq (normRow r)) (proj₁ (ins-inv {Q = Sat x} r (nsys S) h)))
  ∷ nsys-sat S (proj₂ (ins-inv {Q = Sat x} r (nsys S) h))

-- Every normalised row is in the cone of the original system.
nsys-der : ∀ {n} (S S' : List (Row (suc n))) → (∀ {r} → r ∈ S' → Der S r) → AllS (Der S) (nsys S')
nsys-der S [] h = [] , [] , []
nsys-der S (r ∷ S') h =
  ins-all {Q = Der S} r (nsys S')
    (subst (Der S) (sym (Norm.eq (normRow r))) (scl (Q.<⇒≤ (Norm.q>0 (normRow r))) (h (here refl))))
    (nsys-der S S' (λ m → h (there m)))

------------------------------------------------------------------------
-- Elimination of the first variable

Ent : ℕ → Set
Ent n = Vec ℚ n × ℚ

toRow : ∀ {n} → Ent n → Row n
toRow (a , b) = row a b

merge : ∀ {n} → Ent n → Ent n → Row n
merge (a , b) (a' , b') = row (a +ᵛ a') (b + b')

cross : ∀ {n} → List (Ent n) → List (Ent n) → List (Row n)
cross [] N = []
cross (p ∷ P) N = map (merge p) N ++ cross P N

elim : ∀ {n} → Sys n → List (Row n)
elim (sys P N Z) = map toRow Z ++ cross P N

cross-all : ∀ {n} {A B : Ent n → Set} {C : Row n → Set} {P N}
  → (∀ p q → A p → B q → C (merge p q)) → All A P → All B N → All C (cross P N)
cross-all f [] hN = []
cross-all f (ap ∷ hP) hN = ++⁺ (map⁺ (All.map (f _ _ ap) hN)) (cross-all f hP hN)

cross-inv : ∀ {n} {C : Row n → Set} (P N : List (Ent n))
  → All C (cross P N) → All (λ p → All (λ q → C (merge p q)) N) P
cross-inv [] N h = []
cross-inv (p ∷ P) N h = map⁻ (proj₁ (++⁻ _ h)) ∷ cross-inv P N (proj₂ (++⁻ _ h))

elim-der : ∀ {n} {T : List (Row (suc n))} (s : Sys n) → AllS (Der T) s → All (λ r → Der T (ι r)) (elim s)
elim-der (sys P N Z) (hP , hN , hZ) =
  ++⁺ (map⁺ hZ) (cross-all step hP hN)
  where
    step : ∀ p q → Der _ (⟦ 1ℚ ⟧ʳ p) → Der _ (⟦ - 1ℚ ⟧ʳ q) → Der _ (ι (merge p q))
    step (a , b) (a' , b') d e =
      subst (Der _) (row≡ (sym (Q.+-inverseʳ 1ℚ)) refl refl) (add d e)

------------------------------------------------------------------------
-- A solution of the eliminated system extends

above : ∀ {E : Set} (f : E → ℚ) (N : List E) → ∃ λ t → All (λ q → f q ≤ t) N
above f [] = 0ℚ , []
above f (q ∷ N) with above f N
... | t , h with Q.≤-total (f q) t
...   | inj₁ fq≤t = t , fq≤t ∷ h
...   | inj₂ t≤fq = f q , Q.≤-refl ∷ All.map (λ l≤t → Q.≤-trans l≤t t≤fq) h

below : ∀ {E : Set} (g : E → ℚ) (P : List E) → ∃ λ t → All (λ p → t ≤ g p) P
below g [] = 0ℚ , []
below g (p ∷ P) with below g P
... | t , h with Q.≤-total t (g p)
...   | inj₁ t≤gp = t , t≤gp ∷ h
...   | inj₂ gp≤t = g p , Q.≤-refl ∷ All.map (Q.≤-trans gp≤t) h

between : ∀ {E : Set} (f g : E → ℚ) (N P : List E)
  → All (λ p → All (λ q → f q ≤ g p) N) P
  → ∃ λ t → All (λ q → f q ≤ t) N × All (λ p → t ≤ g p) P
between f g N [] [] with above f N
... | t , h = t , h , []
between f g N (p ∷ P) (hp ∷ hP) with between f g N P hP
... | t , lN , uP with Q.≤-total t (g p)
...   | inj₁ t≤gp = t , lN , t≤gp ∷ uP
...   | inj₂ gp≤t = g p , hp , Q.≤-refl ∷ All.map (Q.≤-trans gp≤t) uP

merge-ineq : ∀ A A' b b' → A + A' ≤ b + b' → A' - b' ≤ b - A
merge-ineq A A' b b' h =
  subst₂ _≤_ (ring₃ A A' b') (ring₄ A b b') (Q.+-monoˡ-≤ (- b' - A) h)
  where
    ring₃ : ∀ A A' b' → (A + A') + (- b' - A) ≡ A' - b'
    ring₃ = solve-∀
    ring₄ : ∀ A b b' → (b + b') + (- b' - A) ≡ b - A
    ring₄ = solve-∀

satP : ∀ t A b → t ≤ b - A → 1ℚ * t + A ≤ b
satP t A b h =
  Q.≤-trans (Q.≤-reflexive (r₁ t A)) (Q.≤-trans (Q.+-monoˡ-≤ A h) (Q.≤-reflexive (r₂ b A)))
  where
    r₁ : ∀ t A → 1ℚ * t + A ≡ t + A
    r₁ = solve-∀
    r₂ : ∀ b A → (b - A) + A ≡ b
    r₂ = solve-∀

satN : ∀ t A b → A - b ≤ t → - 1ℚ * t + A ≤ b
satN t A b h =
  Q.≤-trans (Q.≤-reflexive (r₁ t A b)) (Q.≤-trans (Q.+-monoˡ-≤ (b - t) h) (Q.≤-reflexive (r₂ t b)))
  where
    r₁ : ∀ t A b → - 1ℚ * t + A ≡ (A - b) + (b - t)
    r₁ = solve-∀
    r₂ : ∀ t b → t + (b - t) ≡ b
    r₂ = solve-∀

satZ : ∀ t A b → A ≤ b → 0ℚ * t + A ≤ b
satZ t A b h = Q.≤-trans (Q.≤-reflexive (r t A)) h
  where
    r : ∀ t A → 0ℚ * t + A ≡ A
    r = solve-∀

elim-sat : ∀ {n} (s : Sys n) (x : Vec ℚ n) → All (Sat x) (elim s) → ∃ λ t → AllS (Sat (t ∷ x)) s
elim-sat (sys P N Z) x h =
  t , pP , pN , pZ
  where
    hZ = map⁻ (proj₁ (++⁻ _ h))
    hC = cross-inv P N (proj₂ (++⁻ (map toRow Z) h))
    lo : Ent _ → ℚ
    lo (a , b) = dot a x - b
    up : Ent _ → ℚ
    up (a , b) = b - dot a x
    pairs : All (λ p → All (λ q → lo q ≤ up p) N) P
    pairs = All.map (λ {p} hp → All.map (λ {q} hq → ineq p q hq) hp) hC
      where
        ineq : ∀ p q → Sat x (merge p q) → lo q ≤ up p
        ineq (a , b) (a' , b') s = merge-ineq (dot a x) (dot a' x) b b' (subst (_≤ _) (dot-+ a a' x) s)
    bt = between lo up N P pairs
    t = proj₁ bt
    pP : All (λ e → Sat (t ∷ x) (⟦ 1ℚ ⟧ʳ e)) P
    pP = All.map (λ {e} u → satP t (dot (proj₁ e) x) (proj₂ e) u) (proj₂ (proj₂ bt))
    pN : All (λ e → Sat (t ∷ x) (⟦ - 1ℚ ⟧ʳ e)) N
    pN = All.map (λ {e} l → satN t (dot (proj₁ e) x) (proj₂ e) l) (proj₁ (proj₂ bt))
    pZ : All (λ e → Sat (t ∷ x) (⟦ 0ℚ ⟧ʳ e)) Z
    pZ = All.map (λ {e} z → satZ t (dot (proj₁ e) x) (proj₂ e) z) hZ

------------------------------------------------------------------------
-- Farkas' lemma

-- Theorem (Farkas alternative, Fourier–Motzkin proof).
-- A finite system of rational inequalities has a solution, or the cone
-- of its rows contains 0 ≤ b with b < 0.
farkas : ∀ n (S : List (Row n))
  → (∃ λ x → All (Sat x) S) ⊎ (∃ λ b → b < 0ℚ × Der S (row 0ᵛ b))
farkas zero S = base S
  where
    base : (S : List (Row zero)) → (∃ λ x → All (Sat x) S) ⊎ (∃ λ b → b < 0ℚ × Der S (row 0ᵛ b))
    base [] = inj₁ ([] , [])
    base (row [] b ∷ S) with Q.<-cmp b 0ℚ | base S
    ... | tri< neg _ _ | _ = inj₂ (b , neg , ax (here refl))
    ... | _ | inj₂ (b' , neg , d) =
      inj₂ (b' , neg , der-map (λ r → r) refl (λ _ _ → refl) (λ _ _ → refl) (λ m → ax (there m)) d)
    ... | tri≈ _ e _ | inj₁ ([] , h) = inj₁ ([] , Q.≤-reflexive (sym e) ∷ h)
    ... | tri> _ _ p | inj₁ ([] , h) = inj₁ ([] , Q.<⇒≤ p ∷ h)
farkas (suc n) S with farkas n (elim (nsys S))
... | inj₁ (x , h) = inj₁ (proj₁ (elim-sat (nsys S) x h) ∷ x , nsys-sat S (proj₂ (elim-sat (nsys S) x h)))
... | inj₂ (b , neg , d) = inj₂ (b , neg , der-map ι refl ι-⊕ ι-⊙ (λ m → All.lookup hyp m) d)
  where hyp = elim-der (nsys S) (nsys-der S S ax)
