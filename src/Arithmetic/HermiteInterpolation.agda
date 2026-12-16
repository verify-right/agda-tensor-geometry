{-# OPTIONS --safe --without-K #-}
-- Hermite interpolation: every prescribed jet data is attained by a polynomial of degree below the total multiplicity.
--
-- Nodes a₁, …, a_r with multiplicities m₁, …, m_r, pairwise separated (aᵢ − aⱼ a unit), and prescribed Taylor data
-- Rᵢ (only the first mᵢ coefficients matter). Then there is a polynomial P of degree < M = Σ mᵢ whose Taylor expansion
-- at aᵢ agrees with Rᵢ below mᵢ (`hermite`). Together with `Algebra.Polynomial.JetInterpolation` (injectivity on
-- degree < M over a domain) this gives the exact rank min(D, M) of the jet map on polynomials of degree < D.
--
-- Construction (triangular, no CRT and no Gröbner bases). Add one node (a, m) to a solution P₁ of the others. Let
-- B = Π (X − bᵢ)^mᵢ over the other nodes; B(a) is a unit, so t_B = taylor a B has a unit constant coefficient and an inverse C
-- modulo T^m (`Arithmetic.TruncatedInverse`). With Q = take m ((R − taylor a P₁)·C),
--     P = P₁ + B·Q(X − a)
-- has taylor a P = taylor a P₁ + t_B·Q ≡ R (mod T^m), and the added term vanishes to order mᵢ at every other node because
-- (X − bᵢ)^mᵢ ∣ B. Degrees: deg B = M₁, deg Q(X − a) < m, so deg P < M₁ + m.
-- Reference: Duals of Multiplicity Codes, Theorem 3.1 (explicit triangular Hermite basis); S. Lang, Algebra, rev. 3rd ed.,
-- GTM 211, Chapter IV, §1 (Taylor expansion and multiplicity).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.HermiteInterpolation {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing
open import Polynomial.ListTaylor.Propositional isRing
open import Polynomial.ListTruncated.Propositional isRing
open import Arithmetic.TruncatedInverse isRing
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_)
open import Data.List.Base using (List; []; _∷_; take; length)
open import Data.Integer.Base using (+_)
import Data.Nat.Properties as NP

-- Lt n F: deg F < n (all coefficients from index n vanish).
Lt : ℕ → Poly → Set
Lt n F = ∀ i → n ℕ.≤ i → coeff F i ≡ 0#
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
import Ring.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)

private
  -- (X − a)∘(X + a) = X (also private in `Polynomial.ListTaylor.Propositional`).
  shift-id : ∀ a → compose (minus a) (plus a) ≈ₚ X
  shift-id a = coeffs go
    where
    m = ≈-trans (*-congʳ (plus a) (compose-const 1# (plus a))) (*-identityʳ (plus a))
    go : ∀ n → coeff (compose (minus a) (plus a)) n ≡ coeff X n
    go zero = trans (coeff-+ (const (- a)) (plus a *ₚ compose (1# ∷ []) (plus a)) zero)
      (trans (cong (λ v → (- a) + v) (at m zero)) (CommutativeRing.-‿inverseˡ Ring a))
    go (suc n) = trans (coeff-+ (const (- a)) (plus a *ₚ compose (1# ∷ []) (plus a)) (suc n))
      (trans (cong (λ v → 0# + v) (at m (suc n))) (trans (CommutativeRing.+-identityˡ Ring _) (tail n)))
      where
      tail : ∀ n → coeff (plus a) (suc n) ≡ coeff X (suc n)
      tail zero = refl
      tail (suc n) = refl

  compose-congʳ : ∀ p {g h} → g ≈ₚ h → compose p g ≈ₚ compose p h
  compose-congʳ [] e = ≈-refl
  compose-congʳ (c ∷ p) e = +-cong ≈-refl (*-cong e (compose-congʳ p e))

-- The Taylor expansion at a undoes substitution of X − a.
taylor-compose-minus : ∀ a Q → taylor a (compose Q (minus a)) ≈ₚ Q
taylor-compose-minus a Q = ≈-trans (compose-assoc Q (minus a) (plus a)) (≈-trans (compose-congʳ Q (shift-id a)) (compose-X Q))

take-length : ∀ {X : Set} m (xs : List X) → length (take m xs) ℕ.≤ m
take-length zero xs = ℕ.z≤n
take-length (suc m) [] = ℕ.z≤n
take-length (suc m) (x ∷ xs) = ℕ.s≤s (take-length m xs)

-- Adding B·Q(X − a) changes the Taylor expansion at a by t_B·Q.
tay-sum : ∀ a P B Q → taylor a (P +ₚ B *ₚ compose Q (minus a)) ≈ₚ taylor a P +ₚ taylor a B *ₚ Q
tay-sum a P B Q = ≈-trans (compose-+ P (B *ₚ compose Q (minus a)) (plus a))
  (+-cong ≈-refl (≈-trans (compose-* B (compose Q (minus a)) (plus a)) (*-congʳ (taylor a B) (taylor-compose-minus a Q))))

-- Local correction: for B(a) a unit, some Q of length ≤ m makes P + B·Q(X − a) have Taylor data R at a, below m.
local : ∀ a m R P B → Unit (hd (taylor a B)) →
  Σ Poly (λ Q → length Q ℕ.≤ m × (taylor a (P +ₚ B *ₚ compose Q (minus a)) ≈[ m ] R))
local a m R P B u with inverse-mod m (taylor a B) u
... | C , tBC = take m (D *ₚ C) , take-length m (D *ₚ C) , chain
  where
  tP = taylor a P
  tB = taylor a B
  D = R +ₚ (-ₚ tP)
  Q = take m (D *ₚ C)
  eq₁ : ∀ p b d c → p +ₚ b *ₚ (d *ₚ c) ≈ₚ p +ₚ d *ₚ (b *ₚ c)
  eq₁ = P.solve 4 (λ p b d c → p :+ b :* (d :* c) := p :+ d :* (b :* c)) ≈-refl
  eq₂ : ∀ p r → p +ₚ (r +ₚ (-ₚ p)) *ₚ const 1# ≈ₚ r
  eq₂ = P.solve 2 (λ p r → p :+ (r :+ (P.:- p)) :* P.con (+ 1) := r) ≈-refl
  s₁ = tP +ₚ tB *ₚ Q
  s₂ = tP +ₚ tB *ₚ (D *ₚ C)
  s₃ = tP +ₚ D *ₚ (tB *ₚ C)
  s₄ = tP +ₚ D *ₚ const 1#
  st₁₂ : s₁ ≈[ m ] s₂
  st₁₂ = +-cong′ {m} (refl′ {m} {tP}) (*-cong′ m (refl′ {m} {tB}) (take-agree m (D *ₚ C)))
  st₃₄ : s₃ ≈[ m ] s₄
  st₃₄ = +-cong′ {m} (refl′ {m} {tP}) (*-cong′ m (refl′ {m} {D}) tBC)
  chain : taylor a (P +ₚ B *ₚ compose Q (minus a)) ≈[ m ] R
  chain = trans′ {p = taylor a (P +ₚ B *ₚ compose Q (minus a))} {q = s₁} {r = R} (lift (tay-sum a P B Q))
    (trans′ {p = s₁} {q = s₂} {r = R} st₁₂
      (trans′ {p = s₂} {q = s₃} {r = R} (lift (eq₁ tP tB D C))
        (trans′ {p = s₃} {q = s₄} {r = R} st₃₄ (lift (eq₂ tP R)))))

------------------------------------------------------------------------
-- Degree bounds.

open import Arithmetic.PolynomialBounds isRing using (Deg-*; Deg-cong; Deg-mono; Deg-pw)
open import Arithmetic.HomogeneousSubstitution isRing using (pw; Deg)

Lt-mono : ∀ {n n′ F} → n ℕ.≤ n′ → Lt n F → Lt n′ F
Lt-mono le d i n′≤i = d i (NP.≤-trans le n′≤i)

Lt-cong : ∀ {n F G} → F ≈ₚ G → Lt n F → Lt n G
Lt-cong e d i n≤i = trans (sym (at e i)) (d i n≤i)

Lt-+ : ∀ {n F G} → Lt n F → Lt n G → Lt n (F +ₚ G)
Lt-+ {F = F} {G} dF dG i n≤i = trans (coeff-+ F G i) (trans (cong₂ _+_ (dF i n≤i) (dG i n≤i)) (CommutativeRing.+-identityˡ Ring 0#))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

-- Lt 0 F means F = 0.
Lt-zero : ∀ {F} → Lt 0 F → F ≈ₚ []
Lt-zero d = coeffs λ i → d i ℕ.z≤n

-- (deg F ≤ x) and (deg G < y) give deg FG < x + y.
Lt-* : ∀ x y F G → Lt (suc x) F → Lt y G → Lt (x ℕ.+ y) (F *ₚ G)
Lt-* x zero F G dF dG = Lt-cong (≈-sym (≈-trans (*-congʳ F (Lt-zero dG)) (*-zeroʳ F))) (λ i _ → refl)
Lt-* x (suc y) F G dF dG = subst (λ n → Lt n (F *ₚ G)) (sym (NP.+-suc x y)) (Deg-* x y F G dF dG)

compose-lt : ∀ a Q n → length Q ℕ.≤ n → Lt n (compose Q (minus a))
compose-lt a [] n le i _ = refl
compose-lt a (c ∷ p) (suc n) (ℕ.s≤s le) i n≤i = Lt-+ {suc n} {const c} {minus a *ₚ compose p (minus a)} (const-lt c) (Lt-* 1 n (minus a) (compose p (minus a)) minus-lt (compose-lt a p n le)) i n≤i
  where
  const-lt : ∀ c → Lt (suc n) (const c)
  const-lt c zero ()
  const-lt c (suc i) _ = refl
  minus-lt : Lt 2 (minus a)
  minus-lt zero ()
  minus-lt (suc zero) (ℕ.s≤s ())
  minus-lt (suc (suc i)) _ = refl

------------------------------------------------------------------------
-- Nodes, the cofactor polynomial B and its value at a node.

Node : Set
Node = A × ℕ

Mass : List Node → ℕ
Mass [] = 0
Mass ((b , m) ∷ ns) = m ℕ.+ Mass ns

Bprod : List Node → Poly
Bprod [] = const 1#
Bprod ((b , m) ∷ ns) = pow (minus b) m *ₚ Bprod ns

pow≡pw : ∀ F k → pow F k ≡ pw F k
pow≡pw F zero = refl
pow≡pw F (suc k) = cong (F *ₚ_) (pow≡pw F k)

Deg-Bprod : ∀ ns → Deg (Mass ns) (Bprod ns)
Deg-Bprod [] (suc i) _ = refl
Deg-Bprod ((b , m) ∷ ns) = subst (λ d → Deg (d ℕ.+ Mass ns) (pow (minus b) m *ₚ Bprod ns)) (NP.*-identityʳ m)
  (Deg-* (m ℕ.* 1) (Mass ns) (pow (minus b) m) (Bprod ns)
     (subst (Deg (m ℕ.* 1)) (sym (pow≡pw (minus b) m)) (Deg-pw 1 m (minus b) deg1)) (Deg-Bprod ns))
  where
  deg1 : Deg 1 (minus b)
  deg1 zero ()
  deg1 (suc zero) (ℕ.s≤s ())
  deg1 (suc (suc i)) _ = refl

------------------------------------------------------------------------
-- B(a) is a unit when a is separated from the other nodes.

private
  module R = CommutativeRing Ring

hd-taylor : ∀ a f → hd (taylor a f) ≡ eval f a
hd-taylor a [] = refl
hd-taylor a (c ∷ p) = trans (coeff-+ (const c) (plus a *ₚ compose p (plus a)) 0)
  (trans (cong (λ v → c + v) (trans (coeff-*-cons a (1# ∷ []) (compose p (plus a)) 0)
      (trans (cong (λ v → a * v + 0#) (hd-taylor a p)) (R.+-identityʳ _))))
    refl)

Unit-* : ∀ {x y} → Unit x → Unit y → Unit (x * y)
Unit-* {x} {y} (v , xv) (w , yw) = v * w , trans (S₄ x y v w) (trans (cong₂ _*_ xv yw) (R.*-identityˡ 1#))
  where
  open import Relation.Binary.PropositionalEquality using (cong₂)
  import Ring.IntegerSolver Ring as RS
  S₄ : ∀ x y v w → (x * y) * (v * w) ≡ (x * v) * (y * w)
  S₄ = RS.solve 4 (λ x y v w → (x RS.:* y) RS.:* (v RS.:* w) RS.:= (x RS.:* v) RS.:* (y RS.:* w)) refl

Unit-1 : Unit 1#
Unit-1 = 1# , R.*-identityˡ 1#

eval-pow-unit : ∀ b a k → Unit (a + (- b)) → Unit (eval (pow (minus b) k) a)
eval-pow-unit b a zero u = subst Unit (sym (eval-const 1# a)) Unit-1
eval-pow-unit b a (suc k) u = subst Unit (sym (eval-* (minus b) (pow (minus b) k) a))
  (Unit-* (subst Unit (sym ev) u) (eval-pow-unit b a k u))
  where
  import Ring.IntegerSolver Ring as RS
  ev : eval (minus b) a ≡ a + (- b)
  ev = RS.solve 2 (λ a b → (RS.:- b) RS.:+ a RS.:* (RS.con (+ 1) RS.:+ a RS.:* RS.con (+ 0)) RS.:= a RS.:+ (RS.:- b)) refl a b

open import Data.List.Relation.Unary.All as All using (All; []; _∷_)

unit-eval-B : ∀ a ns → All (λ n → Unit (a + (- proj₁ n))) ns → Unit (eval (Bprod ns) a)
unit-eval-B a [] [] = subst Unit (sym (eval-const 1# a)) Unit-1
unit-eval-B a ((b , m) ∷ ns) (u ∷ us) = subst Unit (sym (eval-* (pow (minus b) m) (Bprod ns) a))
  (Unit-* (eval-pow-unit b a m u) (unit-eval-B a ns us))

unit-B : ∀ a ns → All (λ n → Unit (a + (- proj₁ n))) ns → Unit (hd (taylor a (Bprod ns)))
unit-B a ns us = subst Unit (sym (hd-taylor a (Bprod ns))) (unit-eval-B a ns us)

------------------------------------------------------------------------
-- Separated nodes and the theorem.

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

-- Pairwise separated nodes: aᵢ − aⱼ is a unit for i ≠ j.
data Sep : List Node → Set where
  sep-nil  : Sep []
  sep-cons : ∀ {a m ns} → All (λ n → Unit (a + (- proj₁ n))) ns → Sep ns → Sep ((a , m) ∷ ns)

-- (X − b)^m divides B when (b, m) is a node.
pow-divides : ∀ ns b m → (b , m) ∈ ns → pow (minus b) m ∣ Bprod ns
pow-divides ((.b , .m) ∷ ns) b m (here refl) = divides (Bprod ns) (*-comm (pow (minus b) m) (Bprod ns))
  where open import Relation.Binary.PropositionalEquality using (refl)
pow-divides ((c , k) ∷ ns) b m (there mem) with pow-divides ns b m mem
... | divides q e = divides (pow (minus c) k *ₚ q)
  (≈-trans (*-congʳ (pow (minus c) k) e) (≈-sym (*-assoc (pow (minus c) k) q (pow (minus b) m))))

Jets : List Node → (A → Poly) → Poly → Set
Jets ns Rs P = ∀ b m → (b , m) ∈ ns → ∀ k → k < m → coeff (taylor b P) k ≡ coeff (Rs b) k

-- Adding one node to a solution for the others.
add-node : ∀ a m ns → All (λ n → Unit (a + (- proj₁ n))) ns → ∀ Rs P₁ → Lt (Mass ns) P₁ → Jets ns Rs P₁ →
  Σ Poly (λ P → Lt (m ℕ.+ Mass ns) P × Jets ((a , m) ∷ ns) Rs P)
add-node a m ns seps Rs P₁ lt₁ jets₁ = P , lt , jets
  where
  B = Bprod ns
  L = local a m (Rs a) P₁ B (unit-B a ns seps)
  Q = proj₁ L
  K = compose Q (minus a)
  P = P₁ +ₚ B *ₚ K
  lt : Lt (m ℕ.+ Mass ns) P
  lt = Lt-+ {m ℕ.+ Mass ns} {P₁} {B *ₚ K} (Lt-mono {Mass ns} {m ℕ.+ Mass ns} {P₁} (NP.m≤n+m (Mass ns) m) lt₁)
         (Lt-mono {Mass ns ℕ.+ m} {m ℕ.+ Mass ns} {B *ₚ K} (NP.≤-reflexive (NP.+-comm (Mass ns) m)) (Lt-* (Mass ns) m B K (Deg-Bprod ns) (compose-lt a Q m (proj₁ (proj₂ L)))))
  jets : Jets ((a , m) ∷ ns) Rs P
  jets b m′ (here refl) k k<m = low (proj₂ (proj₂ L)) k k<m
  jets b m′ (there mem) k k<m = trans (at (compose-+ P₁ (B *ₚ K) (plus b)) k)
    (trans (coeff-+ (taylor b P₁) (taylor b (B *ₚ K)) k)
      (trans (cong₂ _+_ (jets₁ b m′ mem k k<m) (divides⇒jet b (B *ₚ K) m′ (mul-divides (pow-divides ns b m′ mem)) k k<m))
        (R.+-identityʳ _)))
    where
    open import Relation.Binary.PropositionalEquality using (cong₂)
    mul-divides : pow (minus b) m′ ∣ B → pow (minus b) m′ ∣ B *ₚ K
    mul-divides (divides c e) = divides (c *ₚ K) (≈-trans (*-congˡ K e) (*-assoc-swap c (pow (minus b) m′) K))
      where *-assoc-swap : ∀ c d k → (c *ₚ d) *ₚ k ≈ₚ (c *ₚ k) *ₚ d
            *-assoc-swap = P.solve 3 (λ c d k → (c :* d) :* k := (c :* k) :* d) ≈-refl

hermite : ∀ ns → Sep ns → (Rs : A → Poly) → Σ Poly (λ P → Lt (Mass ns) P × Jets ns Rs P)
hermite [] sep-nil Rs = [] , (λ i _ → refl) , (λ b m ())
hermite ((a , m) ∷ ns) (sep-cons seps sep) Rs = add-node a m ns seps Rs (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
  where r = hermite ns sep Rs

-- Surjectivity of the jet map on polynomials of degree < D when D ≥ Σ mᵢ. For D ≤ Σ mᵢ the jet map is injective over an
-- integral domain (agda-math `JetInterpolation.Domain.zero-of-jets`), so over a domain its rank is min(D, Σ mᵢ).
hermite-onto : ∀ ns → Sep ns → ∀ {D} → Mass ns ℕ.≤ D → (Rs : A → Poly) → Σ Poly (λ P → Lt D P × Jets ns Rs P)
hermite-onto ns sep le Rs with hermite ns sep Rs
... | P , lt , jets = P , Lt-mono {Mass ns} {_} {P} le lt , jets

------------------------------------------------------------------------
-- Position-aligned targets. `hermite` takes the target of a node as a function of its value, which cannot be chosen
-- per node when equal values occur or equality is undecidable. Here each node carries its own target.

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (Any)

Job : Set
Job = Node × Poly

JetsJ : Poly → List Job → Set
JetsJ P = All (λ (j : Job) → ∀ k → k < proj₂ (proj₁ j) → coeff (taylor (proj₁ (proj₁ j)) P) k ≡ coeff (proj₂ j) k)

-- B vanishes to the required order at each job's node.
divides-jobs : ∀ js → All (λ (j : Job) → pow (minus (proj₁ (proj₁ j))) (proj₂ (proj₁ j)) ∣ Bprod (map proj₁ js)) js
divides-jobs js = tabulate (λ {j : Job} mem → pow-divides (map proj₁ js) (proj₁ (proj₁ j)) (proj₂ (proj₁ j)) (∈-map⁺ proj₁ mem))

-- Adding a multiple of B preserves the jets at the nodes B vanishes on.
jets-preserve : ∀ P₁ B K js → All (λ (j : Job) → pow (minus (proj₁ (proj₁ j))) (proj₂ (proj₁ j)) ∣ B) js → JetsJ P₁ js → JetsJ (P₁ +ₚ B *ₚ K) js
jets-preserve P₁ B K [] [] [] = []
jets-preserve P₁ B K (((b , m′) , R) ∷ js) (dv ∷ dvs) (z ∷ zs) = at-node ∷ jets-preserve P₁ B K js dvs zs
  where
  at-node : ∀ k → k < m′ → coeff (taylor b (P₁ +ₚ B *ₚ K)) k ≡ coeff R k
  at-node k k<m = trans (at (compose-+ P₁ (B *ₚ K) (plus b)) k)
    (trans (coeff-+ (taylor b P₁) (taylor b (B *ₚ K)) k)
      (trans (cong₂ _+_ (z k k<m) (divides⇒jet b (B *ₚ K) m′ (mul-divides dv) k k<m)) (R.+-identityʳ _)))
    where
    open import Relation.Binary.PropositionalEquality using (cong₂)
    mul-divides : pow (minus b) m′ ∣ B → pow (minus b) m′ ∣ B *ₚ K
    mul-divides (divides c e) = divides (c *ₚ K) (≈-trans (*-congˡ K e) (assoc-swap c (pow (minus b) m′) K))
      where assoc-swap : ∀ c d k → (c *ₚ d) *ₚ k ≈ₚ (c *ₚ k) *ₚ d
            assoc-swap = P.solve 3 (λ c d k → (c :* d) :* k := (c :* k) :* d) ≈-refl

hermite-jobs : ∀ js → Sep (map proj₁ js) → Σ Poly (λ P → Lt (Mass (map proj₁ js)) P × JetsJ P js)
hermite-jobs [] sep-nil = [] , (λ i _ → refl) , []
hermite-jobs (((a , m) , R) ∷ js) (sep-cons seps sep) = step (hermite-jobs js sep)
  where
  ns = map proj₁ js
  B = Bprod ns
  step : Σ Poly (λ P → Lt (Mass ns) P × JetsJ P js) → Σ Poly (λ P → Lt (m ℕ.+ Mass ns) P × JetsJ P (((a , m) , R) ∷ js))
  step (P₁ , lt₁ , jets₁) = P , lt , low (proj₂ (proj₂ L)) ∷ jets-preserve P₁ B K js (divides-jobs js) jets₁
    where
    L = local a m R P₁ B (unit-B a ns seps)
    Q = proj₁ L
    K = compose Q (minus a)
    P = P₁ +ₚ B *ₚ K
    lt : Lt (m ℕ.+ Mass ns) P
    lt = Lt-+ {m ℕ.+ Mass ns} {P₁} {B *ₚ K} (Lt-mono {Mass ns} {m ℕ.+ Mass ns} {P₁} (NP.m≤n+m (Mass ns) m) lt₁)
           (Lt-mono {Mass ns ℕ.+ m} {m ℕ.+ Mass ns} {B *ₚ K} (NP.≤-reflexive (NP.+-comm (Mass ns) m)) (Lt-* (Mass ns) m B K (Deg-Bprod ns) (compose-lt a Q m (proj₁ (proj₂ L)))))
