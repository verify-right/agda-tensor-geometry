{-# OPTIONS --safe --without-K #-}
-- ε-relaxed solutions of the finite pin table from brackets
-- (R12-GLN-CAMPAIGN §3, "For each active coordinate choose under J a bracket ...").
--
-- Fix a saturated cost relation R in which the classes xs i are pinned, and a diagram D
-- (Arithmetic.PinTableSystem).  Entries of all classes with bracket widths ≤ δ (`entries` of
-- Algebra.CostFiniteTable) determine a support σ (the bounded classes), winning targets, and
-- the vector v of lower ends of the brackets (0 for unbounded classes).  If δ + δ = ε, v is
-- an ε-relaxed solution of `system D σ wins` (`relaxed-of-entries`).  The row `bad` never
-- occurs:
--   * the unit and the distinguished class are bounded (lower bounds are hypotheses),
--   * σ k = σ i ∧ σ j for every listed sum (Algebra.CostActive.sum-unbounded, sum-bounded),
--   * a bounded rule left side has a bounded target (Algebra.CostActive.active-rule); the
--     winner maximises u − s over the bounded targets (Arithmetic.MaxPick.pick).
-- Case splits are on entries (data), never on computed Farkas terms.  Only the ¬¬ monad,
-- negation introduction and decidable ≤ on ℚ enter, through `entries`.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinTableRelax {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; _<_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≤⇒≯)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl) renaming (sym to ≡-sym; trans to ≡-trans)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open CommutativeMonoid M using (Carrier; _∙_; ε; _≈_; comm; identityʳ) renaming (sym to ≈-sym)
open Saturation M R
open CostRelation R using (C; up; cong)
open import Algebra.CostFiniteTable M R using (Entry; sum-row-≤; sum-row-≥)
open import Algebra.CostActive M R using (Unbounded; pred<; rule-bound; active-rule; sum-unbounded; sum-bounded)
open import Algebra.CostSatLift M R using (ValidH)
open import Arithmetic.PinTableSystem
open import Arithmetic.PinTableRows
open import Arithmetic.FarkasLinRows
open import Arithmetic.MaxPick
open import Arithmetic.FarkasComplete using (Row)
open import Arithmetic.FarkasRobust using (SatRelax)

-- Data of a diagram on the classes xs.
record Hyp {n} (xs : Fin n → Carrier) (D : Diagram n) : Set (c ⊔ˡ ℓ ⊔ˡ p) where
  open Diagram D
  field
    cost   : ∀ x → Σ ℚ (C x)
    pinned : ∀ {i s} → LowerBound (xs i) s → Pinned (xs i)
    unitEq : xs i0 ≈ ε
    ulb    : LowerBound ε 0ℚ
    Dlb    : LowerBound (xs iD) L
    highOk : ∀ {i u} → (i , u) ∈ highs → C (xs i) u
    sumOk  : ∀ {i j k} → (i , j , k) ∈ sums → xs k ≈ xs i ∙ xs j
    ruleOk : ∀ {ρ} → ρ ∈ rules → ValidH (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)

-- Entries as data.
module _ {x : Carrier} {δ : ℚ} where
  act : Entry x 1 δ → Bool
  act (inj₁ _) = false
  act (inj₂ _) = true

  val : Entry x 1 δ → ℚ
  val (inj₁ _) = 0ℚ
  val (inj₂ (s , _)) = s

  upv : Entry x 1 δ → ℚ
  upv (inj₁ _) = 0ℚ
  upv (inj₂ (_ , u , _)) = u

  -- Bounded: lower bound s, cost u, u ≤ s + δ.  Unbounded: every H x r.
  Active : Entry x 1 δ → Set p
  Active e = act e ≡ true × LowerBound x (val e) × C x (upv e) × upv e ≤ val e + δ

  Inactive : Entry x 1 δ → Set p
  Inactive e = act e ≡ false × Unbounded x

private
  nq1 : ∀ wd δ → (1ℚ + 0ℚ) * wd ≤ δ → wd ≤ δ
  nq1 wd δ h = ≤-trans (≤-reflexive (e wd)) h
    where e : ∀ w → w ≡ (1ℚ + 0ℚ) * w
          e = solve-∀

view : ∀ {x δ} (e : Entry x 1 δ) → Active e ⊎ Inactive e
view (inj₁ un) = inj₂ (refl , un)
view (inj₂ (s , u , wd , lb , cu , u≤ , 0≤ , sm)) =
  inj₁ (refl , lb , cu , ≤-trans u≤ (+-mono-≤ (≤-refl {s}) (nq1 wd _ sm)))

unb-lb : ∀ {x s} → Unbounded x → LowerBound x s → ⊥
unb-lb {x} {s} un lb = ≤⇒≯ (lb _ (un (s + - 1ℚ))) (pred< s)

lb-cong : ∀ {x y s} → x ≈ y → LowerBound x s → LowerBound y s
lb-cong {x} {y} x≈y lb u hu = lb u (H-cong {y} {x} {u} (≈-sym x≈y) hu)

unb-cong : ∀ {x y} → x ≈ y → Unbounded x → Unbounded y
unb-cong {x} {y} x≈y un r = H-cong {x} {y} {r} x≈y (un r)

tf : ∀ {a} {A : Set a} → true ≡ false → A
tf ()

-- Lower bound below an available cost.
lb≤ : ∀ {x s u} → LowerBound x s → C x u → s ≤ u
lb≤ {x} lb cu = lb _ (C⇒H {x} cu)

module _ {n} {xs : Fin n → Carrier} {D : Diagram n} (Hy : Hyp xs D)
         (δ eps : ℚ) (dd : δ + δ ≡ eps) (0≤δ : 0ℚ ≤ δ) (E : ∀ i → Entry (xs i) 1 δ) where
  open Diagram D
  open Hyp Hy

  σ : Support n
  σ = tabulate (λ i → act (E i))

  v : Vec ℚ n
  v = tabulate (λ i → val (E i))

  ls : ∀ i → lookup σ i ≡ act (E i)
  ls i = lookup∘tabulate (λ j → act (E j)) i

  lv : ∀ i → lookup v i ≡ val (E i)
  lv i = lookup∘tabulate (λ j → val (E j)) i

  0≤eps : 0ℚ ≤ eps
  0≤eps = ≤-trans 0≤δ (≤-trans (≤-reflexive (≡-sym (e0 δ))) (≤-trans (+-mono-≤ (≤-refl {δ}) 0≤δ) (≤-reflexive dd)))
    where e0 : ∀ a → a + 0ℚ ≡ a
          e0 = solve-∀

  δ≤eps : δ ≤ eps
  δ≤eps = ≤-trans (≤-reflexive (≡-sym (e0 δ))) (≤-trans (+-mono-≤ (≤-refl {δ}) 0≤δ) (≤-reflexive dd))
    where e0 : ∀ a → a + 0ℚ ≡ a
          e0 = solve-∀

  eps≡ : ∀ (e : ℚ) → e ≡ 0ℚ + e
  eps≡ = solve-∀

  -- P ≤ Q + d gives P − Q ≤ 0 + d.
  sub≤ : ∀ P Q d → P ≤ Q + d → P + - Q ≤ 0ℚ + d
  sub≤ P Q d h = ≤-trans (+-mono-≤ h (≤-refl { - Q })) (≤-reflexive (e Q d))
    where e : ∀ Q d → (Q + d) + - Q ≡ 0ℚ + d
          e = solve-∀

  -- L ≤ s + δ gives − s ≤ − L + δ.
  negL : ∀ L s d → L ≤ s + d → - s ≤ - L + d
  negL L s d h = ≤-trans (≤-reflexive (e1 L s)) (≤-trans (+-mono-≤ h (≤-refl {(- s) + - L})) (≤-reflexive (e2 s d L)))
    where
      e1 : ∀ L s → - s ≡ L + ((- s) + - L)
      e1 = solve-∀
      e2 : ∀ s d L → (s + d) + ((- s) + - L) ≡ - L + d
      e2 = solve-∀

  Sat~ : Row n → Set
  Sat~ = SatRelax eps v

  relaxD : ∀ a → a ≤ eps → a ≤ 0ℚ + eps
  relaxD a h = ≤-trans h (≤-reflexive (eps≡ eps))

  unitPart : ∀ b → b ≡ act (E i0) → All Sat~ (fixed0 D b i0)
  unitPart b pb with view (E i0)
  ... | inj₂ (pa , un) = ⊥-elim (unb-lb (unb-cong unitEq un) ulb)
  ... | inj₁ (pa , lb , cu , u≤) rewrite ≡-trans pb pa =
    relax-up v eps i0 0ℚ (lv i0) (≤-trans s≤0 (≤-trans 0≤eps (≤-reflexive (eps≡ eps))))
      All.∷ relax-lo v eps i0 0ℚ (lv i0) (≤-trans (negL 0ℚ _ δ (≤-trans (ulb _ (C⇒H (cong unitEq cu))) u≤))
                                                  (≤-trans (≤-reflexive (e0 δ)) (≤-trans δ≤eps (≤-reflexive (eps≡ eps)))))
      All.∷ All.[]
    where
      s≤0 : val (E i0) ≤ 0ℚ
      s≤0 = lb 0ℚ (H-cong {ε} {xs i0} {0ℚ} (≈-sym unitEq) H-unit)
      e0 : ∀ a → - 0ℚ + a ≡ a
      e0 = solve-∀

  lowPart : ∀ b → b ≡ act (E iD) → All Sat~ (lowRow D b)
  lowPart b pb with view (E iD)
  ... | inj₂ (pa , un) = ⊥-elim (unb-lb un Dlb)
  ... | inj₁ (pa , lb , cu , u≤) rewrite ≡-trans pb pa =
    relax-lo v eps iD (- L) (lv iD)
      (≤-trans (negL L _ δ (≤-trans (lb≤ Dlb cu) u≤)) (+-mono-≤ (≤-refl { - L }) δ≤eps)) All.∷ All.[]

  highPart : ∀ {i u} b → b ≡ act (E i) → C (xs i) u → All Sat~ (highRow D b (i , u))
  highPart {i} {u} b pb cu with view (E i)
  ... | inj₂ (pa , un) rewrite ≡-trans pb pa = All.[]
  ... | inj₁ (pa , lb , cu' , u≤) rewrite ≡-trans pb pa =
    relax-up v eps i u (lv i) (≤-trans (lb≤ lb cu) (≤-trans (≤-reflexive (≡-sym (e0 u))) (+-mono-≤ (≤-refl {u}) 0≤eps))) All.∷ All.[]
    where e0 : ∀ a → a + 0ℚ ≡ a
          e0 = solve-∀

  highsPart : ∀ hs → (∀ {i u} → (i , u) ∈ hs → C (xs i) u) → All Sat~ (highRows D σ hs)
  highsPart [] ok = All.[]
  highsPart ((i , u) ∷ hs) ok = ++⁺ (highPart (lookup σ i) (ls i) (ok (here refl))) (highsPart hs (λ m → ok (there m)))

  -- A bounded sum constituent with an unbounded one makes the sum unbounded.
  unb-sum : ∀ {i j k} → xs k ≈ xs i ∙ xs j → Unbounded (xs i) → Unbounded (xs k)
  unb-sum {i} {j} {k} eq un = unb-cong (≈-sym eq) (sum-unbounded un (proj₂ (cost (xs j))))

  unb-sum' : ∀ {i j k} → xs k ≈ xs i ∙ xs j → Unbounded (xs j) → Unbounded (xs k)
  unb-sum' {i} {j} {k} eq un =
    unb-cong (≈-sym eq) (unb-cong (comm (xs j) (xs i)) (sum-unbounded un (proj₂ (cost (xs i)))))

  sumPart : ∀ {i j k} si sj sk → si ≡ act (E i) → sj ≡ act (E j) → sk ≡ act (E k)
          → xs k ≈ xs i ∙ xs j → All Sat~ (sumRow D si sj sk i j k)
  sumPart {i} {j} {k} si sj sk pi pj pk eq with view (E i) | view (E j) | view (E k)
  ... | inj₁ (ai , lbi , cui , ui≤) | inj₁ (aj , lbj , cuj , uj≤) | inj₁ (ak , lbk , cuk , uk≤)
      rewrite ≡-trans pi ai | ≡-trans pj aj | ≡-trans pk ak =
    relax-sum1 v eps i j k 0ℚ (lv i) (lv j) (lv k)
      (≤-trans (sub≤ (val (E i) + val (E j)) (val (E k)) δ
                  (sum-row-≥ {xs i} {xs j} {val (E i)} {val (E j)} {val (E k)} {upv (E k)} {δ} lbi (pinned lbj) lbj
                     (cong {xs k} {xs i ∙ xs j} {upv (E k)} eq cuk) uk≤))
               (+-mono-≤ (≤-refl {0ℚ}) δ≤eps))
    All.∷ relax-sum2 v eps i j k 0ℚ (lv i) (lv j) (lv k)
      (sub≤ (val (E k)) (val (E i) + val (E j)) eps
         (≤-trans (sum-row-≤ {xs i} {xs j} {val (E i)} {upv (E i)} {δ} {val (E j)} {upv (E j)} {δ} {val (E k)}
                      (lb-cong {xs k} {xs i ∙ xs j} eq lbk) cui cuj ui≤ uj≤)
                  (+-mono-≤ (≤-refl {val (E i) + val (E j)}) (≤-reflexive dd))))
    All.∷ All.[]
  ... | inj₁ (ai , lbi , cui , ui≤) | inj₁ (aj , lbj , cuj , uj≤) | inj₂ (ak , unk)
      rewrite ≡-trans pi ai | ≡-trans pj aj | ≡-trans pk ak =
    ⊥-elim (sum-bounded {xs i} {xs j} lbi (pinned lbj) lbj (unb-cong eq unk))
  ... | inj₁ (ai , lbi , cui , ui≤) | inj₂ (aj , unj) | inj₁ (ak , lbk , cuk , uk≤)
      rewrite ≡-trans pi ai | ≡-trans pj aj | ≡-trans pk ak =
    ⊥-elim (unb-lb (unb-sum' eq unj) lbk)
  ... | inj₁ (ai , lbi , cui , ui≤) | inj₂ (aj , unj) | inj₂ (ak , unk)
      rewrite ≡-trans pi ai | ≡-trans pj aj | ≡-trans pk ak = All.[]
  ... | inj₂ (ai , uni) | _ | inj₁ (ak , lbk , cuk , uk≤)
      rewrite ≡-trans pi ai | ≡-trans pk ak = ⊥-elim (unb-lb (unb-sum eq uni) lbk)
  ... | inj₂ (ai , uni) | _ | inj₂ (ak , unk)
      rewrite ≡-trans pi ai | ≡-trans pk ak = All.[]

  sumsPart : ∀ ss → (∀ {i j k} → (i , j , k) ∈ ss → xs k ≈ xs i ∙ xs j) → All Sat~ (sumRows D σ ss)
  sumsPart [] ok = All.[]
  sumsPart ((i , j , k) ∷ ss) ok =
    ++⁺ (sumPart (lookup σ i) (lookup σ j) (lookup σ k) (ls i) (ls j) (ls k) (ok (here refl)))
        (sumsPart ss (λ m → ok (there m)))

  -- Winning target of a rule: a bounded target maximising u − s, if any.
  WinProp : (ρ : Rule n) → Win ρ → Set
  WinProp ρ nothing = ∀ l → act (E (Rule.yi ρ l)) ≡ false
  WinProp ρ (just j) = act (E (Rule.yi ρ j)) ≡ true
    × (∀ l → act (E (Rule.yi ρ l)) ≡ true
           → upv (E (Rule.yi ρ l)) + - Rule.ss ρ l ≤ upv (E (Rule.yi ρ j)) + - Rule.ss ρ j)

  fwin : ∀ ρ → Σ (Win ρ) (WinProp ρ)
  fwin ρ with pick (Rule.k ρ) (λ l → act (E (Rule.yi ρ l))) (λ l → upv (E (Rule.yi ρ l)) + - Rule.ss ρ l)
  ... | inj₁ (j , aj , w) = just j , aj , w
  ... | inj₂ none = nothing , none

  winsOf : ∀ rs → Wins rs
  winsOf [] = All.[]
  winsOf (ρ ∷ rs) = proj₁ (fwin ρ) All.∷ winsOf rs

  shift : ∀ u s t → u + - s ≤ t → u ≤ s + t
  shift u s t h = ≤-trans (≤-reflexive (e u s)) (≤-trans (+-mono-≤ h (≤-refl {s})) (≤-reflexive (e' s t)))
    where e : ∀ u s → u ≡ (u + - s) + s
          e = solve-∀
          e' : ∀ s t → t + s ≡ s + t
          e' = solve-∀

  -- s_x ≤ r + (u_j − s_j), s_x ≤ ... : final arithmetic of the rule row.
  finR : ∀ sx sy uj r ss d → sx ≤ r + (uj + - ss) → uj ≤ sy + d → sx + - sy ≤ (r + - ss) + d
  finR sx sy uj r ss d h1 h2 = ≤-trans (+-mono-≤ (≤-trans h1 (+-mono-≤ (≤-refl {r}) (+-mono-≤ h2 (≤-refl { - ss})))) (≤-refl { - sy })) (≤-reflexive (e sy d r ss))
    where e : ∀ sy d r ss → (r + ((sy + d) + - ss)) + - sy ≡ (r + - ss) + d
          e = solve-∀

  unbOf : ∀ {i} (e : Entry (xs i) 1 δ) → act e ≡ false → Unbounded (xs i)
  unbOf e pf with view e
  ... | inj₂ (_ , un) = un
  ... | inj₁ (pa , _) = tf (≡-trans (≡-sym pa) pf)

  rulePart : ∀ ρ → ValidH (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)
           → ∀ b → b ≡ act (E (Rule.xi ρ)) → ∀ sy → (∀ l → sy l ≡ act (E (Rule.yi ρ l)))
           → ∀ w → WinProp ρ w → All Sat~ (ruleRow D ρ b w sy)
  rulePart ρ V b pb sy psy nothing wp with view (E (Rule.xi ρ))
  ... | inj₂ (pa , un) rewrite ≡-trans pb pa = All.[]
  ... | inj₁ (pa , lb , cu , u≤) rewrite ≡-trans pb pa =
    ⊥-elim (active-rule {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ} {val (E (Rule.xi ρ))} {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ}
              V lb (λ l → unbOf (E (Rule.yi ρ l)) (wp l)))
  rulePart ρ V b pb sy psy (just j) (aj , wmax) with view (E (Rule.xi ρ))
  ... | inj₂ (pa , un) rewrite ≡-trans pb pa = All.[]
  ... | inj₁ (pa , lb , cu , u≤) rewrite ≡-trans pb pa with sy j in esy
  ...   | false = tf (≡-trans (≡-sym aj) (≡-trans (≡-sym (psy j)) esy))
  ...   | true with view (E (Rule.yi ρ j))
  ...     | inj₂ (pj , _) = tf (≡-trans (≡-sym aj) pj)
  ...     | inj₁ (pj , lby , cuy , uy≤) =
    relax-diff v eps (Rule.xi ρ) (Rule.yi ρ j) (Rule.r ρ + - Rule.ss ρ j) (lv (Rule.xi ρ)) (lv (Rule.yi ρ j))
      (≤-trans (finR (val (E (Rule.xi ρ))) (val (E (Rule.yi ρ j))) (upv (E (Rule.yi ρ j))) (Rule.r ρ) (Rule.ss ρ j) δ
                  key uy≤)
               (+-mono-≤ (≤-refl {Rule.r ρ + - Rule.ss ρ j}) δ≤eps)) All.∷ All.[]
    where
      t : ℚ
      t = upv (E (Rule.yi ρ j)) + - Rule.ss ρ j
      prem : ∀ l → H (xs (Rule.yi ρ l)) (Rule.ss ρ l + t)
      prem l with view (E (Rule.yi ρ l))
      ... | inj₂ (_ , un) = un (Rule.ss ρ l + t)
      ... | inj₁ (pl , _ , cul , _) =
        H-up {xs (Rule.yi ρ l)} {upv (E (Rule.yi ρ l))} {Rule.ss ρ l + t} (C⇒H {xs (Rule.yi ρ l)} cul) (shift (upv (E (Rule.yi ρ l))) (Rule.ss ρ l) t (wmax l pl))
      key : val (E (Rule.xi ρ)) ≤ Rule.r ρ + t
      key = rule-bound {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ} {val (E (Rule.xi ρ))} {t} {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ} V prem lb

  rulesPart : ∀ rs → (∀ {ρ} → ρ ∈ rs → ValidH (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ))
            → All Sat~ (ruleRows D σ rs (winsOf rs))
  rulesPart [] ok = All.[]
  rulesPart (ρ ∷ rs) ok =
    ++⁺ (rulePart ρ (ok (here refl)) (lookup σ (Rule.xi ρ)) (ls (Rule.xi ρ)) (λ l → lookup σ (Rule.yi ρ l))
           (λ l → ls (Rule.yi ρ l)) (proj₁ (fwin ρ)) (proj₂ (fwin ρ)))
        (rulesPart rs (λ m → ok (there m)))

  -- The vector of lower ends solves the system of σ and the winning targets up to ε.
  relaxed-of-entries : All Sat~ (system D σ (winsOf rules))
  relaxed-of-entries =
    ++⁺ (unitPart (lookup σ i0) (ls i0)) (++⁺ (lowPart (lookup σ iD) (ls iD))
      (++⁺ (highsPart highs highOk) (++⁺ (sumsPart sums sumOk) (rulesPart rules ruleOk))))
