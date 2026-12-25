{-# OPTIONS --safe --without-K #-}
-- Subsets of the modes 2i+1 (i < N), listed from the largest index down as in
-- Arithmetic.TiltModes, against the fermionic states of Arithmetic.FermionEnergy
-- (which list the smallest mode first).
--
--   `wN`        : the weight of a subset, as a natural number
--   `rev`       : reversal, an injection  Vec Bool N → State N  with
--                 energy (rev S) = wN S                        (`energy-rev`)
--   `cnt≤D`     : #{S : wN S ≤ H} ≤ D N H                      (`cnt≤D`)
--   `ω-mv`      : ω(S)·b^{wN S} = a^{wN S}·b^{N²}              (`ω-mv`)
--   `ω-window`  : b^L·ω(S) ≤ a^L·b^{N²}  for a ≤ b, L ≤ wN S  (`ω-window`)
-- The last two say that the product measure with occupation weights a^(2i+1)
-- and empty weights b^(2i+1) gives the subset S the weight a^w b^(N²−w).
module Arithmetic.TiltWindowCount where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕ
import Data.Nat.Tactic.RingSolver as ℕS
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (filter⁺)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.ProductMoments using (sumSub; sumSub-ext; ω; w)
open import Probability.ProductWindow using (ind; ind-yes)
open import Arithmetic.TiltModes using (dsv; mv; pw; dd; 0≤mode; 1≤mode; 0≤*; 0≤pw; pw-mono; 0≤1; mulˡ; mulʳ; cancelʳ; 1≤pw; 1≤*)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (weightFrom; energy; allStates; all-complete)
open import Arithmetic.FermionStateCount using (D; Unique-allStates)
open import Arithmetic.FermionAsymptoticUpper using (length-filter-++; length-filter-map)
open import Arithmetic.ListCardinality using (length-inj)

------------------------------------------------------------------------
-- Weights as natural numbers

bit : ℕ → Bool → ℕ
bit k true  = k
bit k false = 0

wN : ∀ {N} → Vec Bool N → ℕ
wN []                = 0
wN {suc N} (b ∷ S)   = bit (2 ℕ.* N ℕ.+ 1) b ℕ.+ wN {N} S

dd-eq : ∀ N → dd N ≡ + (2 ℕ.* N ℕ.+ 1)
dd-eq zero    = refl
dd-eq (suc N) =
  trans (cong (_+ + 2) (dd-eq N))
    (trans (sym (ℤ.pos-+ (2 ℕ.* N ℕ.+ 1) 2)) (cong +_ (e N)))
  where e : ∀ N → 2 ℕ.* N ℕ.+ 1 ℕ.+ 2 ≡ 2 ℕ.* suc N ℕ.+ 1
        e = ℕS.solve-∀

-- The ℤ-weight of the Boolean vector is the cast of its natural weight.
w-wN : ∀ N (S : Vec Bool N) → w (dsv N) S ≡ + wN S
w-wN zero    []          = refl
w-wN (suc N) (true ∷ S)  = trans (cong₂ _+_ (dd-eq N) (w-wN N S)) (sym (ℤ.pos-+ (2 ℕ.* N ℕ.+ 1) (wN S)))
w-wN (suc N) (false ∷ S) = w-wN N S

------------------------------------------------------------------------
-- Reversal: subsets listed from the top mode ↔ states listed from the bottom mode

snoc : ∀ {n} → Vec Bool n → Bool → Vec Bool (suc n)
snoc []      b = b ∷ []
snoc (c ∷ x) b = c ∷ snoc x b

rev : ∀ {n} → Vec Bool n → Vec Bool n
rev []      = []
rev (b ∷ S) = snoc (rev S) b

snoc-inj : ∀ {n} {x y : Vec Bool n} {b c} → snoc x b ≡ snoc y c → x ≡ y × b ≡ c
snoc-inj {x = []}    {[]}    refl = refl , refl
snoc-inj {x = a ∷ x} {a' ∷ y} eq with cons-inj eq
  where cons-inj : ∀ {n} {a a' : Bool} {u v : Vec Bool n} → a ∷ u ≡ a' ∷ v → a ≡ a' × u ≡ v
        cons-inj refl = refl , refl
... | ea , ru with snoc-inj ru
...   | q , r = cong₂ _∷_ ea q , r

rev-inj : ∀ {n} {S T : Vec Bool n} → rev S ≡ rev T → S ≡ T
rev-inj {S = []}    {[]}    _  = refl
rev-inj {S = b ∷ S} {c ∷ T} eq with snoc-inj eq
... | q , refl = cong (b ∷_) (rev-inj q)

-- Energy of a state with one mode appended at the top.
weightFrom-snoc : ∀ {n} p q (x : Vec Bool n) b → q ≡ p ℕ.+ n →
  weightFrom p (snoc x b) ≡ weightFrom p x ℕ.+ bit (2 ℕ.* q ℕ.+ 1) b
weightFrom-snoc p q []      true  eq =
  trans (ℕ.+-identityʳ _) (cong (λ r → 2 ℕ.* r ℕ.+ 1) (sym (trans eq (ℕ.+-identityʳ p))))
weightFrom-snoc p q []      false eq = refl
weightFrom-snoc p q (true ∷ x)  b eq =
  trans (cong ((2 ℕ.* p ℕ.+ 1) ℕ.+_) (weightFrom-snoc (suc p) q x b (trans eq (ℕ.+-suc p _))))
        (sym (ℕ.+-assoc (2 ℕ.* p ℕ.+ 1) _ _))
weightFrom-snoc p q (false ∷ x) b eq = weightFrom-snoc (suc p) q x b (trans eq (ℕ.+-suc p _))

energy-rev : ∀ {N} (S : Vec Bool N) → energy (rev S) ≡ wN S
energy-rev []                  = refl
energy-rev {suc N} (b ∷ S) =
  trans (weightFrom-snoc 0 N (rev S) b refl)
        (trans (cong (ℕ._+ bit (2 ℕ.* N ℕ.+ 1) b) (energy-rev S)) (ℕ.+-comm (wN S) _))

------------------------------------------------------------------------
-- Counting: #{S : wN S ≤ H} ≤ D N H

ind-no : ∀ {H x} → ¬ (x ≤ H) → ind H x ≡ 0ℤ
ind-no {H} {x} h with x ℤ.≤? H
... | yes p = ⊥-elim (h p)
... | no _  = refl

cntLen : ∀ n (g : Vec Bool n → ℕ) H →
  sumSub n (λ S → ind (+ H) (+ g S)) ≡ + length (filter (λ S → g S ℕ.≤? H) (allStates n))
cntLen zero    g H =
  trans (go (g []) H (g [] ℕ.≤? H))
        (cong +_ (sym (filter-single (λ S → g S ℕ.≤? H) [])))
  where
  go : ∀ k H (d : Dec (k ℕ.≤ H)) → ind (+ H) (+ k) ≡ + (if does d then 1 else 0)
  go k H (yes p) = ind-yes (+≤+ p)
  go k H (no ¬p) = ind-no (λ { (+≤+ q) → ¬p q })
  filter-single : ∀ {A : Set} {P : A → Set} (P? : ∀ x → Dec (P x)) x →
                  length (filter P? (x ∷ [])) ≡ (if does (P? x) then 1 else 0)
  filter-single P? x with P? x
  ... | yes _ = refl
  ... | no _  = refl
cntLen (suc n) g H =
  trans (cong₂ _+_ (cntLen n (λ S → g (true ∷ S)) H) (cntLen n (λ S → g (false ∷ S)) H))
    (trans (ℤ.+-comm (+ at) (+ af))
      (trans (sym (ℤ.pos-+ af at)) (cong +_ (sym rhs-eq))))
  where
  at af : ℕ
  at = length (filter (λ S → g (true ∷ S) ℕ.≤? H) (allStates n))
  af = length (filter (λ S → g (false ∷ S) ℕ.≤? H) (allStates n))
  rhs-eq : length (filter (λ S → g S ℕ.≤? H) (allStates (suc n))) ≡ af ℕ.+ at
  rhs-eq = trans (length-filter-++ (λ S → g S ℕ.≤? H) (map (false ∷_) (allStates n)) (map (true ∷_) (allStates n)))
             (cong₂ ℕ._+_ (length-filter-map (λ S → g S ℕ.≤? H) (false ∷_) (allStates n))
                          (length-filter-map (λ S → g S ℕ.≤? H) (true ∷_) (allStates n)))

cnt≤D : ∀ N H → sumSub N (λ S → ind (+ H) (w (dsv N) S)) ≤ + D N H
cnt≤D N H =
  ℤ.≤-trans (ℤ.≤-reflexive (sumSub-ext N (λ S → cong (ind (+ H)) (w-wN N S))))
   (ℤ.≤-trans (ℤ.≤-reflexive (cntLen N wN H)) (+≤+ len≤))
  where
  P? : (S : Vec Bool N) → Dec (wN S ℕ.≤ H)
  P? S = wN S ℕ.≤? H
  len≤ : length (filter P? (allStates N)) ℕ.≤ D N H
  len≤ = length-inj {f = rev} rev-inj (filter⁺ P? (Unique-allStates N)) sub
    where
    sub : ∀ {z} → z ∈ filter P? (allStates N) →
          rev z ∈ filter (λ x → energy x ℕ.≤? H) (allStates N)
    sub {z} z∈ = ∈-filter⁺ (λ x → energy x ℕ.≤? H) (all-complete (rev z))
                   (subst (ℕ._≤ H) (sym (energy-rev z)) (proj₂ (∈-filter⁻ P? {xs = allStates N} z∈)))

------------------------------------------------------------------------
-- The weight of a subset

pw-+ : ∀ x m n → pw x (m ℕ.+ n) ≡ pw x m * pw x n
pw-+ x zero    n = sym (ℤ.*-identityˡ _)
pw-+ x (suc m) n = trans (cong (x *_) (pw-+ x m n)) (sym (ℤ.*-assoc x _ _))

pw-mode : ∀ x N → x * pw (x * x) N ≡ pw x (2 ℕ.* N ℕ.+ 1)
pw-mode x zero    = refl
pw-mode x (suc N) =
  trans (e x (pw (x * x) N))
    (trans (cong (λ r → x * (x * r)) (pw-mode x N))
           (cong (pw x) (e2 N)))
  where
  e2 : ∀ N → suc (suc (2 ℕ.* N ℕ.+ 1)) ≡ 2 ℕ.* suc N ℕ.+ 1
  e2 = ℕS.solve-∀
  e : ∀ x p → x * (x * x * p) ≡ x * (x * (x * p))
  e = solve-∀

ω-mv : ∀ a b N (S : Vec Bool N) →
  ω (mv a N) (mv b N) S * pw b (wN S) ≡ pw a (wN S) * pw b (N ℕ.* N)
ω-mv a b zero    []          = refl
ω-mv a b (suc N) (true ∷ S)  =
  trans (cong₂ (λ u p → u * ω (mv a N) (mv b N) S * p) (pw-mode a N) (pw-+ b (2 ℕ.* N ℕ.+ 1) (wN S)))
   (trans (fin (pw a d) (pw b d) (ω (mv a N) (mv b N) S) (pw b (wN S)) (pw a (wN S)) (pw b (N ℕ.* N)) (ω-mv a b N S))
     (cong₂ _*_ (sym (pw-+ a d (wN S))) (sym (trans (cong (pw b) (sq N)) (pw-+ b d (N ℕ.* N))))))
  where
  d = 2 ℕ.* N ℕ.+ 1
  sq : ∀ N → suc N ℕ.* suc N ≡ (2 ℕ.* N ℕ.+ 1) ℕ.+ N ℕ.* N
  sq = ℕS.solve-∀
  fin : ∀ ad bd om bw aw bn → om * bw ≡ aw * bn → ad * om * (bd * bw) ≡ ad * aw * (bd * bn)
  fin ad bd om bw aw bn h =
    trans (e1 ad bd om bw) (trans (cong (ad * bd *_) h) (e2 ad bd aw bn))
    where e1 : ∀ ad bd om bw → ad * om * (bd * bw) ≡ ad * bd * (om * bw)
          e1 = solve-∀
          e2 : ∀ ad bd aw bn → ad * bd * (aw * bn) ≡ ad * aw * (bd * bn)
          e2 = solve-∀
ω-mv a b (suc N) (false ∷ S) =
  trans (cong (λ v → v * ω (mv a N) (mv b N) S * pw b (wN S)) (pw-mode b N))
   (trans (fin (pw b d) (ω (mv a N) (mv b N) S) (pw b (wN S)) (pw a (wN S)) (pw b (N ℕ.* N)) (ω-mv a b N S))
     (cong (pw a (wN S) *_) (sym (trans (cong (pw b) (sq N)) (pw-+ b d (N ℕ.* N))))))
  where
  d = 2 ℕ.* N ℕ.+ 1
  sq : ∀ N → suc N ℕ.* suc N ≡ (2 ℕ.* N ℕ.+ 1) ℕ.+ N ℕ.* N
  sq = ℕS.solve-∀
  fin : ∀ bd om bw aw bn → om * bw ≡ aw * bn → bd * om * bw ≡ aw * (bd * bn)
  fin bd om bw aw bn h =
    trans (e1 bd om bw) (trans (cong (bd *_) h) (e2 bd aw bn))
    where e1 : ∀ bd om bw → bd * om * bw ≡ bd * (om * bw)
          e1 = solve-∀
          e2 : ∀ bd aw bn → bd * (aw * bn) ≡ aw * (bd * bn)
          e2 = solve-∀

-- A subset of weight ≥ L has measure at most a^L b^(N²−L).
ω-window : ∀ {a b} → 0ℤ ≤ a → a ≤ b → + 1 ≤ b → ∀ N (S : Vec Bool N) L → L ℕ.≤ wN S →
  pw b L * ω (mv a N) (mv b N) S ≤ pw a L * pw b (N ℕ.* N)
ω-window {a} {b} pa ab pb N S L L≤w with ℕ.m≤n⇒∃[o]m+o≡n L≤w
... | e , eq =
  cancelʳ _ _ (1≤pw pb (wN S))
    (ℤ.≤-trans (ℤ.≤-reflexive (lhs-eq))
      (ℤ.≤-trans (mulˡ {c = pw a L * pw b L * pw b (N ℕ.* N)} (0≤* (0≤* (0≤pw pa L) (0≤pw (0≤1 pb) L)) (0≤pw (0≤1 pb) (N ℕ.* N)))
                     (pw-mono pa ab e))
                 (ℤ.≤-reflexive rhs-eq)))
  where
  Pa Pb : ℕ → ℤ
  Pa = pw a
  Pb = pw b
  pa-w : Pa (wN S) ≡ Pa L * Pa e
  pa-w = trans (cong Pa (sym eq)) (pw-+ a L e)
  pb-w : Pb (wN S) ≡ Pb L * Pb e
  pb-w = trans (cong Pb (sym eq)) (pw-+ b L e)
  lhs-eq : Pb L * ω (mv a N) (mv b N) S * Pb (wN S)
           ≡ Pa L * Pb L * Pb (N ℕ.* N) * Pa e
  lhs-eq = trans (e1 (Pb L) (ω (mv a N) (mv b N) S) (Pb (wN S)))
             (trans (cong (Pb L *_) (ω-mv a b N S))
               (trans (cong (λ r → Pb L * (r * Pb (N ℕ.* N))) pa-w) (e2 (Pb L) (Pa L) (Pa e) (Pb (N ℕ.* N)))))
    where e1 : ∀ x y z → x * y * z ≡ x * (y * z)
          e1 = solve-∀
          e2 : ∀ pbL paL pae bn → pbL * (paL * pae * bn) ≡ paL * pbL * bn * pae
          e2 = solve-∀
  rhs-eq : Pa L * Pb L * Pb (N ℕ.* N) * Pb e ≡ Pa L * Pb (N ℕ.* N) * Pb (wN S)
  rhs-eq = trans (e3 (Pa L) (Pb L) (Pb (N ℕ.* N)) (Pb e)) (cong (Pa L * Pb (N ℕ.* N) *_) (sym pb-w))
    where e3 : ∀ x y z u → x * y * z * u ≡ x * z * (y * u)
          e3 = solve-∀
