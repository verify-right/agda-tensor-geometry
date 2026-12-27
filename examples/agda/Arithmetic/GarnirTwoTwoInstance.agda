{-# OPTIONS --safe --without-K #-}

-- The (2,2) instance of the Garnir vanishing theorem `garnir-vanishing-subset`.
--
-- Tableau t = [0 1 / 2 3] (entries 0..3), columns {0,2} and {1,3}, rows {0,1} and {2,3}.
-- Garnir sets A = {0,2} (column 0) and B = {1} (column 1), |A| + |B| = 3 > 2 rows; they span
-- X = {0,1,2} ⊊ Fin 4, embedded by ι = inject₁ : Fin 3 ↪ Fin 4.
--   C = {1, (0 2)} × {1, (1 3)}        column group of t
--   H = {1, (0 2)} = S_A               ⊆ C
--   R = {1, (0 1), (1 2)}              transversal of H in S_X
-- `coset` (R ⋆ H ↭ S_X) is checked by `Arithmetic.ListPermutationSearch`; the finite facts
-- about C and H are checked by decidability of ≈ₛ on Fin 4.
-- The coefficient group is (ℚ,+); the vector v₀ ∈ (Fin 4 → ℚ) is the row index of each entry,
-- so it depends only on rows.  The theorem gives Σ_{r∈R} r (Σ_{k∈C} k v₀) = 0.
-- This instance reproduces, from the abstract Garnir theory, the cancellation proved for the
-- Specht module S^(2,2) in Arithmetic.SpechtTwoTwoGarnir.G-vanishes (there with the
-- concrete polytabloid vector of Arithmetic.SpechtTwoTwo).
-- Reference: James, LNM 682, §7–8.

module Arithmetic.GarnirTwoTwoInstance where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool)
import Data.Bool.Properties as BoolP
open import Data.Fin.Base using (Fin; zero; suc; inject₁)
open import Data.Fin.Patterns
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; map; concatMap; length)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.All using (All; []; _∷_; all?; lookupAny)
open import Data.List.Relation.Unary.AllPairs using (allPairs?)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
open import Data.List.Relation.Unary.Any using (Any; any?)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
open import Data.Maybe.Base using (Maybe; just; nothing; from-just)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Relation.Binary.PropositionalEquality as Eq
import Data.Rational.Properties as ℚP
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst; sym)
open import Relation.Nullary.Decidable using (Dec; map′; toWitness; _×?_; ¬?)
open import Relation.Nullary.Negation using (¬_)
open import Data.Unit.Base using (tt)
import Data.Fin.Permutation as FP

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid; allSPerms)
open import Arithmetic.SignedPermutationExtend
open import Arithmetic.SignedSumSetoid
open import Arithmetic.GarnirAssemblySetoid using (map-∘-≋; map-act-↭; swapE)
open import Arithmetic.GarnirAssembly using (tf-pointwise)
open import Arithmetic.GarnirSubset
open import Arithmetic.SignedRepresentation using (Representation; module Representation; functions)
open import Arithmetic.GarnirTableau
open import Arithmetic.ListPermutationSearch
open import Arithmetic.TorsionFreeCancellation using (torsionFree-ℚ; TorsionFree; repℚ)
open SPerm

------------------------------------------------------------------------
-- Coefficients and the tableau

V : AbelianGroup _ _
V = ℚP.+-0-abelianGroup

-- the functions Fin 4 → ℚ, permuted by their argument
ρ : Representation 4 _ _
ρ = functions V

open Representation ρ using (W; act)

-- ι = inject₁ : Fin 3 ↪ Fin 4 with partial inverse `pre`
E : Emb 3 4
E = record
  { ι = inject₁ ; pre = pre′ ; pre-ι = pre-ι′ ; ι-pre = ι-pre′ }
  where
  pre′ : Fin 4 → Maybe (Fin 3)
  pre′ 0F = just 0F
  pre′ 1F = just 1F
  pre′ 2F = just 2F
  pre′ 3F = nothing
  pre-ι′ : ∀ a → pre′ (inject₁ a) ≡ just a
  pre-ι′ 0F = refl
  pre-ι′ 1F = refl
  pre-ι′ 2F = refl
  ι-pre′ : ∀ {x a} → pre′ x ≡ just a → inject₁ a ≡ x
  ι-pre′ {0F} refl = refl
  ι-pre′ {1F} refl = refl
  ι-pre′ {2F} refl = refl
  ι-pre′ {3F} ()

-- positions (row , column) of the entries of [0 1 / 2 3]
pos : Fin 4 → Fin 2 × Fin 2
pos 0F = 0F , 0F
pos 1F = 0F , 1F
pos 2F = 1F , 0F
pos 3F = 1F , 1F

-- A = {0,2}, B = {1} as maps into X = Fin 3
jA : Fin 2 → Fin 3
jA 0F = 0F
jA 1F = 2F

jB : Fin 1 → Fin 3
jB 0F = 1F

disjointJ : ∀ i k → jA i ≢ jB k
disjointJ 0F 0F ()
disjointJ 1F 0F ()

-- the row of an entry, as a rational; v₀ depends only on rows
qrow : Fin 2 → ℚ
qrow 0F = 0ℚ
qrow 1F = 1ℚ

v₀ : Fin 4 → ℚ
v₀ x = qrow (rowOf pos x)

row-dep : ∀ y z → rowOf pos y ≡ rowOf pos z → v₀ y ≡ v₀ z
row-dep y z e = cong qrow e

------------------------------------------------------------------------
-- Finite groups of signed permutations of Fin 4

dec≈ : (p q : SPerm (Fin 4)) → Dec (p ≈ₛ q)
dec≈ p q = map′ (λ { (f , s) → mk≈ f s }) (λ e → _≈ₛ_.fun≈ e , _≈ₛ_.sign≈ e)
  (FinP.all? (λ x → Inverse.to (π p) x ≟ Inverse.to (π q) x) ×? (sign p BoolP.≟ sign q))

t02 t13 t01 t12 : SPerm (Fin 4)
t02 = transposition 0F 2F (λ ())
t13 = transposition 1F 3F (λ ())
t01 = transposition 0F 1F (λ ())
t12 = transposition 1F 2F (λ ())

C R H : List (SPerm (Fin 4))
C = idₚ ∷ t02 ∷ t13 ∷ (t02 ∘ₚ t13) ∷ []
H = idₚ ∷ t02 ∷ []
R = idₚ ∷ t01 ∷ t12 ∷ []

uC : UniqueS.Unique (SPermSetoid 4) C
uC = toWitness {a? = allPairs? (λ x y → ¬? (dec≈ x y)) C} tt

------------------------------------------------------------------------
-- closure of C under ∘ₚ and inverses, as `Any (_≈ₛ_)` facts

private
  S4 = SPermSetoid 4
  open import Relation.Binary.Bundles using (Setoid)
  open import Data.Bool.Base using (_xor_)
  open import Relation.Binary.PropositionalEquality using (cong₂)

∘-cong : ∀ {x x′ y y′ : SPerm (Fin 4)} → x ≈ₛ x′ → y ≈ₛ y′ → (x ∘ₚ y) ≈ₛ (x′ ∘ₚ y′)
∘-cong {x} {x′} {y} {y′} ex ey =
  mk≈ (λ z → Eq.trans (cong (Inverse.to (π x)) (_≈ₛ_.fun≈ ey z)) (_≈ₛ_.fun≈ ex (Inverse.to (π y′) z)))
      (cong₂ _xor_ (_≈ₛ_.sign≈ ex) (_≈ₛ_.sign≈ ey))
  where import Relation.Binary.PropositionalEquality as Eq

closed-all : All (λ k → All (λ l → Any ((k ∘ₚ l) ≈ₛ_) C) C) C
closed-all = toWitness {a? = all? (λ k → all? (λ l → any? (dec≈ (k ∘ₚ l)) C) C) C} tt

involutive-all : All (λ k → (k ∘ₚ k) ≈ₛ idₚ) C
involutive-all = toWitness {a? = all? (λ k → dec≈ (k ∘ₚ k) idₚ) C} tt

∘-closed : ∀ {x y} → Any (x ≈ₛ_) C → Any (y ≈ₛ_) C → Any ((x ∘ₚ y) ≈ₛ_) C
∘-closed {x} {y} ax ay = Any.map (λ e → Setoid.trans S4 (∘-cong (proj₂ pk) (proj₂ pl)) e) (proj₁ pl)
  where
  pk = lookupAny closed-all ax
  pl = lookupAny (proj₁ pk) ay

inv : ∀ {x} → Any (x ≈ₛ_) C → ∃ λ y → Any (y ≈ₛ_) C × (x ∘ₚ y) ≈ₛ idₚ
inv {x} ax = x , ax , Setoid.trans S4 (∘-cong (proj₂ pk) (proj₂ pk)) (proj₁ pk)
  where
  pk = lookupAny involutive-all ax

H⊆C : All (λ h → Any (h ≈ₛ_) C) H
H⊆C = toWitness {a? = all? (λ h → any? (dec≈ h) C) H} tt

------------------------------------------------------------------------
-- R ⋆ H is S_X up to ≈ₛ

open Signed W using (_⋆_)

_⋆ₚ_ : List (SPerm (Fin 4)) → List (SPerm (Fin 4)) → List (SPerm (Fin 4))
R′ ⋆ₚ H′ = concatMap (λ r → map (r ∘ₚ_) H′) R′

star-map : ∀ R′ H′ → PW.Pointwise (_≈ₑ_ W) (map act R′ ⋆ map act H′) (map act (R′ ⋆ₚ H′))
star-map []       H′ = PW.[]
star-map (r ∷ R′) H′ =
  subst (PW.Pointwise (_≈ₑ_ W) _) (sym (ListP.map-++ act (map (r ∘ₚ_) H′) (R′ ⋆ₚ H′)))
        (PW.++⁺ (map-∘-≋ ρ r H′) (star-map R′ H′))

-- the six products r ∘ h are, up to ≈ₛ, the extensions of the six permutations of Fin 3
R⋆H↭S : Perm._↭_ S4 (R ⋆ₚ H) (map (extend E) (allSPerms 3))
R⋆H↭S = from-just (search S4 dec≈ (R ⋆ₚ H) (map (extend E) (allSPerms 3)))

coset : _↭ₑ_ W (map act R ⋆ map act H) (map (actE ρ E) (allSPerms 3))
coset = Perm.trans (Perm.refl (star-map R H))
  (subst (λ z → _↭ₑ_ W (map act (R ⋆ₚ H)) z)
         (sym (ListP.map-∘ {g = act} {f = extend E} (allSPerms 3)))
         (map-act-↭ ρ R⋆H↭S))

------------------------------------------------------------------------
-- rows: mixed-row and swap-fixes

mixed-row : All (λ k → ∃ λ i → ∃ λ j → rowIn pos k (inject₁ (jA i)) ≡ rowIn pos k (inject₁ (jB j))) C
mixed-row = (0F , 0F , refl) ∷ (1F , 0F , refl) ∷ (1F , 0F , refl) ∷ (0F , 0F , refl) ∷ []

swap-fixes : ∀ k i j → rowIn pos k (inject₁ (jA i)) ≡ rowIn pos k (inject₁ (jB j)) →
  AbelianGroup._≈_ W
    (Signed.SEnd.fun (swapE ρ (λ i → inject₁ (jA i)) (λ j → inject₁ (jB j))
                            (λ i k e → disjointJ i k (ι-inj E e)) i j)
                     (Signed.SEnd.fun (act k) v₀))
    (Signed.SEnd.fun (act k) v₀)
swap-fixes k i j same x =
  swap-fixes-tabloid (inject₁ (jA i)) (inject₁ (jB j)) (λ e → disjointJ i j (ι-inj E e))
                     pos k same _≡_ v₀ row-dep x

rep≡ : ∀ n x → Signed.rep V n x ≡ repℚ n x
rep≡ ℕ.zero    x = refl
rep≡ (ℕ.suc n) x = cong (x +_) (rep≡ n x)

torsionFree-V : TorsionFree V
torsionFree-V n x z = torsionFree-ℚ n x (Eq.trans (sym (rep≡ (ℕ.suc n) x)) z)

torsionFree-W : TorsionFree W
torsionFree-W = tf-pointwise {n = 4} V torsionFree-V

------------------------------------------------------------------------
-- the theorem

-- Σ_{r∈R} r · Σ_{k∈C} k · v₀ = 0 in (Fin 4 → ℚ)
garnir-two-two : AbelianGroup._≈_ W
  (Signed.signed-sum W (map act R) (Signed.signed-sum W (map act C) v₀))
  (AbelianGroup.ε W)
garnir-two-two =
  garnir-vanishing-subset ρ E jA jB disjointJ C R H v₀ (rowIn pos)
    mixed-row swap-fixes uC ∘-closed inv H⊆C coset (1 , refl) torsionFree-W
