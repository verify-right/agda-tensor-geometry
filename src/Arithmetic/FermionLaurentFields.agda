{-# OPTIONS --safe --without-K #-}
-- Laurent-valued fields of the fermion algebra.
--
-- E = `End` is the ring of laurentRing-linear operators on functions
-- State n → Laurent (`Algebra.LinearEndomorphism`); `laurentCentral` embeds
-- the Laurent ring centrally. The field with label (side, j) is the divided
-- derivative of order j: its creation and annihilation parts are
--
--   C (s,j) = Σ_r  binom(r,j) T^{e_s(r−j)}          · c_r
--   A (s,j) = Σ_r  negativeChoose(r,j) T^{e_s(−r−1−j)} · a_r
--
-- where e_true d = d, e_false d = 0 (`fieldExponent`: the first variable is
-- set to 1, the second is the Laurent indeterminate T).
--
-- Source: Lean `Fermion.creationCoeff`, `annihilationCoeff`, `fieldExponent`
-- (WickPolynomial.lean) and `fieldMatrix` (WickNormalMatrix.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/
-- Differences from the Lean: a matrix entry (α, β) is `ap T (δS β) α`
-- (column-vector convention); with this convention the Lean creation
-- operator c_r is `op false r` and the annihilation operator a_r is
-- `op true r` of `Arithmetic.FermionWick`, which uses the transposed names.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
module Arithmetic.FermionLaurentFields (n : ℕ) where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base using (_∷_; [])
open import Data.Vec.Properties using (≡-dec)
open import Data.Bool.Properties using () renaming (_≟_ to _≟B_)
open import Relation.Nullary using (yes; no; ¬_; _×-dec_; Dec)
open import Data.Integer.Properties using (_≟_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Arithmetic.FermionEnergy using (energy)
open import Arithmetic.FermionModeDegree using (modeDegree; half; modeDegree-create; modeDegree-annihilate; modeDegree-of-listMode)
open import Data.List.Base using (List; _∷_; map; _++_; length; [])
open import Data.List.Properties using (length-map)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ; _*_; -_; _-_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Laurent
import Arithmetic.FermionCoeffPair as CP
open import Algebra.Wick using (CentralEmbedding; module Algebra)
open import Arithmetic.FermionBasis using (State; choose)
open import Algebra.LinearEndomorphism laurentRing (State n)
open import Arithmetic.FermionModes using (occ; erase; wedgeSign; negativeChoose; ι; listMode; blockMode; modesFrom; indicator; indicator-nonzero; sumFin; signLength; guard; blockMode-shift)
open import Arithmetic.FermionLaurentActions
open import Arithmetic.FermionOperators laurentRing using (act)
open import Arithmetic.FermionWick laurentRing n using (op)

-- (1) The Laurent ring acts centrally on Laurent-valued operators.
laurentCentral : CentralEmbedding laurentRing End
laurentCentral = centralEmbedding

------------------------------------------------------------------------
-- Finite sums of operators

sumL : ∀ {m} → (Fin m → Lin) → Lin
sumL {zero}  F = 0ᴸ
sumL {suc m} F = F zero +ᴸ sumL (λ i → F (suc i))

ap-sumL : ∀ {m} (F : Fin m → Lin) g x → ap (sumL F) g x ≡ sumA (λ r → ap (F r) g x)
ap-sumL {zero}  F g x = refl
ap-sumL {suc m} F g x = cong (λ t → ap (F zero) g x ++ t) (ap-sumL (λ i → F (suc i)) g x)

sumA-cong : ∀ {m} {f g : Fin m → Laurent} → (∀ r → f r ≈ g r) → sumA f ≈ sumA g
sumA-cong {zero}  e = ≈-refl {[]}
sumA-cong {suc m} {f} {g} e =
  ⊕-cong {f zero} {g zero} {sumA (λ i → f (suc i))} {sumA (λ i → g (suc i))} (e zero) (sumA-cong (λ i → e (suc i)))

-- A linear map commutes with sums of scaled functions.
ap-sumA : ∀ {m} (T : Lin) (c : Fin m → Laurent) (h : Fin m → State n → Laurent) α →
  ap T (λ x → sumA (λ r → c r ⊛ h r x)) α ≈ sumA (λ r → c r ⊛ ap T (h r) α)
ap-sumA {zero}  T c h α = ap-0 T α
ap-sumA {suc m} T c h α =
  ≈-trans {ap T (λ x → (c zero ⊛ h zero x) ++ sumA (λ r → c (suc r) ⊛ h (suc r) x)) α}
    {ap T (λ x → c zero ⊛ h zero x) α ++ ap T (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α}
    {(c zero ⊛ ap T (h zero) α) ++ sumA (λ r → c (suc r) ⊛ ap T (h (suc r)) α)}
    (ap-+ T (λ x → c zero ⊛ h zero x) (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α)
    (⊕-cong {ap T (λ x → c zero ⊛ h zero x) α} {c zero ⊛ ap T (h zero) α}
       {ap T (λ x → sumA (λ r → c (suc r) ⊛ h (suc r) x)) α} {sumA (λ r → c (suc r) ⊛ ap T (h (suc r)) α)}
       (ap-• T (c zero) (h zero) α) (ap-sumA T (λ r → c (suc r)) (λ r → h (suc r)) α))

------------------------------------------------------------------------
-- Fields

FieldLabel : Set
FieldLabel = Bool × ℕ

-- Lean `fieldExponent`: the first variable is set to one.
fieldExponent : Bool → ℤ → ℤ
fieldExponent true  d = d
fieldExponent false _ = 0ℤ

-- Lean `creationCoeff`, `annihilationCoeff` (c · T^e is `monomial e c`).
creationCoeff : FieldLabel → ℕ → Laurent
creationCoeff (s , j) r = monomial (fieldExponent s (ι r - ι j)) (ι (choose r j))

annihilationCoeff : FieldLabel → ℕ → Laurent
annihilationCoeff (s , j) r = monomial (fieldExponent s (- ι r - 1ℤ - ι j)) (negativeChoose r j)

-- The creation part is Σ_r creationCoeff · (Lean creation c_r = op false r).
Cf Af : FieldLabel → Lin
Cf f = sumL (λ r → scalar (creationCoeff f (toℕ r)) *ᴸ op false r)
Af f = sumL (λ r → scalar (annihilationCoeff f (toℕ r)) *ᴸ op true r)

-- Matrix entry with output α and input β.
mat : Lin → State n → State n → Laurent
mat T α β = ap T (δS β) α

private
  gate-⊛ : ∀ b p q → gate b (p ⊛ q) ≈ gate b p ⊛ q
  gate-⊛ true  p q = ≈-refl {p ⊛ q}
  gate-⊛ false p q = ≈-refl {[]}


-- Lean `creation_mul_apply`, summed.
create-step : ∀ f (N : Lin) α β → mat (Cf f *ᴸ N) α β ≈
  sumA (λ r → creationCoeff f (toℕ r) ⊛ gate (occ r α) (lz (wedgeSign r α) ⊛ mat N (erase r α) β))
create-step f N α β w =
  trans (cong (λ t → coef t w) (ap-sumL (λ r → scalar (creationCoeff f (toℕ r)) *ᴸ op false r) (ap N (δS β)) α))
    (sumA-cong (λ r → ⊛-congʳ {act false r (ap N (δS β)) α}
        {gate (occ r α) (lz (wedgeSign r α) ⊛ ap N (δS β) (erase r α))}
        (creationCoeff f (toℕ r)) (act-false-apply r (ap N (δS β)) α)) w)

-- Lean `mul_annihilation_apply`, summed.
annih-step : ∀ f (N : Lin) α β → mat (N *ᴸ Af f) α β ≈
  sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ mat N α (erase r β))
annih-step f N α β =
  ≈-trans {ap N (ap (Af f) (δS β)) α}
    {ap N (λ x → sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x)) α}
    {sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ mat N α (erase r β))}
    (ap-cong N (λ x → pointwise x) α)
    (ap-sumA N (λ r → annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β)))
       (λ r x → δS (erase r β) x) α)
  where
    pointwise : ∀ x → ap (Af f) (δS β) x ≈
      sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x)
    pointwise x w = trans (cong (λ t → coef t w) (ap-sumL (λ r → scalar (annihilationCoeff f (toℕ r)) *ᴸ op true r) (δS β) x))
      (sumA-cong (λ r → ≈-trans {annihilationCoeff f (toℕ r) ⊛ act true r (δS β) x}
          {annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
          {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
          (⊛-congʳ {act true r (δS β) x} {gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
             (annihilationCoeff f (toℕ r)) (act-true-δ r β x))
          (≈-trans {annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
             {annihilationCoeff f (toℕ r) ⊛ (gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x)}
             {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
             (⊛-congʳ {gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)}
                {gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x}
                (annihilationCoeff f (toℕ r)) (gate-⊛ (occ r β) (lz (wedgeSign r β)) (δS (erase r β) x)))
             (≈-sym {(annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ δS (erase r β) x}
                {annihilationCoeff f (toℕ r) ⊛ (gate (occ r β) (lz (wedgeSign r β)) ⊛ δS (erase r β) x)}
                (⊛-assoc (annihilationCoeff f (toℕ r)) (gate (occ r β) (lz (wedgeSign r β))) (δS (erase r β) x))))) w)

------------------------------------------------------------------------
-- Monomials and the empty word

mono-eq : ∀ {e e' : ℤ} {c c' : ℤ} → e ≡ e' → c ≡ c' → monomial e c ≈ monomial e' c'
mono-eq {e} {_} {c} refl refl = ≈-refl {monomial e c}

fe0 : ∀ side → fieldExponent side 0ℤ ≡ 0ℤ
fe0 true = refl
fe0 false = refl

mono-zero : ∀ e → monomial e 0ℤ ≈ []
mono-zero e w = trans (ℤP.+-identityʳ (δ e 0ℤ w)) (δ-zero e w)
  where
    δ-zero : ∀ a w → δ a 0ℤ w ≡ 0ℤ
    δ-zero a w with a ≟ w
    ... | yes _ = refl
    ... | no  _ = refl

mono-add : ∀ e a b → monomial e a ++ monomial e b ≈ monomial e (a + b)
mono-add e a b w = trans (coef-++ (monomial e a) (monomial e b) w)
  (trans (cong₂ _+_ (ℤP.+-identityʳ (δ e a w)) (ℤP.+-identityʳ (δ e b w)))
    (trans (sym (δ-add e a b w)) (sym (ℤP.+-identityʳ _))))

-- Σ_r T^e c_r = T^e Σ_r c_r.
sumA-mono : ∀ {m} e (c : Fin m → ℤ) → sumA (λ r → monomial e (c r)) ≈ monomial e (sumFin c)
sumA-mono {zero}  e c = ≈-sym {monomial e 0ℤ} {[]} (mono-zero e)
sumA-mono {suc m} e c =
  ≈-trans {monomial e (c zero) ++ sumA (λ r → monomial e (c (suc r)))}
    {monomial e (c zero) ++ monomial e (sumFin (λ r → c (suc r)))}
    {monomial e (c zero + sumFin (λ r → c (suc r)))}
    (⊕-cong {monomial e (c zero)} {monomial e (c zero)} {sumA (λ r → monomial e (c (suc r)))}
       {monomial e (sumFin (λ r → c (suc r)))} (≈-refl {monomial e (c zero)}) (sumA-mono e (λ r → c (suc r))))
    (mono-add e (c zero) (sumFin (λ r → c (suc r))))

δS-same : ∀ {m} (x : State m) → δS x x ≈ oneL
δS-same []          = ≈-refl {oneL}
δS-same (true ∷ x)  = δS-same x
δS-same (false ∷ x) = δS-same x

δS-diff : ∀ {m} (x y : State m) → ¬ (x ≡ y) → δS x y ≈ []
δS-diff []          []          h = ⊥-elim (h refl)
δS-diff (true ∷ x)  (true ∷ y)  h = δS-diff x y (λ e → h (cong (true ∷_) e))
δS-diff (false ∷ x) (false ∷ y) h = δS-diff x y (λ e → h (cong (false ∷_) e))
δS-diff (true ∷ x)  (false ∷ y) h = ≈-refl {[]}
δS-diff (false ∷ x) (true ∷ y)  h = ≈-refl {[]}

lm0-self : ∀ (α : State n) → indicator ((0ℤ ≟ 0ℤ) ×-dec (≡-dec _≟B_ α α)) ≡ 1ℤ
lm0-self α with ≡-dec _≟B_ α α
... | yes _ = refl
... | no h  = ⊥-elim (h refl)

lm0-diff : ∀ b (α β : State n) → ¬ (α ≡ β) → listMode [] b α β ≡ 0ℤ
lm0-diff b α β h with listMode [] b α β ≟ 0ℤ
... | yes p = p
... | no  q = ⊥-elim (h (proj₂ (indicator-nonzero ((b ≟ 0ℤ) ×-dec (≡-dec _≟B_ α β)) q)))

md-self : ∀ (α : State n) → modeDegree [] α α ≡ 0ℤ
md-self α = cong half (solve 1 (λ x → x :- x :- con 0ℤ := con 0ℤ) refl (ι (energy α)))
  where open +-*-Solver

-- Lean `normal_matrix_apply` at the empty word.
fieldMatrix-nil : ∀ side (α β : State n) →
  mat 1ᴸ α β ≈ monomial (fieldExponent side (modeDegree [] α β)) (listMode [] (modeDegree [] α β) α β)
fieldMatrix-nil side α β = go (≡-dec _≟B_ α β)
  where
    T = monomial (fieldExponent side (modeDegree [] α β)) (listMode [] (modeDegree [] α β) α β)
    go : Dec (α ≡ β) → mat 1ᴸ α β ≈ T
    go (no h) = ≈-trans {δS β α} {[]} {T} (δS-diff β α (λ e → h (sym e)))
      (≈-sym {T} {[]} (≈-trans {T} {monomial (fieldExponent side (modeDegree [] α β)) 0ℤ} {[]}
         (mono-eq {(fieldExponent side (modeDegree [] α β))} {(fieldExponent side (modeDegree [] α β))} {listMode [] (modeDegree [] α β) α β} {0ℤ} refl (lm0-diff _ α β h)) (mono-zero (fieldExponent side (modeDegree [] α β)))))
    go (yes refl) = ≈-trans {δS α α} {oneL} {T} (δS-same α) (mono-eq' (md-self α))
      where
        mono-eq' : ∀ {d} → d ≡ 0ℤ → oneL ≈ monomial (fieldExponent side d) (listMode [] d α α)
        mono-eq' refl = mono-eq {0ℤ} {fieldExponent side 0ℤ} {1ℤ} {_} (sym (fe0 side)) (sym (lm0-self α))

------------------------------------------------------------------------
-- The normal product of a monochromatic block (Lean `fieldMatrix_apply`)

private module AW = Algebra laurentRing End laurentCentral
open AW using (sp)
private module FL = AW.Fields {α = FieldLabel} Cf Af

-- Lean `fieldWord side I` for the increasing list of modes.
nrm : Bool → List ℕ → Lin
nrm side l = FL.normal (map (side ,_) l)

fe-add : ∀ side a b → fieldExponent side a + fieldExponent side b ≡ fieldExponent side (a + b)
fe-add true  a b = refl
fe-add false a b = refl

⊛-zeroʳ : ∀ x → x ⊛ [] ≈ []
⊛-zeroʳ x = ≈-trans {x ⊛ []} {[] ⊛ x} {[]} (⊛-comm x []) (≈-refl {[]})

negL-mono : ∀ e c → negL (monomial e c) ≈ monomial e (-1ℤ * c)
negL-mono e c w = trans (coef-neg (monomial e c) w) (trans (cong -_ (coef-monomial e c w))
  (trans (nd e c w) (sym (coef-monomial e (-1ℤ * c) w))))
  where
    nd : ∀ e c w → - δ e c w ≡ δ e (-1ℤ * c) w
    nd e c w with e ≟ w
    ... | yes _ = sym (ℤP.-1*n≡-n c)
    ... | no  _ = refl

-- (-1)^k as a Laurent polynomial is the constant `signLength k`.
sp-lz : ∀ k → sp k ≈ lz (signLength k)
sp-lz zero    = ≈-refl {lz 1ℤ}
sp-lz (suc k) = ≈-trans {negL (sp k)} {negL (lz (signLength k))} {lz (-1ℤ * signLength k)}
  (negL-cong {sp k} {lz (signLength k)} (sp-lz k)) (negL-mono 0ℤ (signLength k))

-- One creation term: exponent bookkeeping with `modeDegree-create`.
create-term : ∀ side j r o w d d' (lm : ℤ → ℤ) → (o ≡ true → d' ≡ d - ι r + ι j) →
  creationCoeff (side , j) r ⊛ gate o (lz w ⊛ monomial (fieldExponent side d') (lm d'))
    ≈ monomial (fieldExponent side d) (guard o (ι (choose r j) * w * lm (d - ι r + ι j)))
create-term side j r false w d d' lm h =
  ≈-trans {creationCoeff (side , j) r ⊛ []} {[]} {monomial (fieldExponent side d) 0ℤ}
    (⊛-zeroʳ (creationCoeff (side , j) r)) (≈-sym {monomial (fieldExponent side d) 0ℤ} {[]} (mono-zero (fieldExponent side d)))
create-term side j r true w d d' lm h = go (h refl)
  where
    go : d' ≡ d - ι r + ι j →
      creationCoeff (side , j) r ⊛ (lz w ⊛ monomial (fieldExponent side d') (lm d'))
        ≈ monomial (fieldExponent side d) (ι (choose r j) * w * lm (d - ι r + ι j))
    go refl = ≈-trans {creationCoeff (side , j) r ⊛ (lz w ⊛ monomial (fieldExponent side (d - ι r + ι j)) (lm (d - ι r + ι j)))}
      {creationCoeff (side , j) r ⊛ monomial (0ℤ + fieldExponent side (d - ι r + ι j)) (w * lm (d - ι r + ι j))}
      {monomial (fieldExponent side d) (ι (choose r j) * w * lm (d - ι r + ι j))}
      (⊛-congʳ {lz w ⊛ monomial (fieldExponent side (d - ι r + ι j)) (lm (d - ι r + ι j))}
         {monomial (0ℤ + fieldExponent side (d - ι r + ι j)) (w * lm (d - ι r + ι j))}
         (creationCoeff (side , j) r) (monomial-mul 0ℤ (fieldExponent side (d - ι r + ι j)) w (lm (d - ι r + ι j))))
      (≈-trans {creationCoeff (side , j) r ⊛ monomial (0ℤ + fieldExponent side (d - ι r + ι j)) (w * lm (d - ι r + ι j))}
         {monomial (fieldExponent side (ι r - ι j) + (0ℤ + fieldExponent side (d - ι r + ι j))) (ι (choose r j) * (w * lm (d - ι r + ι j)))}
         {monomial (fieldExponent side d) (ι (choose r j) * w * lm (d - ι r + ι j))}
         (monomial-mul (fieldExponent side (ι r - ι j)) (0ℤ + fieldExponent side (d - ι r + ι j)) (ι (choose r j)) (w * lm (d - ι r + ι j)))
         (mono-eq {fieldExponent side (ι r - ι j) + (0ℤ + fieldExponent side (d - ι r + ι j))} {fieldExponent side d}
           {ι (choose r j) * (w * lm (d - ι r + ι j))} {ι (choose r j) * w * lm (d - ι r + ι j)}
           (ex side) (sym (ℤP.*-assoc (ι (choose r j)) w (lm (d - ι r + ι j))))))
      where
        ex : ∀ s → fieldExponent s (ι r - ι j) + (0ℤ + fieldExponent s (d - ι r + ι j)) ≡ fieldExponent s d
        ex true  = solve 3 (λ r j d → (r :- j) :+ (con 0ℤ :+ (d :- r :+ j)) := d) refl (ι r) (ι j) d
          where open +-*-Solver
        ex false = refl

-- One annihilation term, with `modeDegree-annihilate`.
annih-term : ∀ side j r o w d d' (lm : ℤ → ℤ) → (o ≡ true → d' ≡ d + ι r + 1ℤ + ι j) →
  (annihilationCoeff (side , j) r ⊛ gate o (lz w)) ⊛ monomial (fieldExponent side d') (lm d')
    ≈ monomial (fieldExponent side d) (guard o (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j)))
annih-term side j r false w d d' lm h =
  ≈-trans {(annihilationCoeff (side , j) r ⊛ []) ⊛ monomial (fieldExponent side d') (lm d')} {[]}
    {monomial (fieldExponent side d) 0ℤ}
    (≈-trans {(annihilationCoeff (side , j) r ⊛ []) ⊛ monomial (fieldExponent side d') (lm d')} {[] ⊛ monomial (fieldExponent side d') (lm d')} {[]}
       (⊛-cong {annihilationCoeff (side , j) r ⊛ []} {[]} {monomial (fieldExponent side d') (lm d')} {monomial (fieldExponent side d') (lm d')}
          (⊛-zeroʳ (annihilationCoeff (side , j) r)) (≈-refl {monomial (fieldExponent side d') (lm d')}))
       (≈-refl {[]}))
    (≈-sym {monomial (fieldExponent side d) 0ℤ} {[]} (mono-zero (fieldExponent side d)))
annih-term side j r true w d d' lm h = go (h refl)
  where
    ac = annihilationCoeff (side , j) r
    go : d' ≡ d + ι r + 1ℤ + ι j →
      (ac ⊛ lz w) ⊛ monomial (fieldExponent side d') (lm d')
        ≈ monomial (fieldExponent side d) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))
    go refl = ≈-trans
      {(ac ⊛ lz w) ⊛ monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}
      {monomial (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (negativeChoose r j * w) ⊛ monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}
      {monomial (fieldExponent side d) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))}
      (⊛-cong {ac ⊛ lz w} {monomial (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (negativeChoose r j * w)}
         {monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}
         {monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}
         (monomial-mul (fieldExponent side (- ι r - 1ℤ - ι j)) 0ℤ (negativeChoose r j) w)
         (≈-refl {monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}))
      (mono-eq' (monomial-mul (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (fieldExponent side (d + ι r + 1ℤ + ι j)) (negativeChoose r j * w) (lm (d + ι r + 1ℤ + ι j))))
      where
        ex : ∀ s → (fieldExponent s (- ι r - 1ℤ - ι j) + 0ℤ) + fieldExponent s (d + ι r + 1ℤ + ι j) ≡ fieldExponent s d
        ex true  = solve 3 (λ r j d → ((:- r :- con 1ℤ :- j) :+ con 0ℤ) :+ (d :+ r :+ con 1ℤ :+ j) := d) refl (ι r) (ι j) d
          where open +-*-Solver
        ex false = refl
        mono-eq' : monomial (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (negativeChoose r j * w) ⊛ monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))
           ≈ monomial ((fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) + fieldExponent side (d + ι r + 1ℤ + ι j)) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))
           → monomial (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (negativeChoose r j * w) ⊛ monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))
           ≈ monomial (fieldExponent side d) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))
        mono-eq' m = ≈-trans {monomial (fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) (negativeChoose r j * w) ⊛ monomial (fieldExponent side (d + ι r + 1ℤ + ι j)) (lm (d + ι r + 1ℤ + ι j))}
          {monomial ((fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) + fieldExponent side (d + ι r + 1ℤ + ι j)) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))}
          {monomial (fieldExponent side d) (negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j))} m
          (mono-eq {(fieldExponent side (- ι r - 1ℤ - ι j) + 0ℤ) + fieldExponent side (d + ι r + 1ℤ + ι j)} {fieldExponent side d}
            {negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j)} {negativeChoose r j * w * lm (d + ι r + 1ℤ + ι j)} (ex side) refl)

spCong : ∀ {a b} → a ≡ b → sp a ≈ sp b
spCong {a} refl = ≈-refl {sp a}

-- Lean `fieldMatrix_apply`: the matrix of the normal block `side, l` has a
-- single monomial entry, of exponent `fieldExponent side (modeDegree l α β)`.
fieldMatrix-apply : ∀ side l (α β : State n) →
  mat (nrm side l) α β ≈
    monomial (fieldExponent side (modeDegree l α β)) (listMode l (modeDegree l α β) α β)
fieldMatrix-apply side []      α β = fieldMatrix-nil side α β
fieldMatrix-apply side (j ∷ l) α β =
  ≈-trans {mat (Cf f *ᴸ N) α β ++ (sp (length (map (side ,_) l)) ⊛ mat (N *ᴸ Af f) α β)}
    {monomial e A ++ monomial e (signLength (length l) * S)}
    {monomial e (A + signLength (length l) * S)}
    (⊕-cong {mat (Cf f *ᴸ N) α β} {monomial e A}
       {sp (length (map (side ,_) l)) ⊛ mat (N *ᴸ Af f) α β} {monomial e (signLength (length l) * S)}
       createPart
       (≈-trans {sp (length (map (side ,_) l)) ⊛ mat (N *ᴸ Af f) α β}
          {sp (length (map (side ,_) l)) ⊛ monomial e S}
          {monomial e (signLength (length l) * S)}
          (⊛-congʳ {mat (N *ᴸ Af f) α β} {monomial e S} (sp (length (map (side ,_) l))) annihPart)
          scaled))
    (mono-add e A (signLength (length l) * S))
  where
    f = side , j
    N = nrm side l
    d = modeDegree (j ∷ l) α β
    e = fieldExponent side d
    A = sumFin (λ r → guard (occ r α)
          (ι (choose (toℕ r) j) * wedgeSign r α * listMode l (d - ι (toℕ r) + ι j) (erase r α) β))
    S = sumFin (λ r → guard (occ r β)
          (negativeChoose (toℕ r) j * wedgeSign r β * listMode l (d + ι (toℕ r) + 1ℤ + ι j) α (erase r β)))

    createPart : mat (Cf f *ᴸ N) α β ≈ monomial e A
    createPart = ≈-trans {mat (Cf f *ᴸ N) α β}
      {sumA (λ r → monomial e (guard (occ r α)
          (ι (choose (toℕ r) j) * wedgeSign r α * listMode l (d - ι (toℕ r) + ι j) (erase r α) β)))}
      {monomial e A}
      (≈-trans {mat (Cf f *ᴸ N) α β}
         {sumA (λ r → creationCoeff f (toℕ r) ⊛ gate (occ r α) (lz (wedgeSign r α) ⊛
            monomial (fieldExponent side (modeDegree l (erase r α) β)) (listMode l (modeDegree l (erase r α) β) (erase r α) β)))}
         {sumA (λ r → monomial e (guard (occ r α)
          (ι (choose (toℕ r) j) * wedgeSign r α * listMode l (d - ι (toℕ r) + ι j) (erase r α) β)))}
         (≈-trans {mat (Cf f *ᴸ N) α β}
            {sumA (λ r → creationCoeff f (toℕ r) ⊛ gate (occ r α) (lz (wedgeSign r α) ⊛ mat N (erase r α) β))}
            {sumA (λ r → creationCoeff f (toℕ r) ⊛ gate (occ r α) (lz (wedgeSign r α) ⊛
              monomial (fieldExponent side (modeDegree l (erase r α) β)) (listMode l (modeDegree l (erase r α) β) (erase r α) β)))}
            (create-step f N α β)
            (sumA-cong (λ r → ⊛-congʳ {gate (occ r α) (lz (wedgeSign r α) ⊛ mat N (erase r α) β)}
               {gate (occ r α) (lz (wedgeSign r α) ⊛ monomial (fieldExponent side (modeDegree l (erase r α) β)) (listMode l (modeDegree l (erase r α) β) (erase r α) β))}
               (creationCoeff f (toℕ r))
               (gate-cong (occ r α) {lz (wedgeSign r α) ⊛ mat N (erase r α) β}
                  {lz (wedgeSign r α) ⊛ monomial (fieldExponent side (modeDegree l (erase r α) β)) (listMode l (modeDegree l (erase r α) β) (erase r α) β)}
                  (⊛-congʳ {mat N (erase r α) β} {monomial (fieldExponent side (modeDegree l (erase r α) β)) (listMode l (modeDegree l (erase r α) β) (erase r α) β)}
                     (lz (wedgeSign r α)) (fieldMatrix-apply side l (erase r α) β))))))
         (sumA-cong (λ r → create-term side j (toℕ r) (occ r α) (wedgeSign r α) d
            (modeDegree l (erase r α) β) (λ x → listMode l x (erase r α) β)
            (λ o → modeDegree-create l j α β r o))))
      (sumA-mono e (λ r → guard (occ r α)
          (ι (choose (toℕ r) j) * wedgeSign r α * listMode l (d - ι (toℕ r) + ι j) (erase r α) β)))

    annihPart : mat (N *ᴸ Af f) α β ≈ monomial e S
    annihPart = ≈-trans {mat (N *ᴸ Af f) α β}
      {sumA (λ r → monomial e (guard (occ r β)
          (negativeChoose (toℕ r) j * wedgeSign r β * listMode l (d + ι (toℕ r) + 1ℤ + ι j) α (erase r β))))}
      {monomial e S}
      (≈-trans {mat (N *ᴸ Af f) α β}
         {sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛
            monomial (fieldExponent side (modeDegree l α (erase r β))) (listMode l (modeDegree l α (erase r β)) α (erase r β)))}
         {sumA (λ r → monomial e (guard (occ r β)
          (negativeChoose (toℕ r) j * wedgeSign r β * listMode l (d + ι (toℕ r) + 1ℤ + ι j) α (erase r β))))}
         (≈-trans {mat (N *ᴸ Af f) α β}
            {sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛ mat N α (erase r β))}
            {sumA (λ r → (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β))) ⊛
              monomial (fieldExponent side (modeDegree l α (erase r β))) (listMode l (modeDegree l α (erase r β)) α (erase r β)))}
            (annih-step f N α β)
            (sumA-cong (λ r → ⊛-congʳ {mat N α (erase r β)}
               {monomial (fieldExponent side (modeDegree l α (erase r β))) (listMode l (modeDegree l α (erase r β)) α (erase r β))}
               (annihilationCoeff f (toℕ r) ⊛ gate (occ r β) (lz (wedgeSign r β)))
               (fieldMatrix-apply side l α (erase r β)))))
         (sumA-cong (λ r → annih-term side j (toℕ r) (occ r β) (wedgeSign r β) d
            (modeDegree l α (erase r β)) (λ x → listMode l x α (erase r β))
            (λ o → modeDegree-annihilate l j α β r o))))
      (sumA-mono e (λ r → guard (occ r β)
          (negativeChoose (toℕ r) j * wedgeSign r β * listMode l (d + ι (toℕ r) + 1ℤ + ι j) α (erase r β))))

    scaled : sp (length (map (side ,_) l)) ⊛ monomial e S ≈ monomial e (signLength (length l) * S)
    scaled = ≈-trans {sp (length (map (side ,_) l)) ⊛ monomial e S}
      {lz (signLength (length l)) ⊛ monomial e S}
      {monomial e (signLength (length l) * S)}
      (⊛-cong {sp (length (map (side ,_) l))} {lz (signLength (length l))} {monomial e S} {monomial e S}
         (≈-trans {sp (length (map (side ,_) l))} {sp (length l)} {lz (signLength (length l))}
            (spCong {length (map (side ,_) l)} {length l} (length-map (side ,_) l)) (sp-lz (length l)))
         (≈-refl {monomial e S}))
      (≈-trans {lz (signLength (length l)) ⊛ monomial e S}
         {monomial (0ℤ + e) (signLength (length l) * S)}
         {monomial e (signLength (length l) * S)}
         (monomial-mul 0ℤ e (signLength (length l)) S)
         (mono-eq {0ℤ + e} {e} {signLength (length l) * S} {signLength (length l) * S} (ℤP.+-identityˡ e) refl))

------------------------------------------------------------------------
-- Lean `coeff_field_pair`

private
  mono-coef : ∀ e c w → coef (monomial e c) w ≡ CP.mono e c w
  mono-coef e c w = trans (coef-monomial e c w) (go e c w)
    where
      go : ∀ e c w → δ e c w ≡ CP.mono e c w
      go e c w with e ≟ w
      ... | yes _ = refl
      ... | no  _ = refl

  cancel2 : ∀ x → (+ 2) * x ≡ 0ℤ → x ≡ 0ℤ
  cancel2 x h = ℤP.*-cancelˡ-≡ (+ 2) x 0ℤ (trans h (sym (ℤP.*-zeroʳ (+ 2))))

-- One block uses the constant field (side false), the other the Laurent
-- variable (side true). Equal total energy shift (`hw`) and 2L+2 = E i + E j
-- (`hL`) fix the first exponent once the second is prescribed.
coeff-field-pair : ∀ (i j α β γ δ' : State n) (L : ℕ) (w : ℤ) →
  ι (energy α) - ι (energy β) + (ι (energy γ) - ι (energy δ')) ≡ 0ℤ →
  (+ 2) * ι L + (+ 2) ≡ ι (energy i) + ι (energy j) →
  coef (mat (nrm false (modesFrom 0 i)) α β ⊛ mat (nrm true (modesFrom 0 j)) γ δ') w
    ≡ blockMode i (-1ℤ - ι L - w) α β * blockMode j w γ δ'
coeff-field-pair i j α β γ δ' L w hw hL =
  trans (⊛-cong {mat (nrm false (modesFrom 0 i)) α β} {monomial 0ℤ bi} {mat (nrm true (modesFrom 0 j)) γ δ'} {monomial dj bj}
           (fieldMatrix-apply false (modesFrom 0 i) α β) (fieldMatrix-apply true (modesFrom 0 j) γ δ') w)
  (trans (monomial-mul 0ℤ dj bi bj w)
  (trans (mono-coef (0ℤ + dj) (bi * bj) w)
  (trans (cong (λ t → CP.mono t (bi * bj) w) (ℤP.+-identityˡ dj))
  (CP.coeff-pair (λ b → blockMode i b α β) (λ b → blockMode j b γ δ') di dj (-1ℤ - ι L) w
     (λ b hb → modeDegree-of-listMode (modesFrom 0 i) b α β hb)
     (λ b hb → modeDegree-of-listMode (modesFrom 0 j) b γ δ' hb)
     hs))))
  where
    di = modeDegree (modesFrom 0 i) α β
    dj = modeDegree (modesFrom 0 j) γ δ'
    bi = listMode (modesFrom 0 i) di α β
    bj = listMode (modesFrom 0 j) dj γ δ'
    hs : bi ≢ 0ℤ → bj ≢ 0ℤ → di + dj ≡ -1ℤ - ι L
    hs h1 h2 = ℤP.m-n≡0⇒m≡n (di + dj) (-1ℤ - ι L) (cancel2 _ (trans (solve 9
        (λ a b c d' di dj ei ej L → con (+ 2) :* ((di :+ dj) :- (:- con 1ℤ :- L)) :=
          (((a :- b) :+ (c :- d')) :- (a :- (b :+ con (+ 2) :* di :+ ei)) :- (c :- (d' :+ con (+ 2) :* dj :+ ej)))
            :+ ((con (+ 2) :* L :+ con (+ 2)) :- (ei :+ ej)))
        refl (ι (energy α)) (ι (energy β)) (ι (energy γ)) (ι (energy δ')) di dj (ι (energy i)) (ι (energy j)) (ι L))
      (four _ _ _ _ hw (ℤP.m≡n⇒m-n≡0 (blockMode-shift i di α β h1))
         (ℤP.m≡n⇒m-n≡0 (blockMode-shift j dj γ δ' h2)) (ℤP.m≡n⇒m-n≡0 hL))))
      where
        open +-*-Solver
        four : ∀ p q r s → p ≡ 0ℤ → q ≡ 0ℤ → r ≡ 0ℤ → s ≡ 0ℤ → p - q - r + s ≡ 0ℤ
        four _ _ _ _ refl refl refl refl = refl
