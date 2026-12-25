{-# OPTIONS --safe --without-K #-}
-- Coefficients of the supercommutator of two normal blocks.
--
-- Let X = mat (nrm false I *ᴸ nrm true J) α β and Y = mat (nrm true J *ᴸ nrm false I) α β
-- (`Arithmetic.FermionLaurentFields`), L : ℕ with 2L + 2 = E I + E J, and ε : ℤ.
-- For α, β of equal energy, the coefficient at s of (1 − T)^L · (X − ε Y) is
--
--   truncatedRhs I J α β ε s L
--     = Σ_{a ≤ L} multiplier L a ·
--         ( Σ_k blockMode I (−s−1−L+a) α k · blockMode J (s−a) k β
--         − ε · Σ_k blockMode J (s−a) α k · blockMode I (−s−1−L+a) k β ),
--
-- the sums running over the states k of n modes (`coeff-supercomm`).
--
-- Steps: a linear map decomposes along the basis, ap T f x ≈ Σ_k f k · ap T (δS k) x
-- (`ap-decomp`), so mat (A *ᴸ B) α β ≈ Σ_k mat A α k · mat B k β (`mat-product`);
-- each term is `coeff-field-pair`; the clearing factor is `powL`, whose coefficients
-- are `iterate Δ` (`coef-powL`) and so the binomial sum `iterate-Δ-sum`.
--
-- Source: Lean `Fermion.coeff_supercomm` (private, FermionExtract.lean) and
-- `Fermion.truncatedRhs` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionExtract.lean
-- Differences from the Lean: the order L and the sign ε are parameters, with the hypothesis
-- 2L+2 = E I + E J in place of L = `order (weight i) (weight j)`; the Lean sign
-- (−1)^(|i||j|) is the instance ε = (−1)^(|i||j|); states have n modes, so the cutoff is
-- the fixed n; `weight α = weight β` is `ι (energy α) ≡ ι (energy β)`.
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
module Arithmetic.FermionCoeffSupercomm (n : ℕ) where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ; _*_; -_; _-_; _+_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (_∷_; []; _++_)
open import Data.Product.Base using (_,_)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Laurent
open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Algebra.WordSum using (IsWordSum; hom; module PairLaws)
open import Arithmetic.FermionBasis using (State)
open import Algebra.LinearEndomorphism laurentRing (State n)
open import Arithmetic.FermionLaurentActions using (δS; lz; coef-lz)
open import Arithmetic.FermionLaurentFields n using (mat; nrm; coeff-field-pair; ⊛-zeroʳ)
open import Arithmetic.FermionEnergy using (energy)
open import Arithmetic.FermionModes using (ι; modesFrom; blockMode)
open import Arithmetic.FermionKernel using (Δ)
open import Arithmetic.FermionClear using (multiplier; iterate-Δ-sum)
open import Polynomial.BoundedSum ℤP.+-*-commutativeRing using (sumN; sumN-cong)

------------------------------------------------------------------------
-- Sums over states

sumSL : ∀ {m} → (State m → Laurent) → Laurent
sumSL {zero}  F = F []
sumSL {suc m} F = sumSL (λ x → F (true ∷ x)) ++ sumSL (λ x → F (false ∷ x))

sumS : ∀ {m} → (State m → ℤ) → ℤ
sumS {zero}  F = F []
sumS {suc m} F = sumS (λ x → F (true ∷ x)) + sumS (λ x → F (false ∷ x))

-- The laws of `sumSL` and `sumS`, from `Algebra.WordSum` with the letters true and false.
private
  module LR = CommutativeRing laurentRing
  module ℤ+ = CommutativeMonoid ℤP.+-0-commutativeMonoid

  sumSL-isWordSum : IsWordSum LR.setoid [] _∷_ (λ _ f → f true ++ f false) (λ m → sumSL {m})
  sumSL-isWordSum = record { at-nil = λ f w → refl ; at-cons = λ _ f w → refl }

  sumS-isWordSum : IsWordSum ℤ+.setoid [] _∷_ (λ _ f → f true + f false) (λ m → sumS {m})
  sumS-isWordSum = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

  module SumSL = PairLaws LR.+-commutativeMonoid (λ _ → true) (λ _ → false) sumSL-isWordSum
  module SumS = PairLaws ℤP.+-0-commutativeMonoid (λ _ → true) (λ _ → false) sumS-isWordSum

sumS-cong : ∀ {m} {F G : State m → ℤ} → (∀ k → F k ≡ G k) → sumS F ≡ sumS G
sumS-cong {m} = SumS.cong m

coef-sumSL : ∀ {m} (F : State m → Laurent) w → coef (sumSL F) w ≡ sumS (λ k → coef (F k) w)
coef-sumSL {m} F w = hom LR.setoid ℤ+.setoid sumSL-isWordSum sumS-isWordSum (λ _ h → cong₂ _+_ (h true) (h false))
  (λ x → coef x w) (λ e → e w) (λ _ f → coef-++ (f true) (f false) w) m F

sumSL-cong : ∀ {m} {F G : State m → Laurent} → (∀ k → F k ≈ G k) → sumSL F ≈ sumSL G
sumSL-cong {m} {F} {G} = SumSL.cong m {F} {G}

sumS-zero : ∀ {m} {F : State m → ℤ} → (∀ k → F k ≡ 0ℤ) → sumS F ≡ 0ℤ
sumS-zero {m} = SumS.vanishes m

-- The indicator functions δS k reproduce any function: Σ_k f k · δS k x ≈ f x.
δS-sum : ∀ {m} (f : State m → Laurent) (x : State m) → sumSL (λ k → f k ⊛ δS k x) ≈ f x
δS-sum {zero}  f []          w = trans (⊛-comm (f []) oneL w) (⊛-identityˡ (f []) w)
δS-sum {suc m} f (true ∷ x)  w =
  trans (coef-++ (sumSL (λ k → f (true ∷ k) ⊛ δS k x)) (sumSL (λ k → f (false ∷ k) ⊛ [])) w)
  (trans (cong₂ _+_ (δS-sum (λ k → f (true ∷ k)) x w)
                    (trans (coef-sumSL (λ k → f (false ∷ k) ⊛ []) w) (sumS-zero (λ k → ⊛-zeroʳ (f (false ∷ k)) w))))
         (ℤP.+-identityʳ _))
δS-sum {suc m} f (false ∷ x) w =
  trans (coef-++ (sumSL (λ k → f (true ∷ k) ⊛ [])) (sumSL (λ k → f (false ∷ k) ⊛ δS k x)) w)
  (trans (cong₂ _+_ (trans (coef-sumSL (λ k → f (true ∷ k) ⊛ []) w) (sumS-zero (λ k → ⊛-zeroʳ (f (true ∷ k)) w)))
                    (δS-sum (λ k → f (false ∷ k)) x w))
         (ℤP.+-identityˡ _))

------------------------------------------------------------------------
-- Linear maps decompose along the basis

ap-sumSL : ∀ {m} (T : Lin) (c : State m → Laurent) (h : State m → State n → Laurent) α →
  ap T (λ x → sumSL (λ k → c k ⊛ h k x)) α ≈ sumSL (λ k → c k ⊛ ap T (h k) α)
ap-sumSL {m} T c h α =
  ≈-trans {ap T (λ x → sumSL (λ k → c k ⊛ h k x)) α} {sumSL (λ k → ap T (λ x → c k ⊛ h k x) α)}
    {sumSL (λ k → c k ⊛ ap T (h k) α)}
    (SumSL.exchange (λ F → ap T F α) (λ e → ap-cong T e α) (λ _ F → ap-+ T (F true) (F false) α)
       m (λ k x → c k ⊛ h k x))
    (sumSL-cong {m} {λ k → ap T (λ x → c k ⊛ h k x) α} {λ k → c k ⊛ ap T (h k) α} (λ k → ap-• T (c k) (h k) α))

-- ap T f x = Σ_k f k · ap T (δS k) x.
ap-decomp : ∀ (T : Lin) (f : State n → Laurent) x → ap T f x ≈ sumSL (λ k → f k ⊛ ap T (δS k) x)
ap-decomp T f x =
  ≈-trans {ap T f x} {ap T (λ y → sumSL (λ k → f k ⊛ δS k y)) x} {sumSL (λ k → f k ⊛ ap T (δS k) x)}
    (≈-sym {ap T (λ y → sumSL (λ k → f k ⊛ δS k y)) x} {ap T f x}
       (ap-cong T {λ y → sumSL (λ k → f k ⊛ δS k y)} {f} (λ y → δS-sum f y) x))
    (ap-sumSL T f δS x)

-- Matrix product: (A B)_{α β} = Σ_k A_{α k} B_{k β}.
mat-product : ∀ (A B : Lin) (α β : State n) → mat (A *ᴸ B) α β ≈ sumSL (λ k → mat A α k ⊛ mat B k β)
mat-product A B α β =
  ≈-trans {ap A (ap B (δS β)) α} {sumSL (λ k → ap B (δS β) k ⊛ ap A (δS k) α)} {sumSL (λ k → mat A α k ⊛ mat B k β)}
    (ap-decomp A (ap B (δS β)) α)
    (sumSL-cong {n} {λ k → ap B (δS β) k ⊛ ap A (δS k) α} {λ k → mat A α k ⊛ mat B k β}
       (λ k → ⊛-comm (ap B (δS β) k) (ap A (δS k) α)))

coef-mat-product : ∀ (A B : Lin) (α β : State n) w →
  coef (mat (A *ᴸ B) α β) w ≡ sumS (λ k → coef (mat A α k ⊛ mat B k β) w)
coef-mat-product A B α β w = trans (mat-product A B α β w) (coef-sumSL (λ k → mat A α k ⊛ mat B k β) w)

------------------------------------------------------------------------
-- Clearing: multiplication by (1 − T)^L

clr : Laurent
clr = oneL ++ negL (monomial 1ℤ 1ℤ)

powL : ℕ → Laurent
powL zero    = oneL
powL (suc L) = powL L ⊛ clr

-- (1 − T) g has coefficients Δ (coef g).
coef-clr : ∀ g w → coef (clr ⊛ g) w ≡ Δ (coef g) w
coef-clr g w = trans (coef-++ (mulTerm (0ℤ , 1ℤ) g) (mulTerm (1ℤ , -1ℤ) g ++ []) w)
  (trans (cong₂ _+_ (coef-mulTerm 0ℤ 1ℤ g w) (trans (coef-++ (mulTerm (1ℤ , -1ℤ) g) [] w)
      (trans (ℤP.+-identityʳ _) (coef-mulTerm 1ℤ -1ℤ g w))))
    (trans (cong₂ (λ u v → 1ℤ * coef g u + -1ℤ * coef g v) (ℤP.+-identityʳ w) refl)
      (solve 2 (λ x y → con 1ℤ :* x :+ con -1ℤ :* y := x :- y) refl (coef g w) (coef g (w - 1ℤ)))))
  where open +-*-Solver

-- Lean `coeff_clear_pow`: the coefficients of (1 − T)^L g are `iterate Δ`.
coef-powL : ∀ L (f : ℤ → ℤ) (g : Laurent) → (∀ w → coef g w ≡ f w) → ∀ w → coef (powL L ⊛ g) w ≡ iterate Δ f L w
coef-powL zero    f g e w = trans (⊛-identityˡ g w) (e w)
coef-powL (suc L) f g e w =
  trans (⊛-assoc (powL L) clr g w) (coef-powL L (Δ f) (clr ⊛ g) (λ v → trans (coef-clr g v) (cong₂ (λ x y → x - y) (e v) (e (v - 1ℤ)))) w)

------------------------------------------------------------------------
-- The finite supercommutator entry

truncatedRhs : (i j α β : State n) (ε s : ℤ) (L : ℕ) → ℤ
truncatedRhs i j α β ε s L = sumN (suc L) (λ a → multiplier L a *
  (sumS (λ k → blockMode i (- s - 1ℤ - ι L + ι a) α k * blockMode j (s - ι a) k β)
   - ε * sumS (λ k → blockMode j (s - ι a) α k * blockMode i (- s - 1ℤ - ι L + ι a) k β)))

private
  hw1 : ∀ a b k → a ≡ b → a - k + (k - b) ≡ 0ℤ
  hw1 a b k refl = solve 2 (λ a k → a :- k :+ (k :- a) := con 0ℤ) refl a k
    where open +-*-Solver

  hw2 : ∀ a b k → a ≡ b → k - b + (a - k) ≡ 0ℤ
  hw2 a b k refl = solve 2 (λ a k → k :- a :+ (a :- k) := con 0ℤ) refl a k
    where open +-*-Solver

  ex : ∀ (s : ℤ) (L : ℕ) a → -1ℤ - ι L - (s - ι a) ≡ - s - 1ℤ - ι L + ι a
  ex s L a = solve 3 (λ s L a → con -1ℤ :- L :- (s :- a) := :- s :- con 1ℤ :- L :+ a) refl s (ι L) (ι a)
    where open +-*-Solver

-- The two products of the normal blocks, termwise (`coeff-field-pair`).
coef-AB : ∀ (i j α β : State n) (L : ℕ) w → ι (energy α) ≡ ι (energy β) →
  (+ 2) * ι L + (+ 2) ≡ ι (energy i) + ι (energy j) →
  coef (mat (nrm false (modesFrom 0 i) *ᴸ nrm true (modesFrom 0 j)) α β) w
    ≡ sumS (λ k → blockMode i (-1ℤ - ι L - w) α k * blockMode j w k β)
coef-AB i j α β L w eα hL = trans (coef-mat-product (nrm false (modesFrom 0 i)) (nrm true (modesFrom 0 j)) α β w)
  (sumS-cong (λ k → coeff-field-pair i j α k k β L w (hw1 _ _ (ι (energy k)) eα) hL))

coef-BA : ∀ (i j α β : State n) (L : ℕ) w → ι (energy α) ≡ ι (energy β) →
  (+ 2) * ι L + (+ 2) ≡ ι (energy i) + ι (energy j) →
  coef (mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β) w
    ≡ sumS (λ k → blockMode j w α k * blockMode i (-1ℤ - ι L - w) k β)
coef-BA i j α β L w eα hL = trans (coef-mat-product (nrm true (modesFrom 0 j)) (nrm false (modesFrom 0 i)) α β w)
  (sumS-cong (λ k → trans (⊛-comm (mat (nrm true (modesFrom 0 j)) α k) (mat (nrm false (modesFrom 0 i)) k β) w)
     (trans (coeff-field-pair i j k β α k L w (hw2 _ _ (ι (energy k)) eα) hL)
        (ℤP.*-comm (blockMode i (-1ℤ - ι L - w) k β) (blockMode j w α k)))))

-- Lean `coeff_supercomm`.
coeff-supercomm : ∀ (i j α β : State n) (L : ℕ) (ε s : ℤ) → ι (energy α) ≡ ι (energy β) →
  (+ 2) * ι L + (+ 2) ≡ ι (energy i) + ι (energy j) →
  coef (powL L ⊛ (mat (nrm false (modesFrom 0 i) *ᴸ nrm true (modesFrom 0 j)) α β
                  ++ negL (lz ε ⊛ mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β))) s
    ≡ truncatedRhs i j α β ε s L
coeff-supercomm i j α β L ε s eα hL =
  trans (coef-powL L g _ (λ w → refl) s)
  (trans (iterate-Δ-sum L g s) (sumN-cong (suc L) (λ a _ → cong (multiplier L a *_) (term a))))
  where
    g : ℤ → ℤ
    g w = coef (mat (nrm false (modesFrom 0 i) *ᴸ nrm true (modesFrom 0 j)) α β
                  ++ negL (lz ε ⊛ mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β)) w
    term : ∀ a → g (s - + a) ≡
      sumS (λ k → blockMode i (- s - 1ℤ - ι L + ι a) α k * blockMode j (s - ι a) k β)
        - ε * sumS (λ k → blockMode j (s - ι a) α k * blockMode i (- s - 1ℤ - ι L + ι a) k β)
    exA : ∀ a k → blockMode i (-1ℤ - ι L - (s - + a)) α k * blockMode j (s - + a) k β
                ≡ blockMode i (- s - 1ℤ - ι L + ι a) α k * blockMode j (s - ι a) k β
    exA a k = cong (λ b → blockMode i b α k * blockMode j (s - ι a) k β) (ex s L a)
    exB : ∀ a k → blockMode j (s - + a) α k * blockMode i (-1ℤ - ι L - (s - + a)) k β
                ≡ blockMode j (s - ι a) α k * blockMode i (- s - 1ℤ - ι L + ι a) k β
    exB a k = cong (λ b → blockMode j (s - ι a) α k * blockMode i b k β) (ex s L a)
    term a = trans (coef-++ (mat (nrm false (modesFrom 0 i) *ᴸ nrm true (modesFrom 0 j)) α β)
                            (negL (lz ε ⊛ mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β)) (s - + a))
      (cong₂ _+_ (trans (coef-AB i j α β L (s - + a) eα hL) (sumS-cong (exA a)))
        (trans (coef-neg (lz ε ⊛ mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β) (s - + a))
          (cong -_ (trans (coef-lz ε (mat (nrm true (modesFrom 0 j) *ᴸ nrm false (modesFrom 0 i)) α β) (s - + a))
             (cong (ε *_) (trans (coef-BA i j α β L (s - + a) eα hL) (sumS-cong (exB a))))))))
