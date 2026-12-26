{-# OPTIONS --safe --without-K #-}

-- Moving one leg multiplies the rank bound by its dimension. For two
-- arbitrary cuts it suffices to move each differing leg once.
module Arithmetic.TensorFlatteningSeparating where

open import Arithmetic.TensorFlattening using (QS; Sel; rk)
open import Arithmetic.TensorFlatteningMove using (rk-move-front)
open import Arithmetic.TensorFlatteningMove public using (Bounds)
open import Arithmetic.TensorFlatteningRegroup using (Reg; idʳ; prep; swap; _then_; pull; push; rk-push)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)
open import Tensor.Finite QS using (Tensor)
open import Tensor.Index using (Shape)

bounds-sym : ∀ {b r s} → Bounds b r s → Bounds b s r
bounds-sym (f , g) = g , f

bounds-compose : ∀ {a b r s t} → Bounds a r s → Bounds b s t → Bounds (a * b) r t
bounds-compose {a} {b} {r} {s} {t} (sr , rs) (ts , st) =
  N.≤-trans ts (N.≤-trans (N.*-mono-≤ (N.≤-refl {b}) sr)
    (N.≤-reflexive (trans (sym (N.*-assoc b a r)) (cong (_* r) (N.*-comm b a))))) ,
  N.≤-trans rs (N.≤-trans (N.*-mono-≤ (N.≤-refl {a}) st)
    (N.≤-reflexive (sym (N.*-assoc a b t))))

-- A column leg moves to the row side, under an arbitrary common prefix.
data Move (b : ℕ) : ∀ {ds} → Sel ds → Sel ds → Set where
  front : ∀ {ds} (cs : Sel ds) → Move b {b ∷ ds} (false , cs) (true , cs)
  under : ∀ {ds} {xs ys : Sel ds} d c → Move b xs ys → Move b {d ∷ ds} (c , xs) (c , ys)

private
  Fronted : ∀ b {ds} → Sel ds → Sel ds → Set
  Fronted b {ds} xs ys = ∃ λ es → ∃ λ (π : Reg ds (b ∷ es)) → ∃ λ cs →
    pull π (false , cs) ≡ xs × pull π (true , cs) ≡ ys

  bring : ∀ {b ds} {xs ys : Sel ds} → Move b xs ys → Fronted b xs ys
  bring (front cs) = _ , idʳ , cs , refl , refl
  bring {b} (under d c m) with bring m
  ... | es , π , cs , x , y = d ∷ es , (prep d π then swap d b idʳ) , (c , cs) ,
    cong (c ,_) x , cong (c ,_) y

rk-move : ∀ {b ds} {xs ys : Sel ds} → Move b xs ys → (T : Tensor ds) →
  Bounds b (rk xs T) (rk ys T)
rk-move {b} m T with bring m
... | es , π , cs , refl , refl =
  subst₂ (Bounds b) (rk-push π (false , cs) T) (rk-push π (true , cs) T)
    (rk-move-front b cs (push π T))

crossed : ∀ ds → Sel ds → Sel ds → ℕ
crossed [] tt tt = 1
crossed (d ∷ ds) (true , xs) (true , ys) = crossed ds xs ys
crossed (d ∷ ds) (false , xs) (false , ys) = crossed ds xs ys
crossed (d ∷ ds) (true , xs) (false , ys) = d * crossed ds xs ys
crossed (d ∷ ds) (false , xs) (true , ys) = d * crossed ds xs ys

private
  Local : ∀ ds → (Sel ds → ℕ) → Set
  Local ds f = ∀ {b} {xs ys : Sel ds} → Move b xs ys → Bounds b (f xs) (f ys)

  walk : ∀ ds (f : Sel ds → ℕ) → Local ds f → ∀ xs ys →
    Bounds (crossed ds xs ys) (f xs) (f ys)
  walk [] f h tt tt = same , same
    where same = N.≤-reflexive (sym (N.*-identityˡ (f tt)))
  walk (d ∷ ds) f h (true , xs) (true , ys) =
    walk ds (λ z → f (true , z)) (λ m → h (under d true m)) xs ys
  walk (d ∷ ds) f h (false , xs) (false , ys) =
    walk ds (λ z → f (false , z)) (λ m → h (under d false m)) xs ys
  walk (d ∷ ds) f h (false , xs) (true , ys) =
    bounds-compose {d} {crossed ds xs ys} {f (false , xs)} {f (true , xs)} {f (true , ys)}
      (h (front xs)) (walk ds (λ z → f (true , z)) (λ m → h (under d true m)) xs ys)
  walk (d ∷ ds) f h (true , xs) (false , ys) =
    bounds-compose {d} {crossed ds xs ys} {f (true , xs)} {f (false , xs)} {f (false , ys)}
      (bounds-sym {d} (h (front xs))) (walk ds (λ z → f (false , z)) (λ m → h (under d false m)) xs ys)

rk-cuts : ∀ {ds} (xs ys : Sel ds) (T : Tensor ds) → Bounds (crossed ds xs ys) (rk xs T) (rk ys T)
rk-cuts {ds} xs ys T = walk ds (λ cs → rk cs T) (λ m → rk-move m T) xs ys
