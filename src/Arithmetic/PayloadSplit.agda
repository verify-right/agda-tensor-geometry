{-# OPTIONS --safe --without-K #-}
-- Dependent concatenation and splitting of payloads (followup §1.1, step 3):  B^{w₁+…+w_k} ≃ B^{w₁} × … × B^{w_k}.
-- `Payload ws` is the product of the slices of widths ws; `join` concatenates them and `split` cuts a long vector back.
-- They are mutually inverse (`split-join`, `join-split`), so the width-bucket expansion matches the product of the base
-- branches entry by entry.
module Arithmetic.PayloadSplit where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop)
open import Data.Vec.Properties using (take++drop≡id)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

total : List ℕ → ℕ
total [] = 0
total (w ∷ ws) = w + total ws

Payload : Set → List ℕ → Set
Payload B [] = ⊤
Payload B (w ∷ ws) = Vec B w × Payload B ws

join : ∀ {B} ws → Payload B ws → Vec B (total ws)
join [] tt = []
join (w ∷ ws) (v , p) = v ++ join ws p

split : ∀ {B} ws → Vec B (total ws) → Payload B ws
split [] [] = tt
split (w ∷ ws) x = take w x , split ws (drop w x)

take-++ : ∀ {B : Set} {n} m (v : Vec B m) (u : Vec B n) → take m (v ++ u) ≡ v
take-++ zero [] u = refl
take-++ (suc m) (x ∷ v) u = cong (x ∷_) (take-++ m v u)

drop-++ : ∀ {B : Set} {n} m (v : Vec B m) (u : Vec B n) → drop m (v ++ u) ≡ u
drop-++ zero [] u = refl
drop-++ (suc m) (x ∷ v) u = drop-++ m v u

split-join : ∀ {B} ws (p : Payload B ws) → split ws (join ws p) ≡ p
split-join [] tt = refl
split-join (w ∷ ws) (v , p) = cong₂ _,_ (take-++ w v (join ws p))
  (trans (cong (split ws) (drop-++ w v (join ws p))) (split-join ws p))

join-split : ∀ {B} ws (x : Vec B (total ws)) → join ws (split ws x) ≡ x
join-split [] [] = refl
join-split (w ∷ ws) x = trans (cong (take w x ++_) (join-split ws (drop w x))) (take++drop≡id w x)
