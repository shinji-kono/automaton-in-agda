{-# OPTIONS --cubical-compatible --safe #-}

module mul where

open import  Relation.Binary.PropositionalEquality

data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

lemmm00 : ℕ
lemmm00 = suc (suc zero)

_+_ : ℕ → ℕ → ℕ
x + zero = x
x + (suc y) = suc (x + y)

_*_ : ℕ → ℕ → ℕ
x * zero  = zero
x * (suc y) = (x * y) + x

lemmm01 : ℕ
lemmm01 = suc (suc zero) + suc (suc zero)

+-comm : ∀ x y → (x + y) ≡ (y + x)
+-comm zero zero = refl
+-comm zero (suc y) = cong suc (+-comm zero y)
+-comm (suc x) zero = cong suc (+-comm x zero)
+-comm (suc x) (suc y) = begin
   suc (suc x + y)   ≡⟨ cong suc (+-comm (suc x) y) ⟩
   suc (y + suc x)   ≡⟨ refl  ⟩
   suc (suc (y + x)) ≡⟨ cong suc (cong suc (+-comm y x )) ⟩
   suc (suc (x + y)) ≡⟨ refl ⟩
   suc (x + suc y)   ≡⟨ cong suc (+-comm x (suc y) ) ⟩
   suc (suc y + x)  ∎ where open ≡-Reasoning

+-assoc : ∀ x y z → (x + (y + z)) ≡ ((x + y) + z)
+-assoc x y zero = refl
+-assoc x y (suc z) = cong suc (+-assoc x y z)

*-distr-r : {x y z : ℕ } → x * (y + z) ≡ (x * y) + (x * z) 
*-distr-r {x} {y} {zero} = refl
*-distr-r {x} {y} {suc z} = sym ( begin
     (x * y) + (x * suc z) ≡⟨⟩
     (x * y) + ((x * z) + x) ≡⟨ +-assoc (x * y) (x * z) _  ⟩ 
     ((x * y) + (x * z)) + x ≡⟨ cong (λ k → k + x) (sym (*-distr-r {x} {y} {z}) ) ⟩ 
     (x * (y + z)) + x ≡⟨⟩
     x * (suc (y + z)) ≡⟨⟩
     x * (y + suc z)  ∎ ) where open ≡-Reasoning

*-distr-l : {x y z : ℕ } → (x + y) * z ≡ (x * z) + (y * z) 
*-distr-l {x} {y} {zero} = refl
*-distr-l {x} {y} {suc z} = sym ( begin
     (x * (suc z)) + (y * (suc z)) ≡⟨⟩
     ((x * z) + x) + ((y * z) + y) ≡⟨ sym (+-assoc _ x ((y * z) + y)) ⟩
     (x * z) + (x + ((y * z) + y)) ≡⟨ cong (λ k → (x * z) + k) (+-assoc x (y * z) _ ) ⟩
     (x * z) + ((x + (y * z)) + y) ≡⟨ cong (λ k → (x * z) + (k + y)) (+-comm x (y * z)  ) ⟩
     (x * z) + (((y * z) + x) + y) ≡⟨ cong (λ k → (x * z) + k) (sym (+-assoc (y * z) x _ )) ⟩
     (x * z) + ((y * z) + (x + y)) ≡⟨ +-assoc (x * z) (y * z) _  ⟩
     ((x * z) + (y * z)) + (x + y) ≡⟨ cong (λ k → k + (x + y) ) (sym (*-distr-l {x} {y} {z}))  ⟩
     ((x + y) * z) + (x + y) ≡⟨⟩
     (x + y) * (suc z) ∎ ) where open ≡-Reasoning

lemma3 : (y : ℕ) → y ≡ (suc zero * y)
lemma3 zero = refl
lemma3 (suc y) = cong suc (lemma3 y) 

*-comm : ∀ x y → (x * y) ≡ (y * x)
*-comm zero zero = refl
*-comm zero (suc y) = *-comm zero y
*-comm (suc x) zero = *-comm x zero
*-comm (suc x) (suc y) = begin
        suc x * suc y ≡⟨⟩ 
        (suc x * y) + suc x ≡⟨ cong (λ k → k + suc x) (  *-distr-l {_} {suc zero} {y}) ⟩
        ((x * y) + (suc zero * y)) + suc x  ≡⟨ cong (λ k → (k + (suc zero * y)) + suc x ) ( *-comm x y) ⟩
        ((y * x) + (suc zero * y)) + suc x  ≡⟨ cong (λ k → ((y * x) + k) + suc x ) (sym ( lemma3 y)) ⟩
        ((y * x) + y) + suc x  ≡⟨ sym (+-assoc (y * x) y _) ⟩
        (y * x) + (y + suc x)  ≡⟨ cong (λ k → (y * x) + (suc k) ) (+-comm y x) ⟩
        (y * x) + (x + suc y) ≡⟨ cong (λ k →  (y * x) + (k + suc y) ) ( lemma3 x) ⟩
         (y * x) + ((suc zero * x) + suc y) ≡⟨ +-assoc (y * x) _ (suc y) ⟩
        ((y * x) + (suc zero * x)) + suc y ≡⟨ cong (λ k → k + suc y) (sym ( *-distr-l {y} {suc zero} {x})) ⟩
        (suc y * x) + suc y ≡⟨⟩
        suc y * suc x ∎ where open ≡-Reasoning

*-assoc : ∀ x y z → (x * (y * z)) ≡ ((x * y) * z)
*-assoc x y zero = refl
*-assoc x y (suc z) = begin
    x * (y * suc z) ≡⟨⟩
    x * ((y * z) + y) ≡⟨ *-distr-r {x} {y * z} {y}  ⟩
    (x * (y * z)) + (x * y)  ≡⟨ cong (λ k → k + (x * y) ) (*-assoc x y z) ⟩
    ((x * y) * z) + (x * y) ≡⟨⟩
    (x * y) * suc z ∎ where open ≡-Reasoning

*-distr-l-1 : {x y : ℕ } → (suc x) * y ≡ y + (x * y) 
*-distr-l-1 {x} {y} = begin
   (suc x) * y ≡⟨ cong (λ k → k * y) (+-comm x _ ) ⟩
   (suc zero + x) * y  ≡⟨  *-distr-l {suc zero} {x} {y} ⟩
   (suc zero * y) + (x * y) ≡⟨ cong (λ k → k + (x * y)) (sym (lemma3 _)) ⟩
   y + (x * y) ∎ where open ≡-Reasoning

*-distr-l-2 : {x y : ℕ } → (suc x) * y ≡ y + (x * y) 
*-distr-l-2 {x} {zero} = refl 
*-distr-l-2 {x} {suc y} = begin
   suc x * suc y ≡⟨⟩
   (suc x * y) + suc x ≡⟨ cong ( λ k → k + suc x) (*-distr-l-2 {x} {y}) ⟩
   (y + (x * y)) + suc x ≡⟨⟩
   (y + (x * y)) + (x + suc zero) ≡⟨ sym ( +-assoc y (x * y) _) ⟩
   y + ((x * y) + (x + suc zero)) ≡⟨ cong (λ k → y + k) ( +-assoc (x * y) x _ ) ⟩
   y + (((x * y) + x) + suc zero) ≡⟨ cong (λ k → y + k) ( +-comm _ (suc zero)) ⟩
   y + (suc zero + ((x * y) + x)) ≡⟨ +-assoc y (suc zero) _  ⟩
   (y + suc zero) + ((x * y) + x) ≡⟨⟩
   suc y + ((x * y) + x) ≡⟨⟩
   suc y + (x * suc y) ∎ where open ≡-Reasoning

_∙_ : ℕ → ℕ → ℕ
zero ∙ zero  = zero
zero ∙ (suc y) = zero
(suc x) ∙ zero = zero
(suc x) ∙ (suc y) = (x ∙ y) + suc (x + y) 

two = suc (suc zero)
five = suc (suc (suc (suc (suc zero))))

lemmm02 : two ∙ five ≡ five ∙ two
lemmm02 = refl

∙-comm : ∀ x y → (x ∙ y) ≡ (y ∙ x)
∙-comm zero zero = refl
∙-comm zero (suc y) = refl
∙-comm (suc x) zero = refl
∙-comm (suc x) (suc y) = begin
    (suc x) ∙ (suc y) ≡⟨⟩
    (x ∙ y) + suc (x + y) ≡⟨ cong₂ (λ j k → j + suc k) (∙-comm x _) (+-comm x y) ⟩
    (y ∙ x) + suc (y + x)  ≡⟨⟩
    (suc y) ∙ (suc x) ∎ where open ≡-Reasoning

∙≡* : ∀ x y → (x ∙ y) ≡ (x * y)
∙≡* zero zero = refl
∙≡* (suc x) zero = refl
∙≡* zero (suc y) = *-comm y _  
∙≡* (suc x) (suc y) = begin
    (suc x) ∙ (suc y) ≡⟨⟩
    (x ∙ y) + suc (x + y) ≡⟨ cong₂ (λ j k → j + suc k) (∙≡* x y) (+-comm x y) ⟩
    (x * y) + suc (y + x) ≡⟨⟩
    (x * y) + (y + suc x )≡⟨ +-assoc (x * y) y _ ⟩
    ((x * y) + y)  + suc x  ≡⟨ cong (λ k → (k + y) + suc x) (*-comm x _) ⟩  
    ((y * x) + y)  + suc x  ≡⟨⟩ 
    (y * suc x)  + suc x  ≡⟨ cong (λ k → k + suc x) (*-comm y _) ⟩ 
    (suc x * y)  + suc x  ≡⟨⟩ 
    suc x * suc y ∎ where open ≡-Reasoning

∙≡*' : ∀ x y → (x ∙ y) ≡ (y * x)
∙≡*' x y = trans (∙≡* x y) (*-comm x y)

∙-distrl : ∀ x y z → (x ∙ (y + z)) ≡ (x ∙ y) + (x ∙ z)
∙-distrl x y z = begin
   x ∙ (y + z) ≡⟨ ∙≡* x (y + z) ⟩
   x * (y + z) ≡⟨  *-distr-r {x} {y} {z} ⟩
   (x * y) + (x * z) ≡⟨ sym (cong₂ (λ j k → j + k) (∙≡* x y ) (∙≡* x z)) ⟩
   (x ∙ y) + (x ∙ z) ∎ where open ≡-Reasoning

data List (A : Set) : Set where
  [] : List A
  _∷_  :  A → List A → List A

len : {A : Set } → List A → ℕ  
len [] = zero
len (x ∷ xs) = suc (len xs)

_++_ : {A : Set } → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

append-len : {A : Set} → (xs ys : List A) → len (xs ++ ys) ≡ (len xs) + (len ys)
append-len [] ys = +-comm (len ys) zero
append-len (x ∷ xs) ys = begin
   len ((x ∷ xs) ++ ys) ≡⟨ cong suc (append-len xs ys) ⟩
   suc (len xs + len ys) ≡⟨ cong suc ( +-comm (len xs) _ ) ⟩
   len ys + len(x ∷ xs) ≡⟨ +-comm (len ys) _ ⟩
   (len (x ∷ xs) + len ys) ∎ where open ≡-Reasoning

_**_ : {A : Set } → List A → List A → List A
xs ** [] = []
xs ** (y ∷ ys) = (xs ** ys) ++ xs

**-len : {A : Set} → (xs ys : List A) → len (xs ** ys) ≡ (len xs) * (len ys)
**-len {A} xy [] = refl
**-len {A} xy (x ∷ ys) = begin
    len (xy ** (x ∷ ys)) ≡⟨ refl ⟩
    len ((xy ** ys) ++ xy) ≡⟨ append-len (xy ** ys) xy ⟩
    len (xy ** ys) + len xy ≡⟨ cong (λ k → k + len xy) (**-len xy ys) ⟩
    (len xy * len ys) + len xy ≡⟨⟩
    len xy * len (x ∷ ys) ∎ where open ≡-Reasoning

a =  zero ∷ ( suc zero ∷ []  )
b =  suc zero ∷ ( suc zero ∷ []  )

data ⊥ : Set where

¬ : Set → Set
¬ a = a → ⊥

⊥-elim : {A : Set} → ⊥ → A
⊥-elim {A} ()

lemm00 : ¬ ( a ++ b ≡ b ++ a )
lemm00 ()

lemm01 :  len ( a ++ b ) ≡ len ( b ++ a )
lemm01 = refl

lemm02 :  len ( a ** b ) ≡ len ( b ** a )
lemm02 = refl

lemm03 : ¬ ( a ** b ≡ b ** a )  -- we have an order on a multiplication of lists.
lemm03 ()

array-gen1 : ℕ → List ℕ
array-gen1 zero = []
array-gen1 (suc x) = x ∷ array-gen1 x

array-gen : ℕ → ℕ → List ( List ℕ )
array-gen x zero = []
array-gen x (suc y) =  array-gen1 x ∷  array-gen x y

lemm04 : ¬ ( array-gen  two five ≡ array-gen five two  )  
lemm04 ()

array-len : List ( List ℕ ) → ℕ
array-len [] = zero
array-len (x ∷ t) = len x + array-len t

--    array-len-com : (a b : ℕ) → array-len ( array-gen a b ) ≡ array-len ( array-gen b a )  
--    array-len-com zero zero = refl
--    array-len-com (suc a) zero = ?
--    array-len-com (suc a) (suc b) = ?

record _∧_ (A B : Set) : Set where
  constructor ⟪_,_⟫
  field
     proj1 : A 
     proj2 : B 

conj-gen1 : ℕ → ℕ → List ( ℕ ∧ ℕ )
conj-gen1 zero x = []
conj-gen1 (suc y) x = ⟪ x , y ⟫ ∷ conj-gen1 y x

conj-gen : ℕ → ℕ → List ( ℕ ∧ ℕ )
conj-gen zero y = []
conj-gen (suc x) y  = conj-gen1 y x ++ conj-gen x y

lem05 :  ¬ ( conj-gen two five ≡ conj-gen five two )  
lem05 ()

