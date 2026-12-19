import Target

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev AEF3Tup := ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7

def aef3Z7Inv (x : ZMod 7) : ZMod 7 :=
  match x.val with
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | _ => 0

theorem aef3Z7Inv_eq (x : ZMod 7) : aef3Z7Inv x = x⁻¹ := by
  fin_cases x <;>
  · dsimp [aef3Z7Inv]
    first
    | exact (inv_zero).symm
    | (apply eq_inv_of_mul_eq_one_left; decide)

def aef3IsNorm (a b : ZMod 7) : Bool :=
  a.val == 1 || a.val == 2 || a.val == 3 ||
    (a.val == 0 && (b.val == 1 || b.val == 2 || b.val == 3))

theorem aef3IsNorm_neg (a b : ZMod 7) (h : a ≠ 0 ∨ b ≠ 0) :
    aef3IsNorm (-a) (-b) = !aef3IsNorm a b := by
  revert a b h
  decide

-- Pure computable tuple operations
def aef3NormTup (t : AEF3Tup) : AEF3Tup :=
  if aef3IsNorm t.1 t.2.1 then t else (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2)

def aef3MulTup (x y : AEF3Tup) : AEF3Tup :=
  aef3NormTup
    (x.1 * y.1 + x.2.1 * y.2.2.1,
     x.1 * y.2.1 + x.2.1 * y.2.2.2,
     x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
     x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

def aef3InvTup (x : AEF3Tup) : AEF3Tup :=
  aef3NormTup (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

def aef3ConjTup (x g : AEF3Tup) : AEF3Tup :=
  aef3MulTup (aef3MulTup x g) (aef3InvTup x)

def aef3OneTup : AEF3Tup := (1, 0, 0, 1)

structure AEF3G7 where
  a : ZMod 7
  b : ZMod 7
  c : ZMod 7
  d : ZMod 7
  det_eq : a * d - b * c = 1
  norm : aef3IsNorm a b = true
  deriving DecidableEq

def AEF3G7.toTup (g : AEF3G7) : AEF3Tup := (g.a, g.b, g.c, g.d)

theorem AEF3G7.toTup_inj : Function.Injective AEF3G7.toTup := by
  intro x y h
  cases x; cases y
  simp only [AEF3G7.toTup, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

theorem aef3_ne_zero_of_det (a b c d : ZMod 7) (h : a * d - b * c = 1) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra h0
  push Not at h0
  rw [h0.1, h0.2] at h
  norm_num at h

def aef3MkNorm (a b c d : ZMod 7) (hdet : a * d - b * c = 1) : AEF3G7 :=
  if hn : aef3IsNorm a b = true then
    ⟨a, b, c, d, hdet, hn⟩
  else
    ⟨-a, -b, -c, -d, by linear_combination hdet, by
      have hne := aef3_ne_zero_of_det a b c d hdet
      have hneg := aef3IsNorm_neg a b hne
      cases hb : aef3IsNorm a b <;> simp_all⟩

theorem aef3MkNorm_toTup (a b c d : ZMod 7) (hdet : a * d - b * c = 1) :
    (aef3MkNorm a b c d hdet).toTup = aef3NormTup (a, b, c, d) := by
  unfold aef3MkNorm aef3NormTup AEF3G7.toTup
  split_ifs <;> rfl

theorem aef3MkNorm_neg (a b c d : ZMod 7) (hdet : a * d - b * c = 1)
    (hdet' : (-a) * (-d) - (-b) * (-c) = 1) :
    aef3MkNorm (-a) (-b) (-c) (-d) hdet' = aef3MkNorm a b c d hdet := by
  unfold aef3MkNorm
  have hne := aef3_ne_zero_of_det a b c d hdet
  have hneg := aef3IsNorm_neg a b hne
  by_cases hn : aef3IsNorm a b = true
  · have hn' : aef3IsNorm (-a) (-b) = false := by rw [hneg, hn]; rfl
    simp [hn, hn']
  · have hf : aef3IsNorm a b = false := by cases hb : aef3IsNorm a b <;> simp_all
    have hn' : aef3IsNorm (-a) (-b) = true := by rw [hneg, hf]; rfl
    simp [hn, hn']

theorem aef3MkNorm_self (g : AEF3G7) :
    aef3MkNorm g.a g.b g.c g.d g.det_eq = g := by
  unfold aef3MkNorm
  simp [g.norm]

def aef3One : AEF3G7 := ⟨1, 0, 0, 1, by decide, by decide⟩

def aef3Mul (x y : AEF3G7) : AEF3G7 :=
  aef3MkNorm
    (x.a * y.a + x.b * y.c)
    (x.a * y.b + x.b * y.d)
    (x.c * y.a + x.d * y.c)
    (x.c * y.b + x.d * y.d)
    (by
      have hx := x.det_eq
      have hy := y.det_eq
      linear_combination (y.a * y.d - y.b * y.c) * hx + hy)

def aef3Inv (x : AEF3G7) : AEF3G7 :=
  aef3MkNorm x.d (-x.b) (-x.c) x.a (by linear_combination x.det_eq)

theorem aef3MkNorm_mul_left (a b c d : ZMod 7) (hdet : a * d - b * c = 1) (y : AEF3G7) :
    aef3Mul (aef3MkNorm a b c d hdet) y =
      aef3MkNorm
        (a * y.a + b * y.c) (a * y.b + b * y.d)
        (c * y.a + d * y.c) (c * y.b + d * y.d)
        (by have hy := y.det_eq; linear_combination (y.a * y.d - y.b * y.c) * hdet + hy) := by
  unfold aef3MkNorm aef3Mul
  split_ifs with hn
  · rfl
  · have h1 : (-a) * y.a + (-b) * y.c = -(a * y.a + b * y.c) := by ring
    have h2 : (-a) * y.b + (-b) * y.d = -(a * y.b + b * y.d) := by ring
    have h3 : (-c) * y.a + (-d) * y.c = -(c * y.a + d * y.c) := by ring
    have h4 : (-c) * y.b + (-d) * y.d = -(c * y.b + d * y.d) := by ring
    simp only [h1, h2, h3, h4]
    exact aef3MkNorm_neg _ _ _ _ _ _

theorem aef3MkNorm_mul_right (x : AEF3G7) (a b c d : ZMod 7) (hdet : a * d - b * c = 1) :
    aef3Mul x (aef3MkNorm a b c d hdet) =
      aef3MkNorm
        (x.a * a + x.b * c) (x.a * b + x.b * d)
        (x.c * a + x.d * c) (x.c * b + x.d * d)
        (by have hx := x.det_eq; linear_combination (a * d - b * c) * hx + hdet) := by
  unfold aef3MkNorm aef3Mul
  split_ifs with hn
  · rfl
  · have h1 : x.a * (-a) + x.b * (-c) = -(x.a * a + x.b * c) := by ring
    have h2 : x.a * (-b) + x.b * (-d) = -(x.a * b + x.b * d) := by ring
    have h3 : x.c * (-a) + x.d * (-c) = -(x.c * a + x.d * c) := by ring
    have h4 : x.c * (-b) + x.d * (-d) = -(x.c * b + x.d * d) := by ring
    simp only [h1, h2, h3, h4]
    exact aef3MkNorm_neg _ _ _ _ _ _

instance : Group AEF3G7 where
  mul := aef3Mul
  one := aef3One
  inv := aef3Inv
  mul_assoc x y z := by
    change aef3Mul (aef3Mul x y) z = aef3Mul x (aef3Mul y z)
    calc aef3Mul (aef3Mul x y) z
        = aef3Mul (aef3MkNorm (x.a * y.a + x.b * y.c) (x.a * y.b + x.b * y.d)
            (x.c * y.a + x.d * y.c) (x.c * y.b + x.d * y.d) _) z := rfl
      _ = aef3MkNorm _ _ _ _ _ := aef3MkNorm_mul_left _ _ _ _ _ z
      _ = aef3MkNorm
            (x.a * (y.a * z.a + y.b * z.c) + x.b * (y.c * z.a + y.d * z.c))
            (x.a * (y.a * z.b + y.b * z.d) + x.b * (y.c * z.b + y.d * z.d))
            (x.c * (y.a * z.a + y.b * z.c) + x.d * (y.c * z.a + y.d * z.c))
            (x.c * (y.a * z.b + y.b * z.d) + x.d * (y.c * z.b + y.d * z.d)) _ := by
          congr 1 <;> ring
      _ = aef3Mul x (aef3MkNorm (y.a * z.a + y.b * z.c) (y.a * z.b + y.b * z.d)
            (y.c * z.a + y.d * z.c) (y.c * z.b + y.d * z.d) _) :=
          (aef3MkNorm_mul_right x _ _ _ _ _).symm
      _ = aef3Mul x (aef3Mul y z) := rfl
  one_mul x := by
    change aef3Mul aef3One x = x
    unfold aef3Mul aef3One
    simp only [one_mul, zero_mul, add_zero, zero_add]
    exact aef3MkNorm_self x
  mul_one x := by
    change aef3Mul x aef3One = x
    unfold aef3Mul aef3One
    simp only [mul_one, mul_zero, add_zero, zero_add]
    exact aef3MkNorm_self x
  inv_mul_cancel x := by
    change aef3Mul (aef3Inv x) x = aef3One
    rw [aef3Inv, aef3MkNorm_mul_left]
    have hdet := x.det_eq
    have h1 : x.d * x.a + -x.b * x.c = 1 := by linear_combination hdet
    have h2 : x.d * x.b + -x.b * x.d = 0 := by ring
    have h3 : -x.c * x.a + x.a * x.c = 0 := by ring
    have h4 : -x.c * x.b + x.a * x.d = 1 := by linear_combination hdet
    simp only [h1, h2, h3, h4]
    exact aef3MkNorm_self aef3One

theorem AEF3G7.toTup_one : (1 : AEF3G7).toTup = aef3OneTup := rfl

theorem AEF3G7.toTup_mul (x y : AEF3G7) : (x * y).toTup = aef3MulTup x.toTup y.toTup := by
  exact aef3MkNorm_toTup _ _ _ _ _

theorem AEF3G7.toTup_inv (x : AEF3G7) : x⁻¹.toTup = aef3InvTup x.toTup := by
  exact aef3MkNorm_toTup _ _ _ _ _

theorem AEF3G7.toTup_conj (x g : AEF3G7) : (x * g * x⁻¹).toTup = aef3ConjTup x.toTup g.toTup := by
  rw [AEF3G7.toTup_mul, AEF3G7.toTup_mul, AEF3G7.toTup_inv]; rfl

-- Parametrization for Fintype AEF3G7
abbrev AEF3Param := (Fin 3 × ZMod 7) ⊕ (Fin 3 × ZMod 7 × ZMod 7)

def aef3Pos3 (i : Fin 3) : ZMod 7 :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | _ => 3

def aef3Pos3Inv (i : Fin 3) : ZMod 7 :=
  match i.val with
  | 0 => 1
  | 1 => 4
  | _ => 5

theorem aef3Pos3_mul_inv (i : Fin 3) : aef3Pos3 i * aef3Pos3Inv i = 1 := by
  revert i; decide

theorem aef3Pos3_ne_zero (i : Fin 3) : aef3Pos3 i ≠ 0 := by
  revert i; decide

def aef3ParamTup : AEF3Param → AEF3Tup
  | Sum.inl (i, d) => (0, aef3Pos3 i, -(aef3Pos3Inv i), d)
  | Sum.inr (i, b, c) => (aef3Pos3 i, b, c, (1 + b * c) * aef3Pos3Inv i)

def aef3FromParam : AEF3Param → AEF3G7
  | Sum.inl (i, d) =>
      ⟨0, aef3Pos3 i, -(aef3Pos3Inv i), d,
        by have h := aef3Pos3_mul_inv i; linear_combination h,
        by revert i; decide⟩
  | Sum.inr (i, b, c) =>
      ⟨aef3Pos3 i, b, c, (1 + b * c) * aef3Pos3Inv i,
        by have h := aef3Pos3_mul_inv i; linear_combination (1 + b * c) * h,
        by revert i b; decide⟩

theorem aef3FromParam_toTup (p : AEF3Param) : (aef3FromParam p).toTup = aef3ParamTup p := by
  cases p <;> rfl

theorem aef3_norm_zero_lt (b : ZMod 7) (hn : aef3IsNorm 0 b = true) : b.val - 1 < 3 := by
  revert b hn; decide

theorem aef3_norm_nonzero_lt (a b : ZMod 7) (hn : aef3IsNorm a b = true) (ha : a ≠ 0) :
    a.val - 1 < 3 := by
  revert a b hn ha; decide

def aef3ToParam (g : AEF3G7) : AEF3Param :=
  if ha : g.a = 0 then
    Sum.inl (⟨g.b.val - 1, aef3_norm_zero_lt g.b (by simpa [ha] using g.norm)⟩, g.d)
  else
    Sum.inr (⟨g.a.val - 1, aef3_norm_nonzero_lt g.a g.b g.norm ha⟩, g.b, g.c)

theorem aef3_pos3_zero_eq (b : ZMod 7) (hn : aef3IsNorm 0 b = true) :
    aef3Pos3 ⟨b.val - 1, aef3_norm_zero_lt b hn⟩ = b := by
  revert b hn; decide

theorem aef3_pos3_zero_mul (b : ZMod 7) (hn : aef3IsNorm 0 b = true) :
    b * aef3Pos3Inv ⟨b.val - 1, aef3_norm_zero_lt b hn⟩ = 1 := by
  revert b hn; decide

theorem aef3_pos3_nz_eq (a b : ZMod 7) (hn : aef3IsNorm a b = true) (ha : a ≠ 0) :
    aef3Pos3 ⟨a.val - 1, aef3_norm_nonzero_lt a b hn ha⟩ = a := by
  revert a b hn ha; decide

theorem aef3_pos3_nz_mul (a b : ZMod 7) (hn : aef3IsNorm a b = true) (ha : a ≠ 0) :
    a * aef3Pos3Inv ⟨a.val - 1, aef3_norm_nonzero_lt a b hn ha⟩ = 1 := by
  revert a b hn ha; decide

theorem aef3Param_left_inv (g : AEF3G7) : aef3FromParam (aef3ToParam g) = g := by
  apply AEF3G7.toTup_inj
  cases g with
  | mk a b c d hdet hn =>
    unfold aef3ToParam
    by_cases ha : a = 0
    · simp only [ha, ↓reduceDIte, aef3FromParam, AEF3G7.toTup, Prod.mk.injEq, true_and, and_true]
      subst ha
      refine ⟨aef3_pos3_zero_eq b hn, ?_⟩
      have hbi := aef3_pos3_zero_mul b hn
      have hbc : -(b * c) = 1 := by linear_combination hdet
      calc -(aef3Pos3Inv ⟨b.val - 1, aef3_norm_zero_lt b hn⟩)
          = -(aef3Pos3Inv ⟨b.val - 1, aef3_norm_zero_lt b hn⟩) * 1 := (mul_one _).symm
        _ = -(aef3Pos3Inv ⟨b.val - 1, aef3_norm_zero_lt b hn⟩) * (-(b * c)) := by rw [← hbc]
        _ = (b * aef3Pos3Inv ⟨b.val - 1, aef3_norm_zero_lt b hn⟩) * c := by ring
        _ = 1 * c := by rw [hbi]
        _ = c := one_mul c
    · simp only [ha, ↓reduceDIte, aef3FromParam, AEF3G7.toTup, Prod.mk.injEq, true_and]
      refine ⟨aef3_pos3_nz_eq a b hn ha, ?_⟩
      have hai := aef3_pos3_nz_mul a b hn ha
      have had : a * d = 1 + b * c := by linear_combination hdet
      calc (1 + b * c) * aef3Pos3Inv ⟨a.val - 1, aef3_norm_nonzero_lt a b hn ha⟩
          = (a * d) * aef3Pos3Inv ⟨a.val - 1, aef3_norm_nonzero_lt a b hn ha⟩ := by rw [had]
        _ = (a * aef3Pos3Inv ⟨a.val - 1, aef3_norm_nonzero_lt a b hn ha⟩) * d := by ring
        _ = 1 * d := by rw [hai]
        _ = d := one_mul d

theorem aef3_pos3_val_sub (i : Fin 3) : (aef3Pos3 i).val - 1 = i.val := by
  revert i; decide

theorem aef3Param_right_inv (p : AEF3Param) : aef3ToParam (aef3FromParam p) = p := by
  cases p with
  | inl x =>
    rcases x with ⟨i, d⟩
    unfold aef3FromParam aef3ToParam
    simp only [↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, and_true]
    exact Fin.ext (aef3_pos3_val_sub i)
  | inr x =>
    rcases x with ⟨i, b, c⟩
    unfold aef3FromParam aef3ToParam
    have hne := aef3Pos3_ne_zero i
    simp only [hne, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
    exact Fin.ext (aef3_pos3_val_sub i)

def aef3G7Equiv : AEF3G7 ≃ AEF3Param where
  toFun := aef3ToParam
  invFun := aef3FromParam
  left_inv := aef3Param_left_inv
  right_inv := aef3Param_right_inv

instance : Fintype AEF3G7 := Fintype.ofEquiv AEF3Param aef3G7Equiv.symm

def aef3PhiTup (t : AEF3Tup) : Option (ZMod 7) → Option (ZMod 7)
  | none => if t.2.2.1 = 0 then none else some (t.1 * aef3Z7Inv t.2.2.1)
  | some x => if t.2.2.1 * x + t.2.2.2 = 0 then none
      else some ((t.1 * x + t.2.1) * aef3Z7Inv (t.2.2.1 * x + t.2.2.2))

def aef3Phi (g : AEF3G7) : Option (ZMod 7) → Option (ZMod 7) :=
  aef3PhiTup g.toTup

theorem aef3PhiTup_eq (a b c d : ZMod 7) (p : Option (ZMod 7)) :
    aef3PhiTup (a, b, c, d) p =
      match p with
      | none => if c = 0 then none else some (a * c⁻¹)
      | some x => if c * x + d = 0 then none else some ((a * x + b) * (c * x + d)⁻¹) := by
  cases p <;> simp [aef3PhiTup, aef3Z7Inv_eq]

theorem aef3PhiTup_neg (a b c d : ZMod 7) (p : Option (ZMod 7)) :
    aef3PhiTup (-a, -b, -c, -d) p = aef3PhiTup (a, b, c, d) p := by
  rw [aef3PhiTup_eq, aef3PhiTup_eq]
  cases p with
  | none =>
    dsimp only
    simp only [neg_eq_zero, inv_neg, mul_neg, neg_mul, neg_neg]
  | some x =>
    dsimp only
    have hden : (-c) * x + (-d) = -(c * x + d) := by ring
    have hnum : (-a) * x + (-b) = -(a * x + b) := by ring
    rw [hden, hnum]
    simp only [neg_eq_zero, inv_neg, mul_neg, neg_mul, neg_neg]

theorem aef3Phi_mkNorm (a b c d : ZMod 7) (hdet : a * d - b * c = 1) (p : Option (ZMod 7)) :
    aef3Phi (aef3MkNorm a b c d hdet) p = aef3PhiTup (a, b, c, d) p := by
  unfold aef3Phi aef3MkNorm
  split_ifs with hn
  · rfl
  · exact aef3PhiTup_neg a b c d p

theorem aef3Phi_one (p : Option (ZMod 7)) : aef3Phi 1 p = p := by
  cases p with
  | none => rfl
  | some x =>
    rw [aef3Phi]
    change aef3PhiTup (1, 0, 0, 1) (some x) = some x
    rw [aef3PhiTup_eq]
    simp

theorem aef3Phi_mul (x y : AEF3G7) (p : Option (ZMod 7)) :
    aef3Phi (x * y) p = aef3Phi x (aef3Phi y p) := by
  change aef3Phi (aef3Mul x y) p = aef3Phi x (aef3Phi y p)
  rw [aef3Mul, aef3Phi_mkNorm, aef3Phi, aef3Phi, AEF3G7.toTup, AEF3G7.toTup, aef3PhiTup_eq, aef3PhiTup_eq]
  have hx := x.det_eq
  have hy := y.det_eq
  cases p with
  | none =>
    dsimp only
    by_cases hyc : y.c = 0
    · have hyd : y.d ≠ 0 := by
        intro h0; rw [hyc, h0] at hy; norm_num at hy
      have hya : y.a ≠ 0 := by
        intro h0; rw [h0, hyc] at hy; norm_num at hy
      simp only [hyc, ↓reduceIte, mul_zero, add_zero, aef3PhiTup_eq]
      by_cases hxc : x.c = 0
      · simp [hxc]
      · have hmul : x.c * y.a ≠ 0 := mul_ne_zero hxc hya
        simp only [hxc, hmul, ↓reduceIte]
        congr 1
        field_simp
    · simp only [hyc, ↓reduceIte, aef3PhiTup_eq]
      have hden : x.c * (y.a * y.c⁻¹) + x.d = (x.c * y.a + x.d * y.c) * y.c⁻¹ := by
        field_simp
      have hnum : x.a * (y.a * y.c⁻¹) + x.b = (x.a * y.a + x.b * y.c) * y.c⁻¹ := by
        field_simp
      rw [hden, hnum]
      by_cases h0 : x.c * y.a + x.d * y.c = 0
      · simp [h0]
      · have h0' : (x.c * y.a + x.d * y.c) * y.c⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hyc)
        simp only [h0, h0', ↓reduceIte]
        congr 1
        field_simp
  | some t =>
    dsimp only
    by_cases hyden : y.c * t + y.d = 0
    · have hynum : y.a * t + y.b ≠ 0 := by
        intro h0
        have h1 : (y.a * t + y.b) * y.c - (y.c * t + y.d) * y.a = -(y.a * y.d - y.b * y.c) := by ring
        rw [h0, hyden, hy] at h1
        norm_num at h1
      have hcd : (x.c * y.a + x.d * y.c) * t + (x.c * y.b + x.d * y.d) = x.c * (y.a * t + y.b) := by
        linear_combination x.d * hyden
      have hab : (x.a * y.a + x.b * y.c) * t + (x.a * y.b + x.b * y.d) = x.a * (y.a * t + y.b) := by
        linear_combination x.b * hyden
      simp only [hyden, ↓reduceIte, hcd, hab, aef3PhiTup_eq]
      by_cases hxc : x.c = 0
      · simp [hxc]
      · have hmul : x.c * (y.a * t + y.b) ≠ 0 := mul_ne_zero hxc hynum
        simp only [hxc, hmul, ↓reduceIte]
        congr 1
        field_simp
    · simp only [hyden, ↓reduceIte, aef3PhiTup_eq]
      have hmul_inv : (y.c * t + y.d) * (y.c * t + y.d)⁻¹ = 1 := mul_inv_cancel₀ hyden
      have hden : x.c * ((y.a * t + y.b) * (y.c * t + y.d)⁻¹) + x.d =
          ((x.c * y.a + x.d * y.c) * t + (x.c * y.b + x.d * y.d)) * (y.c * t + y.d)⁻¹ := by
        linear_combination -x.d * hmul_inv
      have hnum : x.a * ((y.a * t + y.b) * (y.c * t + y.d)⁻¹) + x.b =
          ((x.a * y.a + x.b * y.c) * t + (x.a * y.b + x.b * y.d)) * (y.c * t + y.d)⁻¹ := by
        linear_combination -x.b * hmul_inv
      rw [hden, hnum]
      by_cases h0 : (x.c * y.a + x.d * y.c) * t + (x.c * y.b + x.d * y.d) = 0
      · simp [h0]
      · have h0' : ((x.c * y.a + x.d * y.c) * t + (x.c * y.b + x.d * y.d)) * (y.c * t + y.d)⁻¹ ≠ 0 :=
          mul_ne_zero h0 (inv_ne_zero hyden)
        simp only [h0, h0', ↓reduceIte]
        congr 1
        field_simp

def aef3H : AEF3G7 := ⟨1, 1, 0, 1, by decide, by decide⟩

def aef3IsConjH (x : AEF3G7) : Prop :=
  ∃ g : AEF3G7, g * aef3H * g⁻¹ = x

def aef3C7 (p : AEF3G7 × AEF3G7) : Prop :=
  (aef3IsConjH p.1 ∧ p.2 = p.1⁻¹) ∨
  (aef3IsConjH p.1 ∧ p.2 = p.1 * p.1) ∨
  (aef3IsConjH p.2⁻¹ ∧ p.1 = p.2 * p.2)

def aef3Arc (u v : AEF3G7 × AEF3G7) : Prop :=
  aef3C7 (v.1 * u.1⁻¹, v.2 * u.2⁻¹)

theorem aef3H_ne_one : aef3H ≠ 1 := by decide

theorem aef3Arc_irrefl (u : AEF3G7 × AEF3G7) : ¬ aef3Arc u u := by
  intro h
  simp only [aef3Arc, mul_inv_cancel, aef3C7, inv_one] at h
  rcases h with ⟨⟨g, hg⟩, _⟩ | ⟨⟨g, hg⟩, _⟩ | ⟨⟨g, hg⟩, _⟩ <;>
  · have h1 : aef3H = 1 := by
      calc aef3H = g⁻¹ * (g * aef3H * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hg]
        _ = 1 := by group
    exact aef3H_ne_one h1

theorem aef3IsConjH_conj (z x : AEF3G7) (hx : aef3IsConjH x) :
    aef3IsConjH (z * x * z⁻¹) := by
  rcases hx with ⟨g, rfl⟩
  exact ⟨z * g, by group⟩

theorem aef3C7_conj (z a b : AEF3G7) (h : aef3C7 (a, b)) :
    aef3C7 (z * a * z⁻¹, z * b * z⁻¹) := by
  rcases h with ⟨hx, hb⟩ | ⟨hx, hb⟩ | ⟨hx, ha⟩
  · dsimp only at hx hb; subst hb
    left; exact ⟨aef3IsConjH_conj z a hx, by group⟩
  · dsimp only at hx hb; subst hb
    right; left; exact ⟨aef3IsConjH_conj z a hx, by group⟩
  · dsimp only at hx ha; subst ha
    right; right
    refine ⟨?_, by group⟩
    have hinv : (z * b * z⁻¹)⁻¹ = z * b⁻¹ * z⁻¹ := by group
    rw [hinv]
    exact aef3IsConjH_conj z b⁻¹ hx

theorem aef3C7_conj_iff (z a b : AEF3G7) :
    aef3C7 (z * a * z⁻¹, z * b * z⁻¹) ↔ aef3C7 (a, b) := by
  constructor
  · intro h
    have h' := aef3C7_conj z⁻¹ _ _ h
    simpa [mul_assoc] using h'
  · exact aef3C7_conj z a b

def aef3TAct (x y z : AEF3G7) : Equiv.Perm (AEF3G7 × AEF3G7) where
  toFun p := (z⁻¹ * p.1 * x, z⁻¹ * p.2 * y)
  invFun p := (z * p.1 * x⁻¹, z * p.2 * y⁻¹)
  left_inv p := by ext <;> simp [mul_assoc]
  right_inv p := by ext <;> simp [mul_assoc]

theorem aef3TAct_isAut (x y z : AEF3G7) :
    ∀ u v, aef3Arc (aef3TAct x y z u) (aef3TAct x y z v) ↔ aef3Arc u v := by
  intro u v
  simp only [aef3Arc, aef3TAct, Equiv.coe_fn_mk]
  have h1 : z⁻¹ * v.1 * x * (z⁻¹ * u.1 * x)⁻¹ = z⁻¹ * (v.1 * u.1⁻¹) * (z⁻¹)⁻¹ := by group
  have h2 : z⁻¹ * v.2 * y * (z⁻¹ * u.2 * y)⁻¹ = z⁻¹ * (v.2 * u.2⁻¹) * (z⁻¹)⁻¹ := by group
  rw [h1, h2]
  exact aef3C7_conj_iff z⁻¹ (v.1 * u.1⁻¹) (v.2 * u.2⁻¹)

def aef3Psi : Equiv.Perm (AEF3G7 × AEF3G7) where
  toFun p := (p.2⁻¹, p.2⁻¹ * p.1)
  invFun p := (p.1⁻¹ * p.2, p.1⁻¹)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem aef3C7_psi_step (a b : AEF3G7) (h : aef3C7 (a, b)) :
    aef3C7 (b⁻¹, a * b⁻¹) := by
  rcases h with ⟨hx, hb⟩ | ⟨hx, hb⟩ | ⟨hx, ha⟩
  · dsimp only at hx hb; subst hb
    right; left; exact ⟨by simpa using hx, by group⟩
  · dsimp only at hx hb; subst hb
    right; right
    refine ⟨?_, by group⟩
    have h1 : (a * (a * a)⁻¹)⁻¹ = a := by group
    rw [h1]; exact hx
  · dsimp only at hx ha; subst ha
    left
    exact ⟨hx, by group⟩

theorem aef3C7_psi_iff (a b : AEF3G7) :
    aef3C7 (b⁻¹, a * b⁻¹) ↔ aef3C7 (a, b) := by
  constructor
  · intro h
    have h2 := aef3C7_psi_step _ _ h
    have h3 := aef3C7_psi_step _ _ h2
    have e4 : (b⁻¹ * (a * b⁻¹)⁻¹)⁻¹ = a := by group
    have e5 : (a * b⁻¹)⁻¹ * a = b := by group
    simpa [e4, e5] using h3
  · exact aef3C7_psi_step a b

theorem aef3Psi_isAut :
    ∀ u v, aef3Arc (aef3Psi u) (aef3Psi v) ↔ aef3Arc u v := by
  intro u v
  simp only [aef3Arc, aef3Psi, Equiv.coe_fn_mk]
  have h1 : v.2⁻¹ * (u.2⁻¹)⁻¹ = v.2⁻¹ * (v.2 * u.2⁻¹)⁻¹ * (v.2⁻¹)⁻¹ := by group
  have h2 : v.2⁻¹ * v.1 * (u.2⁻¹ * u.1)⁻¹ = v.2⁻¹ * ((v.1 * u.1⁻¹) * (v.2 * u.2⁻¹)⁻¹) * (v.2⁻¹)⁻¹ := by group
  rw [h1, h2, aef3C7_conj_iff]
  exact aef3C7_psi_iff (v.1 * u.1⁻¹) (v.2 * u.2⁻¹)

theorem aef3VertexTransitive :
    ∀ u v : AEF3G7 × AEF3G7, ∃ e : Equiv.Perm (AEF3G7 × AEF3G7),
      (∀ x y, aef3Arc (e x) (e y) ↔ aef3Arc x y) ∧ e u = v := by
  intro u v
  refine ⟨aef3TAct (u.1⁻¹ * v.1) (u.2⁻¹ * v.2) 1, aef3TAct_isAut _ _ _, ?_⟩
  ext <;> simp [aef3TAct]

theorem aef3Aut_comp (e₁ e₂ : Equiv.Perm (AEF3G7 × AEF3G7))
    (h₁ : ∀ x y, aef3Arc (e₁ x) (e₁ y) ↔ aef3Arc x y)
    (h₂ : ∀ x y, aef3Arc (e₂ x) (e₂ y) ↔ aef3Arc x y) :
    ∀ x y, aef3Arc ((e₁ * e₂) x) ((e₁ * e₂) y) ↔ aef3Arc x y := by
  intro x y
  exact (h₁ (e₂ x) (e₂ y)).trans (h₂ x y)

theorem aef3Aut_inv (e : Equiv.Perm (AEF3G7 × AEF3G7))
    (h : ∀ x y, aef3Arc (e x) (e y) ↔ aef3Arc x y) :
    ∀ x y, aef3Arc (e⁻¹ x) (e⁻¹ y) ↔ aef3Arc x y := by
  intro x y
  have := h (e⁻¹ x) (e⁻¹ y)
  simpa using this.symm

theorem aef3Stab_trans_C7 (p : AEF3G7 × AEF3G7) (hp : aef3C7 p) :
    ∃ e : Equiv.Perm (AEF3G7 × AEF3G7),
      (∀ x y, aef3Arc (e x) (e y) ↔ aef3Arc x y) ∧ e (1, 1) = (1, 1) ∧ e (aef3H, aef3H⁻¹) = p := by
  rcases hp with ⟨⟨g, hg⟩, h2⟩ | ⟨⟨g, hg⟩, h2⟩ | ⟨⟨g, hg⟩, h2⟩
  · refine ⟨aef3TAct g⁻¹ g⁻¹ g⁻¹, aef3TAct_isAut _ _ _, ?_, ?_⟩
    · ext <;> simp [aef3TAct]
    · ext
      · simpa [aef3TAct] using hg
      · rw [h2, ← hg]; simp [aef3TAct, mul_assoc]
  · refine ⟨aef3TAct g⁻¹ g⁻¹ g⁻¹ * aef3Psi,
      aef3Aut_comp _ _ (aef3TAct_isAut _ _ _) aef3Psi_isAut, ?_, ?_⟩
    · ext <;> simp [aef3TAct, aef3Psi]
    · ext
      · simpa [aef3TAct, aef3Psi] using hg
      · rw [h2, ← hg]; simp [aef3TAct, aef3Psi, mul_assoc]
  · refine ⟨aef3TAct g⁻¹ g⁻¹ g⁻¹ * (aef3Psi * aef3Psi),
      aef3Aut_comp _ _ (aef3TAct_isAut _ _ _) (aef3Aut_comp _ _ aef3Psi_isAut aef3Psi_isAut), ?_, ?_⟩
    · ext <;> simp [aef3TAct, aef3Psi]
    · have hp2 : p.2 = g * aef3H⁻¹ * g⁻¹ := by
        have := congrArg Inv.inv hg
        simpa [mul_assoc] using this.symm
      ext
      · rw [h2, hp2]; simp [aef3TAct, aef3Psi, mul_assoc]
      · rw [hp2]; simp [aef3TAct, aef3Psi, mul_assoc]

theorem aef3ArcTransitive :
    ∀ u v x y : AEF3G7 × AEF3G7, aef3Arc u v → aef3Arc x y →
      ∃ e : Equiv.Perm (AEF3G7 × AEF3G7),
        (∀ a b, aef3Arc (e a) (e b) ↔ aef3Arc a b) ∧ e u = x ∧ e v = y := by
  intro u v x y huv hxy
  obtain ⟨e₁, he₁, h11, h12⟩ := aef3Stab_trans_C7 (v.1 * u.1⁻¹, v.2 * u.2⁻¹) huv
  obtain ⟨e₂, he₂, h21, h22⟩ := aef3Stab_trans_C7 (y.1 * x.1⁻¹, y.2 * x.2⁻¹) hxy
  let t₁ := aef3TAct u.1⁻¹ u.2⁻¹ 1
  let t₂ := aef3TAct x.1 x.2 1
  let e := t₂ * (e₂ * (e₁⁻¹ * t₁))
  refine ⟨e, ?_, ?_, ?_⟩
  · exact aef3Aut_comp _ _ (aef3TAct_isAut _ _ _)
      (aef3Aut_comp _ _ he₂ (aef3Aut_comp _ _ (aef3Aut_inv _ he₁) (aef3TAct_isAut _ _ _)))
  · have ht₁ : t₁ u = (1, 1) := by ext <;> simp [t₁, aef3TAct]
    have he₁' : e₁⁻¹ (1, 1) = (1, 1) := by conv_lhs => rw [← h11]; exact e₁.symm_apply_apply (1, 1)
    have ht₂ : t₂ (1, 1) = x := by ext <;> simp [t₂, aef3TAct]
    simp only [e, Equiv.Perm.mul_apply, ht₁, he₁', h21, ht₂]
  · have ht₁ : t₁ v = (v.1 * u.1⁻¹, v.2 * u.2⁻¹) := by ext <;> simp [t₁, aef3TAct]
    have he₁' : e₁⁻¹ (v.1 * u.1⁻¹, v.2 * u.2⁻¹) = (aef3H, aef3H⁻¹) := by rw [← h12]; exact e₁.symm_apply_apply (aef3H, aef3H⁻¹)
    have ht₂ : t₂ (y.1 * x.1⁻¹, y.2 * x.2⁻¹) = y := by
      ext
      · change 1⁻¹ * (y.1 * x.1⁻¹) * x.1 = y.1; group
      · change 1⁻¹ * (y.2 * x.2⁻¹) * x.2 = y.2; group
    simp only [e, Equiv.Perm.mul_apply, ht₁, he₁', h22, ht₂]

-- Fast tuple-level finite checks
def aef3R0 : AEF3G7 := ⟨0, 1, 6, 0, by decide, by decide⟩
def aef3R1 : AEF3G7 := ⟨0, 1, 6, 1, by decide, by decide⟩
def aef3R2 : AEF3G7 := ⟨0, 1, 6, 2, by decide, by decide⟩
def aef3R3 : AEF3G7 := ⟨0, 1, 6, 3, by decide, by decide⟩
def aef3R4 : AEF3G7 := ⟨0, 1, 6, 5, by decide, by decide⟩
def aef3Reps : List AEF3G7 := [aef3R0, aef3R1, aef3R2, aef3R3, aef3R4]
def aef3RepsTup : List AEF3Tup := [(0, 1, 6, 0), (0, 1, 6, 1), (0, 1, 6, 2), (0, 1, 6, 3), (0, 1, 6, 5)]
def aef3Z1 : AEF3G7 := ⟨2, 2, 5, 2, by decide, by decide⟩
def aef3Z2 : AEF3G7 := ⟨2, 3, 3, 5, by decide, by decide⟩
def aef3X0 : AEF3G7 := ⟨0, 1, 6, 0, by decide, by decide⟩
def aef3Z0 : AEF3G7 := ⟨1, 0, 1, 1, by decide, by decide⟩

def aef3ExistsParam (P : AEF3Tup → Bool) : Bool :=
  (List.finRange 3).any (fun i => (List.finRange 7).any (fun d => P (aef3ParamTup (Sum.inl (i, d))))) ||
  (List.finRange 3).any (fun i => (List.finRange 7).any (fun b => (List.finRange 7).any (fun c =>
    P (aef3ParamTup (Sum.inr (i, b, c))))))

theorem aef3ExistsParam_iff (P : AEF3Tup → Bool) :
    aef3ExistsParam P = true ↔ ∃ q : AEF3Param, P (aef3ParamTup q) = true := by
  simp only [aef3ExistsParam, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro (⟨i, d, h⟩ | ⟨i, b, c, h⟩)
    · exact ⟨Sum.inl (i, d), h⟩
    · exact ⟨Sum.inr (i, b, c), h⟩
  · rintro ⟨q, h⟩
    cases q with
    | inl x => left; exact ⟨x.1, x.2, h⟩
    | inr x => right; exact ⟨x.1, x.2.1, x.2.2, h⟩

theorem aef3_conj_to_rep_inl :
    ∀ (i : Fin 3) (d : ZMod 7),
      let t := aef3ParamTup (Sum.inl (i, d))
      t ≠ aef3OneTup → aef3ExistsParam (fun q => aef3RepsTup.elem (aef3ConjTup q t)) = true := by
  decide

theorem aef3_conj_to_rep_inr :
    ∀ (i : Fin 3) (b c : ZMod 7),
      let t := aef3ParamTup (Sum.inr (i, b, c))
      t ≠ aef3OneTup → aef3ExistsParam (fun q => aef3RepsTup.elem (aef3ConjTup q t)) = true := by
  decide

theorem aef3_conj_to_rep (g : AEF3G7) (hg : g ≠ 1) :
    ∃ x : AEF3G7, x * g * x⁻¹ ∈ aef3Reps := by
  have hne : g.toTup ≠ aef3OneTup := fun h => hg (AEF3G7.toTup_inj h)
  have hpg : (aef3FromParam (aef3ToParam g)).toTup = g.toTup := by rw [aef3Param_left_inv]
  have h1 : aef3ExistsParam (fun q => aef3RepsTup.elem (aef3ConjTup q g.toTup)) = true := by
    cases hp : aef3ToParam g with
    | inl x =>
      rcases x with ⟨i, d⟩
      have hgt : g.toTup = aef3ParamTup (Sum.inl (i, d)) := by rw [← hpg, hp]; rfl
      rw [hgt] at hne ⊢
      exact aef3_conj_to_rep_inl i d hne
    | inr x =>
      rcases x with ⟨i, b, c⟩
      have hgt : g.toTup = aef3ParamTup (Sum.inr (i, b, c)) := by rw [← hpg, hp]; rfl
      rw [hgt] at hne ⊢
      exact aef3_conj_to_rep_inr i b c hne
  obtain ⟨q, hq⟩ := (aef3ExistsParam_iff _).mp h1
  refine ⟨aef3FromParam q, ?_⟩
  have hmem : (aef3FromParam q * g * (aef3FromParam q)⁻¹).toTup ∈ aef3RepsTup := by
    rw [AEF3G7.toTup_conj, aef3FromParam_toTup]
    exact List.elem_iff.mp hq
  simp only [aef3RepsTup, List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [aef3Reps, List.mem_cons, List.not_mem_nil, or_false]
  rcases hmem with h | h | h | h | h
  · left; exact AEF3G7.toTup_inj h
  · right; left; exact AEF3G7.toTup_inj h
  · right; right; left; exact AEF3G7.toTup_inj h
  · right; right; right; left; exact AEF3G7.toTup_inj h
  · right; right; right; right; exact AEF3G7.toTup_inj h

theorem aef3Z1_comm_R0 : aef3Z1 * aef3R0 = aef3R0 * aef3Z1 := by decide
theorem aef3Z2_comm_R0 : aef3Z2 * aef3R0 = aef3R0 * aef3Z2 := by decide

-- Split rep_split into tiny per-rep checks (no nested r loop, no maxRecDepth!)
def aef3SplitR0 (b : AEF3Tup) : Bool :=
  aef3MulTup (0, 1, 6, 0) b != aef3MulTup b (0, 1, 6, 0) ||
  aef3MulTup (2, 2, 5, 2) b != aef3MulTup b (2, 2, 5, 2) ||
  aef3MulTup (2, 3, 3, 5) b != aef3MulTup b (2, 3, 3, 5)

def aef3SplitRx (r b : AEF3Tup) : Bool :=
  if aef3MulTup r b != aef3MulTup b r then true
  else
    let b2 := aef3MulTup b (aef3ConjTup (0, 1, 6, 0) b)
    aef3MulTup (1, 0, 1, 1) b2 != aef3MulTup b2 (1, 0, 1, 1)

theorem aef3_z0_comm_R1 :
    aef3Z0 * (aef3R1 * (aef3X0 * aef3R1 * aef3X0⁻¹)) = (aef3R1 * (aef3X0 * aef3R1 * aef3X0⁻¹)) * aef3Z0 := by decide
theorem aef3_z0_comm_R2 :
    aef3Z0 * (aef3R2 * (aef3X0 * aef3R2 * aef3X0⁻¹)) = (aef3R2 * (aef3X0 * aef3R2 * aef3X0⁻¹)) * aef3Z0 := by decide
theorem aef3_z0_comm_R3 :
    aef3Z0 * (aef3R3 * (aef3X0 * aef3R3 * aef3X0⁻¹)) = (aef3R3 * (aef3X0 * aef3R3 * aef3X0⁻¹)) * aef3Z0 := by decide
theorem aef3_z0_comm_R4 :
    aef3Z0 * (aef3R4 * (aef3X0 * aef3R4 * aef3X0⁻¹)) = (aef3R4 * (aef3X0 * aef3R4 * aef3X0⁻¹)) * aef3Z0 := by decide

theorem aef3_split_R0_inl : ∀ (i : Fin 3) (d : ZMod 7),
    let b := aef3ParamTup (Sum.inl (i, d))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 0) → aef3SplitR0 b = true := by decide
theorem aef3_split_R0_inr : ∀ (i : Fin 3) (x y : ZMod 7),
    let b := aef3ParamTup (Sum.inr (i, x, y))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 0) → aef3SplitR0 b = true := by decide

theorem aef3_split_R1_inl : ∀ (i : Fin 3) (d : ZMod 7),
    let b := aef3ParamTup (Sum.inl (i, d))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 1) → aef3SplitRx (0, 1, 6, 1) b = true := by decide
theorem aef3_split_R1_inr : ∀ (i : Fin 3) (x y : ZMod 7),
    let b := aef3ParamTup (Sum.inr (i, x, y))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 1) → aef3SplitRx (0, 1, 6, 1) b = true := by decide

theorem aef3_split_R2_inl : ∀ (i : Fin 3) (d : ZMod 7),
    let b := aef3ParamTup (Sum.inl (i, d))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 2) → aef3SplitRx (0, 1, 6, 2) b = true := by decide
theorem aef3_split_R2_inr : ∀ (i : Fin 3) (x y : ZMod 7),
    let b := aef3ParamTup (Sum.inr (i, x, y))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 2) → aef3SplitRx (0, 1, 6, 2) b = true := by decide

theorem aef3_split_R3_inl : ∀ (i : Fin 3) (d : ZMod 7),
    let b := aef3ParamTup (Sum.inl (i, d))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 3) → aef3SplitRx (0, 1, 6, 3) b = true := by decide
theorem aef3_split_R3_inr : ∀ (i : Fin 3) (x y : ZMod 7),
    let b := aef3ParamTup (Sum.inr (i, x, y))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 3) → aef3SplitRx (0, 1, 6, 3) b = true := by decide

theorem aef3_split_R4_inl : ∀ (i : Fin 3) (d : ZMod 7),
    let b := aef3ParamTup (Sum.inl (i, d))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 5) → aef3SplitRx (0, 1, 6, 5) b = true := by decide
theorem aef3_split_R4_inr : ∀ (i : Fin 3) (x y : ZMod 7),
    let b := aef3ParamTup (Sum.inr (i, x, y))
    b ≠ aef3OneTup → b ≠ (0, 1, 6, 5) → aef3SplitRx (0, 1, 6, 5) b = true := by decide

theorem aef3_rep_split (r : AEF3G7) (hr : r ∈ aef3Reps) (b : AEF3G7) (hb1 : b ≠ 1) (hbr : b ≠ r) :
    (r * b ≠ b * r) ∨
    (r = aef3R0 ∧ (aef3Z1 * b ≠ b * aef3Z1 ∨ aef3Z2 * b ≠ b * aef3Z2)) ∨
    (aef3Z0 * (r * (aef3X0 * r * aef3X0⁻¹)) = (r * (aef3X0 * r * aef3X0⁻¹)) * aef3Z0 ∧
     aef3Z0 * (b * (aef3X0 * b * aef3X0⁻¹)) ≠ (b * (aef3X0 * b * aef3X0⁻¹)) * aef3Z0) := by
  have hb1' : b.toTup ≠ aef3OneTup := fun h => hb1 (AEF3G7.toTup_inj h)
  have hbr' : b.toTup ≠ r.toTup := fun h => hbr (AEF3G7.toTup_inj h)
  have hpb : (aef3FromParam (aef3ToParam b)).toTup = b.toTup := by rw [aef3Param_left_inv]
  have ofRx : ∀ (rx : AEF3G7),
      aef3Z0 * (rx * (aef3X0 * rx * aef3X0⁻¹)) = (rx * (aef3X0 * rx * aef3X0⁻¹)) * aef3Z0 →
      aef3SplitRx rx.toTup b.toTup = true →
      (rx * b ≠ b * rx) ∨
      (aef3Z0 * (rx * (aef3X0 * rx * aef3X0⁻¹)) = (rx * (aef3X0 * rx * aef3X0⁻¹)) * aef3Z0 ∧
       aef3Z0 * (b * (aef3X0 * b * aef3X0⁻¹)) ≠ (b * (aef3X0 * b * aef3X0⁻¹)) * aef3Z0) := by
    intro rx hcomm hsp
    unfold aef3SplitRx at hsp
    by_cases hc : aef3MulTup rx.toTup b.toTup != aef3MulTup b.toTup rx.toTup
    · left
      have hne := bne_iff_ne.mp hc
      intro heq; apply hne
      simpa [AEF3G7.toTup_mul] using congrArg AEF3G7.toTup heq
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hsp
      right; refine ⟨hcomm, fun heq => hsp ?_⟩
      have h := congrArg AEF3G7.toTup heq
      rw [AEF3G7.toTup_mul, AEF3G7.toTup_mul, AEF3G7.toTup_conj, AEF3G7.toTup_mul, AEF3G7.toTup_mul, AEF3G7.toTup_conj] at h
      exact h
  simp only [aef3Reps, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hsp : aef3SplitR0 b.toTup = true := by
      cases hp : aef3ToParam b with
      | inl x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inl (x.1, x.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R0_inl x.1 x.2 hb1' hbr'
      | inr x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inr (x.1, x.2.1, x.2.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R0_inr x.1 x.2.1 x.2.2 hb1' hbr'
    simp only [aef3SplitR0, Bool.or_eq_true, bne_iff_ne] at hsp
    rcases hsp with (h1 | h2) | h3
    · left; intro heq; apply h1
      have h := congrArg AEF3G7.toTup heq; rw [AEF3G7.toTup_mul, AEF3G7.toTup_mul] at h; exact h
    · right; left; refine ⟨rfl, Or.inl fun heq => h2 ?_⟩
      have h := congrArg AEF3G7.toTup heq; rw [AEF3G7.toTup_mul, AEF3G7.toTup_mul] at h; exact h
    · right; left; refine ⟨rfl, Or.inr fun heq => h3 ?_⟩
      have h := congrArg AEF3G7.toTup heq; rw [AEF3G7.toTup_mul, AEF3G7.toTup_mul] at h; exact h
  · have hsp : aef3SplitRx aef3R1.toTup b.toTup = true := by
      cases hp : aef3ToParam b with
      | inl x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inl (x.1, x.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R1_inl x.1 x.2 hb1' hbr'
      | inr x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inr (x.1, x.2.1, x.2.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R1_inr x.1 x.2.1 x.2.2 hb1' hbr'
    rcases ofRx aef3R1 aef3_z0_comm_R1 hsp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · have hsp : aef3SplitRx aef3R2.toTup b.toTup = true := by
      cases hp : aef3ToParam b with
      | inl x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inl (x.1, x.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R2_inl x.1 x.2 hb1' hbr'
      | inr x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inr (x.1, x.2.1, x.2.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R2_inr x.1 x.2.1 x.2.2 hb1' hbr'
    rcases ofRx aef3R2 aef3_z0_comm_R2 hsp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · have hsp : aef3SplitRx aef3R3.toTup b.toTup = true := by
      cases hp : aef3ToParam b with
      | inl x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inl (x.1, x.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R3_inl x.1 x.2 hb1' hbr'
      | inr x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inr (x.1, x.2.1, x.2.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R3_inr x.1 x.2.1 x.2.2 hb1' hbr'
    rcases ofRx aef3R3 aef3_z0_comm_R3 hsp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · have hsp : aef3SplitRx aef3R4.toTup b.toTup = true := by
      cases hp : aef3ToParam b with
      | inl x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inl (x.1, x.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R4_inl x.1 x.2 hb1' hbr'
      | inr x =>
        have hbt : b.toTup = aef3ParamTup (Sum.inr (x.1, x.2.1, x.2.2)) := by rw [← hpb, hp]; rfl
        rw [hbt] at hb1' hbr' ⊢; exact aef3_split_R4_inr x.1 x.2.1 x.2.2 hb1' hbr'
    rcases ofRx aef3R4 aef3_z0_comm_R4 hsp with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

-- Explicit witness pairs for R1 conjugates (56 pairs, zero search!)
def aef3R1ConjsPairs : List (AEF3Tup × AEF3Param) := [((0, 1, 6, 1), Sum.inl (0, 1)), ((0, 1, 6, 6), Sum.inr (0, 3, 3)), ((0, 2, 3, 1), Sum.inl (2, 5)), ((0, 2, 3, 6), Sum.inr (1, 2, 1)), ((0, 3, 2, 1), Sum.inr (0, 1, 2)), ((0, 3, 2, 6), Sum.inl (1, 4)), ((1, 1, 4, 5), Sum.inr (0, 3, 2)), ((1, 1, 6, 0), Sum.inl (0, 0)), ((1, 2, 2, 5), Sum.inr (1, 2, 0)), ((1, 2, 3, 0), Sum.inl (2, 0)), ((1, 3, 2, 0), Sum.inr (0, 1, 4)), ((1, 3, 6, 5), Sum.inl (1, 1)), ((1, 4, 1, 5), Sum.inr (0, 1, 0)), ((1, 4, 5, 0), Sum.inl (1, 0)), ((1, 5, 4, 0), Sum.inr (1, 2, 2)), ((1, 5, 5, 5), Sum.inl (2, 3)), ((1, 6, 1, 0), Sum.inr (0, 3, 4)), ((1, 6, 3, 5), Sum.inl (0, 2)), ((2, 0, 0, 4), Sum.inr (0, 2, 4)), ((2, 0, 1, 4), Sum.inr (0, 2, 0)), ((2, 0, 2, 4), Sum.inr (0, 2, 3)), ((2, 0, 3, 4), Sum.inr (0, 2, 6)), ((2, 0, 4, 4), Sum.inr (0, 2, 2)), ((2, 0, 5, 4), Sum.inr (0, 2, 5)), ((2, 0, 6, 4), Sum.inr (0, 2, 1)), ((2, 1, 0, 4), Sum.inr (0, 3, 1)), ((2, 1, 4, 6), Sum.inl (0, 6)), ((2, 2, 0, 4), Sum.inr (1, 2, 6)), ((2, 2, 2, 6), Sum.inl (2, 2)), ((2, 3, 0, 4), Sum.inl (1, 5)), ((2, 3, 6, 6), Sum.inr (0, 1, 6)), ((2, 4, 0, 4), Sum.inr (0, 1, 5)), ((2, 4, 1, 6), Sum.inl (1, 3)), ((2, 5, 0, 4), Sum.inl (2, 1)), ((2, 5, 5, 6), Sum.inr (1, 2, 3)), ((2, 6, 0, 4), Sum.inl (0, 3)), ((2, 6, 3, 6), Sum.inr (0, 3, 5)), ((3, 0, 0, 5), Sum.inr (0, 4, 3)), ((3, 0, 1, 5), Sum.inr (0, 4, 6)), ((3, 0, 2, 5), Sum.inr (0, 4, 2)), ((3, 0, 3, 5), Sum.inr (0, 4, 5)), ((3, 0, 4, 5), Sum.inr (0, 4, 1)), ((3, 0, 5, 5), Sum.inr (0, 4, 4)), ((3, 0, 6, 5), Sum.inr (0, 4, 0)), ((3, 1, 0, 5), Sum.inl (0, 5)), ((3, 1, 1, 3), Sum.inr (0, 3, 0)), ((3, 2, 0, 5), Sum.inl (2, 4)), ((3, 2, 4, 3), Sum.inr (1, 2, 5)), ((3, 3, 0, 5), Sum.inr (0, 1, 1)), ((3, 3, 5, 3), Sum.inl (1, 2)), ((3, 4, 0, 5), Sum.inl (1, 6)), ((3, 4, 2, 3), Sum.inr (0, 1, 3)), ((3, 5, 0, 5), Sum.inr (1, 2, 4)), ((3, 5, 3, 3), Sum.inl (2, 6)), ((3, 6, 0, 5), Sum.inr (0, 3, 6)), ((3, 6, 6, 3), Sum.inl (0, 4))]

def aef3R1ConjsTup : List AEF3Tup := aef3R1ConjsPairs.map Prod.fst

theorem aef3R1ConjsPairs_ok :
    aef3R1ConjsPairs.all (fun p => aef3ConjTup (aef3ParamTup p.2) (0, 1, 6, 1) == p.1) = true := by
  decide

theorem mem_aef3R1ConjsTup_imp (c : AEF3Tup) (hc : c ∈ aef3R1ConjsTup) :
    ∃ q : AEF3Param, aef3ConjTup (aef3ParamTup q) (0, 1, 6, 1) = c := by
  rcases List.mem_map.mp hc with ⟨⟨c', q⟩, hmem, rfl⟩
  have hall := List.all_eq_true.mp aef3R1ConjsPairs_ok (c', q) hmem
  exact ⟨q, beq_iff_eq.mp hall⟩

theorem aef3_all_R1Conjs_inl :
    ∀ (i : Fin 3) (d : ZMod 7),
      let t := aef3ParamTup (Sum.inl (i, d))
      aef3R1ConjsTup.any (fun c₁ => aef3R1ConjsTup.elem (aef3MulTup (aef3InvTup c₁) t)) = true := by
  decide

theorem aef3_all_R1Conjs_inr :
    ∀ (i : Fin 3) (b c : ZMod 7),
      let t := aef3ParamTup (Sum.inr (i, b, c))
      aef3R1ConjsTup.any (fun c₁ => aef3R1ConjsTup.elem (aef3MulTup (aef3InvTup c₁) t)) = true := by
  decide

theorem aef3_R0_to_R1 :
    (⟨0, 1, 6, 4, by decide, by decide⟩ : AEF3G7) * aef3R0 *
      (⟨0, 1, 6, 4, by decide, by decide⟩ : AEF3G7)⁻¹ *
    ((⟨0, 2, 3, 4, by decide, by decide⟩ : AEF3G7) * aef3R0 *
      (⟨0, 2, 3, 4, by decide, by decide⟩ : AEF3G7)⁻¹) = aef3R1 := by decide

theorem aef3_R2_to_R1 :
    (⟨0, 1, 6, 1, by decide, by decide⟩ : AEF3G7) * aef3R2 *
      (⟨0, 1, 6, 1, by decide, by decide⟩ : AEF3G7)⁻¹ *
    ((⟨1, 6, 0, 1, by decide, by decide⟩ : AEF3G7) * aef3R2 *
      (⟨1, 6, 0, 1, by decide, by decide⟩ : AEF3G7)⁻¹) = aef3R1 := by decide

theorem aef3_R3_to_R1 :
    (⟨0, 1, 6, 5, by decide, by decide⟩ : AEF3G7) * aef3R3 *
      (⟨0, 1, 6, 5, by decide, by decide⟩ : AEF3G7)⁻¹ *
    ((⟨0, 2, 3, 1, by decide, by decide⟩ : AEF3G7) * aef3R3 *
      (⟨0, 2, 3, 1, by decide, by decide⟩ : AEF3G7)⁻¹) = aef3R1 := by decide

theorem aef3_R4_to_R1 :
    (⟨0, 1, 6, 3, by decide, by decide⟩ : AEF3G7) * aef3R4 *
      (⟨0, 1, 6, 3, by decide, by decide⟩ : AEF3G7)⁻¹ *
    ((⟨0, 3, 2, 6, by decide, by decide⟩ : AEF3G7) * aef3R4 *
      (⟨0, 3, 2, 6, by decide, by decide⟩ : AEF3G7)⁻¹) = aef3R1 := by decide

theorem aef3OnlyTrivialPartitions :
    ∀ r : Setoid (AEF3G7 × AEF3G7),
      (∀ e : Equiv.Perm (AEF3G7 × AEF3G7),
        (∀ u v, aef3Arc (e u) (e v) ↔ aef3Arc u v) →
        ∀ u v, r.r (e u) (e v) ↔ r.r u v) →
      (∀ u v, r.r u v ↔ u = v) ∨ (∀ u v, r.r u v) := by
  intro r hinv
  let H : AEF3G7 × AEF3G7 → Prop := fun p => r.r (1, 1) p
  have hrel : ∀ u v : AEF3G7 × AEF3G7, r.r u v ↔ H (v.1 * u.1⁻¹, v.2 * u.2⁻¹) := by
    intro u v
    have h1 := (hinv (aef3TAct u.1⁻¹ u.2⁻¹ 1) (aef3TAct_isAut _ _ _) u v).symm
    have hu : aef3TAct u.1⁻¹ u.2⁻¹ 1 u = (1, 1) := by ext <;> simp [aef3TAct]
    have hv : aef3TAct u.1⁻¹ u.2⁻¹ 1 v = (v.1 * u.1⁻¹, v.2 * u.2⁻¹) := by ext <;> simp [aef3TAct]
    rw [hu, hv] at h1
    exact h1
  have hH_mul : ∀ p q, H p → H q → H (p.1 * q.1, p.2 * q.2) := by
    intro p q hp hq
    have h1 := (hinv (aef3TAct q.1 q.2 1) (aef3TAct_isAut _ _ _) (1, 1) p).mpr hp
    have h1' : r.r q (p.1 * q.1, p.2 * q.2) := by simpa [aef3TAct] using h1
    exact r.iseqv.trans hq h1'
  have hH_inv : ∀ p, H p → H (p.1⁻¹, p.2⁻¹) := by
    intro p hp
    have h1 := (hinv (aef3TAct p.1⁻¹ p.2⁻¹ 1) (aef3TAct_isAut _ _ _) (1, 1) p).mpr hp
    have h1' : r.r (p.1⁻¹, p.2⁻¹) (1, 1) := by simpa [aef3TAct] using h1
    exact r.iseqv.symm h1'
  have hH_conj : ∀ z p, H p → H (z * p.1 * z⁻¹, z * p.2 * z⁻¹) := by
    intro z p hp
    have h1 := (hinv (aef3TAct z⁻¹ z⁻¹ z⁻¹) (aef3TAct_isAut _ _ _) (1, 1) p).mpr hp
    simpa [aef3TAct] using h1
  have hH_psi : ∀ p, H p → H (p.2⁻¹, p.2⁻¹ * p.1) := by
    intro p hp
    have h1 := (hinv aef3Psi aef3Psi_isAut (1, 1) p).mpr hp
    simpa [aef3Psi] using h1
  by_cases htriv : ∀ p, H p → p = (1, 1)
  · left
    intro u v
    rw [hrel u v]
    constructor
    · intro h
      have h1 := htriv _ h
      have h1a : v.1 * u.1⁻¹ = 1 := congrArg Prod.fst h1
      have h1b : v.2 * u.2⁻¹ = 1 := congrArg Prod.snd h1
      ext
      · exact (mul_inv_eq_one.mp h1a).symm
      · exact (mul_inv_eq_one.mp h1b).symm
    · rintro rfl
      simp [H]
  · right
    push Not at htriv
    obtain ⟨⟨a, b⟩, hab, hne⟩ := htriv
    have hStep1 : ∃ g : AEF3G7, g ≠ 1 ∧ H (g, 1) := by
      have from_snd : ∀ y : AEF3G7, y ≠ 1 → H (1, y) → ∃ g, g ≠ 1 ∧ H (g, 1) := by
        intro y hy h1y
        have h1 := hH_psi (1, y) h1y
        have h2 := hH_psi _ h1
        refine ⟨y, hy, ?_⟩
        simpa using h2
      by_cases hb1 : b = 1
      · subst hb1
        have ha1 : a ≠ 1 := fun h => hne (by ext <;> simp [h])
        exact ⟨a, ha1, hab⟩
      by_cases ha1 : a = 1
      · subst ha1; exact from_snd b hb1 hab
      by_cases hab_eq : a = b
      · subst hab_eq
        have h1 := hH_psi (a, a) hab
        refine ⟨a⁻¹, inv_ne_one.mpr ha1, ?_⟩
        simpa using h1
      obtain ⟨x, hx⟩ := aef3_conj_to_rep a ha1
      set r0 := x * a * x⁻¹
      set b0 := x * b * x⁻¹
      have hrb : H (r0, b0) := hH_conj x (a, b) hab
      have hb0_ne1 : b0 ≠ 1 := by
        intro h0
        apply hb1
        calc b = x⁻¹ * b0 * x := by simp [b0, mul_assoc]
          _ = x⁻¹ * 1 * x := by rw [h0]
          _ = 1 := by group
      have hb0_ner : b0 ≠ r0 := by
        intro h0
        apply hab_eq
        calc a = x⁻¹ * r0 * x := by simp [r0, mul_assoc]
          _ = x⁻¹ * b0 * x := by rw [h0]
          _ = b := by simp [b0, mul_assoc]
      have hcomm_trick : ∀ u v z : AEF3G7, H (u, v) → z * u = u * z → z * v ≠ v * z →
          ∃ g, g ≠ 1 ∧ H (g, 1) := by
        intro u v z huv hzu hzv
        have h1 := hH_conj z (u, v) huv
        have h2 := hH_mul _ _ (hH_inv (u, v) huv) h1
        have hu1 : u⁻¹ * (z * u * z⁻¹) = 1 := by
          rw [hzu]; group
        have hv1 : v⁻¹ * (z * v * z⁻¹) ≠ 1 := by
          intro h0
          apply hzv
          have : z * v * z⁻¹ = v := by
            calc z * v * z⁻¹ = v * (v⁻¹ * (z * v * z⁻¹)) := by group
              _ = v * 1 := by rw [h0]
              _ = v := mul_one v
          calc z * v = (z * v * z⁻¹) * z := by group
            _ = v * z := by rw [this]
        rw [hu1] at h2
        exact from_snd _ hv1 h2
      rcases aef3_rep_split r0 hx b0 hb0_ne1 hb0_ner with h1 | ⟨hr0, hz1 | hz2⟩ | ⟨hc1, hc2⟩
      · exact hcomm_trick r0 b0 r0 hrb rfl h1
      · rw [hr0] at hrb
        exact hcomm_trick aef3R0 b0 aef3Z1 hrb aef3Z1_comm_R0 hz1
      · rw [hr0] at hrb
        exact hcomm_trick aef3R0 b0 aef3Z2 hrb aef3Z2_comm_R0 hz2
      · have hconj := hH_conj aef3X0 (r0, b0) hrb
        have hprod := hH_mul _ _ hrb hconj
        exact hcomm_trick _ _ aef3Z0 hprod hc1 hc2
    obtain ⟨g, hg1, hHg⟩ := hStep1
    have hR1 : H (aef3R1, 1) := by
      obtain ⟨x, hx⟩ := aef3_conj_to_rep g hg1
      have hrep : H (x * g * x⁻¹, 1) := by
        simpa using hH_conj x (g, 1) hHg
      have from_two : ∀ u w₁ w₂ : AEF3G7, H (u, 1) →
          (w₁ * u * w₁⁻¹) * (w₂ * u * w₂⁻¹) = aef3R1 → H (aef3R1, 1) := by
        intro u w₁ w₂ hu heq
        have c1 : H (w₁ * u * w₁⁻¹, 1) := by simpa using hH_conj w₁ (u, 1) hu
        have c2 : H (w₂ * u * w₂⁻¹, 1) := by simpa using hH_conj w₂ (u, 1) hu
        have cm := hH_mul _ _ c1 c2
        simpa [heq] using cm
      simp only [aef3Reps, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with heq | heq | heq | heq | heq
      · rw [heq] at hrep; exact from_two _ _ _ hrep aef3_R0_to_R1
      · rw [heq] at hrep; exact hrep
      · rw [heq] at hrep; exact from_two _ _ _ hrep aef3_R2_to_R1
      · rw [heq] at hrep; exact from_two _ _ _ hrep aef3_R3_to_R1
      · rw [heq] at hrep; exact from_two _ _ _ hrep aef3_R4_to_R1
    have hAllFst : ∀ y : AEF3G7, H (y, 1) := by
      intro y
      have hpy : (aef3FromParam (aef3ToParam y)).toTup = y.toTup := by rw [aef3Param_left_inv]
      have hany : aef3R1ConjsTup.any (fun c₁ => aef3R1ConjsTup.elem (aef3MulTup (aef3InvTup c₁) y.toTup)) = true := by
        cases hp : aef3ToParam y with
        | inl x =>
          rcases x with ⟨i, d⟩
          have hyt : y.toTup = aef3ParamTup (Sum.inl (i, d)) := by rw [← hpy, hp]; rfl
          rw [hyt]; exact aef3_all_R1Conjs_inl i d
        | inr x =>
          rcases x with ⟨i, b1, c1⟩
          have hyt : y.toTup = aef3ParamTup (Sum.inr (i, b1, c1)) := by rw [← hpy, hp]; rfl
          rw [hyt]; exact aef3_all_R1Conjs_inr i b1 c1
      obtain ⟨c₁, hc₁, hc₂⟩ := List.any_eq_true.mp hany
      have hc₂' : aef3MulTup (aef3InvTup c₁) y.toTup ∈ aef3R1ConjsTup := List.elem_iff.mp hc₂
      obtain ⟨q₁, hq₁⟩ := mem_aef3R1ConjsTup_imp c₁ hc₁
      obtain ⟨q₂, hq₂⟩ := mem_aef3R1ConjsTup_imp _ hc₂'
      set u₁ := aef3FromParam q₁ * aef3R1 * (aef3FromParam q₁)⁻¹
      set u₂ := aef3FromParam q₂ * aef3R1 * (aef3FromParam q₂)⁻¹
      have hu₁ : u₁.toTup = c₁ := by
        change (aef3FromParam q₁ * aef3R1 * (aef3FromParam q₁)⁻¹).toTup = c₁
        rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq₁
      have hu₂ : u₂.toTup = aef3MulTup (aef3InvTup c₁) y.toTup := by
        change (aef3FromParam q₂ * aef3R1 * (aef3FromParam q₂)⁻¹).toTup = _
        rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq₂
      have h1 : H (u₁, 1) := by simpa [u₁] using hH_conj (aef3FromParam q₁) (aef3R1, 1) hR1
      have h2 : H (u₂, 1) := by simpa [u₂] using hH_conj (aef3FromParam q₂) (aef3R1, 1) hR1
      have hm := hH_mul _ _ h1 h2
      have hprod_eq : u₁ * u₂ = y := by
        have hu₂' : u₂ = u₁⁻¹ * y := by
          apply AEF3G7.toTup_inj
          rw [hu₂, AEF3G7.toTup_mul, AEF3G7.toTup_inv, hu₁]
        rw [hu₂']; group
      simpa [hprod_eq] using hm
    have hAll : ∀ p : AEF3G7 × AEF3G7, H p := by
      intro ⟨x, y⟩
      have hx := hAllFst x
      have hy1 : H (1, y) := by
        have h1 := hH_psi (y, 1) (hAllFst y)
        simpa using h1
      simpa using hH_mul (x, 1) (1, y) hx hy1
    intro u v
    rw [hrel u v]
    exact hAll _

-- Explicit 24 witness pairs for conjH (zero search!)
def aef3ConjHPairs : List (AEF3Tup × AEF3Param) := [((0, 1, 6, 2), Sum.inr (0, 0, 1)), ((0, 2, 3, 2), Sum.inr (2, 0, 5)), ((0, 3, 2, 5), Sum.inr (1, 0, 4)), ((1, 0, 3, 1), Sum.inl (2, 0)), ((1, 0, 5, 1), Sum.inl (1, 0)), ((1, 0, 6, 1), Sum.inl (0, 0)), ((1, 1, 0, 1), Sum.inr (0, 0, 0)), ((1, 2, 0, 1), Sum.inr (2, 0, 0)), ((1, 3, 1, 4), Sum.inr (1, 0, 1)), ((1, 4, 0, 1), Sum.inr (1, 0, 0)), ((1, 5, 2, 4), Sum.inr (2, 0, 3)), ((1, 6, 4, 4), Sum.inr (0, 0, 2)), ((2, 1, 6, 0), Sum.inr (0, 0, 6)), ((2, 2, 3, 0), Sum.inr (2, 0, 2)), ((2, 3, 4, 3), Sum.inr (1, 0, 5)), ((2, 4, 5, 0), Sum.inr (1, 0, 3)), ((2, 5, 1, 3), Sum.inr (2, 0, 1)), ((2, 6, 2, 3), Sum.inr (0, 0, 3)), ((3, 1, 3, 6), Sum.inr (0, 0, 5)), ((3, 2, 5, 6), Sum.inr (2, 0, 4)), ((3, 3, 4, 2), Sum.inr (1, 0, 2)), ((3, 4, 6, 6), Sum.inr (1, 0, 6)), ((3, 5, 1, 2), Sum.inr (2, 0, 6)), ((3, 6, 2, 2), Sum.inr (0, 0, 4))]

def aef3ConjHTup : List AEF3Tup := aef3ConjHPairs.map Prod.fst

theorem aef3ConjHPairs_ok :
    aef3ConjHPairs.all (fun p => aef3ConjTup (aef3ParamTup p.2) (1, 1, 0, 1) == p.1) = true := by
  decide

theorem mem_aef3ConjHTup_mp (x : AEF3Tup) (hx : x ∈ aef3ConjHTup) :
    ∃ q : AEF3Param, aef3ConjTup (aef3ParamTup q) (1, 1, 0, 1) = x := by
  rcases List.mem_map.mp hx with ⟨⟨x', q⟩, hmem, rfl⟩
  have hall := List.all_eq_true.mp aef3ConjHPairs_ok (x', q) hmem
  exact ⟨q, beq_iff_eq.mp hall⟩

theorem mem_aef3ConjHTup_inl :
    ∀ (i : Fin 3) (d : ZMod 7),
      aef3ConjHTup.elem (aef3ConjTup (aef3ParamTup (Sum.inl (i, d))) (1, 1, 0, 1)) = true := by
  decide

theorem mem_aef3ConjHTup_inr :
    ∀ (i : Fin 3) (b c : ZMod 7),
      aef3ConjHTup.elem (aef3ConjTup (aef3ParamTup (Sum.inr (i, b, c))) (1, 1, 0, 1)) = true := by
  decide

theorem mem_aef3ConjHTup (x : AEF3G7) :
    x.toTup ∈ aef3ConjHTup ↔ aef3IsConjH x := by
  constructor
  · intro hx
    obtain ⟨q, hq⟩ := mem_aef3ConjHTup_mp x.toTup hx
    refine ⟨aef3FromParam q, AEF3G7.toTup_inj ?_⟩
    rw [AEF3G7.toTup_conj, aef3FromParam_toTup]
    exact hq
  · rintro ⟨g, rfl⟩
    rw [AEF3G7.toTup_conj]
    have hpg : (aef3FromParam (aef3ToParam g)).toTup = g.toTup := by rw [aef3Param_left_inv]
    apply List.elem_iff.mp
    cases hp : aef3ToParam g with
    | inl p =>
      rcases p with ⟨i, d⟩
      have hgt : g.toTup = aef3ParamTup (Sum.inl (i, d)) := by rw [← hpg, hp]; rfl
      rw [hgt]; exact mem_aef3ConjHTup_inl i d
    | inr p =>
      rcases p with ⟨i, b, c⟩
      have hgt : g.toTup = aef3ParamTup (Sum.inr (i, b, c)) := by rw [← hpg, hp]; rfl
      rw [hgt]; exact mem_aef3ConjHTup_inr i b c

-- Split C7 into 3 lists of 24 elements each (depth <= 24!)
def aef3O1 : List (AEF3Tup × AEF3Tup) := aef3ConjHTup.map fun x => (x, aef3InvTup x)
def aef3O2 : List (AEF3Tup × AEF3Tup) := aef3ConjHTup.map fun x => (x, aef3MulTup x x)
def aef3O3 : List (AEF3Tup × AEF3Tup) :=
  aef3ConjHTup.map fun x => (aef3MulTup (aef3InvTup x) (aef3InvTup x), aef3InvTup x)
def aef3C7Tup : List (AEF3Tup × AEF3Tup) := aef3O1 ++ aef3O2 ++ aef3O3

theorem aef3O1_nodup : aef3O1.Nodup := by decide
theorem aef3O2_nodup : aef3O2.Nodup := by decide
theorem aef3O3_nodup : aef3O3.Nodup := by decide
theorem aef3O1_disj_O2 : aef3O1.all (fun p => !aef3O2.elem p) = true := by decide
theorem aef3O1_disj_O3 : aef3O1.all (fun p => !aef3O3.elem p) = true := by decide
theorem aef3O2_disj_O3 : aef3O2.all (fun p => !aef3O3.elem p) = true := by decide

theorem aef3C7Tup_nodup : aef3C7Tup.Nodup := by
  unfold aef3C7Tup
  have h12 : (aef3O1 ++ aef3O2).Nodup := by
    rw [List.nodup_append]
    refine ⟨aef3O1_nodup, aef3O2_nodup, fun a ha b hb hab => ?_⟩
    subst hab
    have h := List.all_eq_true.mp aef3O1_disj_O2 a ha
    simp at h
    exact h hb
  rw [List.nodup_append]
  refine ⟨h12, aef3O3_nodup, fun a ha b hb hab => ?_⟩
  subst hab
  rcases List.mem_append.mp ha with ha1 | ha2
  · have h := List.all_eq_true.mp aef3O1_disj_O3 a ha1
    simp at h
    exact h hb
  · have h := List.all_eq_true.mp aef3O2_disj_O3 a ha2
    simp at h
    exact h hb

theorem mem_aef3C7Tup (p : AEF3G7 × AEF3G7) :
    (p.1.toTup, p.2.toTup) ∈ aef3C7Tup ↔ aef3C7 p := by
  simp only [aef3C7Tup, aef3O1, aef3O2, aef3O3, List.mem_append, List.mem_map, aef3C7]
  constructor
  · rintro ((⟨x, hx, h1⟩ | ⟨x, hx, h2⟩) | ⟨x, hx, h3⟩)
    · rcases Prod.mk.inj h1 with ⟨hx1, hx2⟩
      have hcx : aef3IsConjH p.1 := (mem_aef3ConjHTup p.1).mp (hx1 ▸ hx)
      left; refine ⟨hcx, AEF3G7.toTup_inj ?_⟩
      rw [AEF3G7.toTup_inv, ← hx1, hx2]
    · rcases Prod.mk.inj h2 with ⟨hx1, hx2⟩
      have hcx : aef3IsConjH p.1 := (mem_aef3ConjHTup p.1).mp (hx1 ▸ hx)
      right; left; refine ⟨hcx, AEF3G7.toTup_inj ?_⟩
      rw [AEF3G7.toTup_mul, ← hx1, hx2]
    · rcases Prod.mk.inj h3 with ⟨hx1, hx2⟩
      obtain ⟨q, hq⟩ := mem_aef3ConjHTup_mp x hx
      set g := aef3FromParam q * aef3H * (aef3FromParam q)⁻¹
      have hgx : g.toTup = x := by rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq
      have hp2 : p.2 = g⁻¹ := by
        apply AEF3G7.toTup_inj
        rw [AEF3G7.toTup_inv, hgx, hx2]
      have hcx : aef3IsConjH p.2⁻¹ := by
        rw [hp2, inv_inv]; exact ⟨aef3FromParam q, rfl⟩
      right; right; refine ⟨hcx, AEF3G7.toTup_inj ?_⟩
      rw [AEF3G7.toTup_mul, ← hx2, hx1]
  · rintro (⟨hx, h2⟩ | ⟨hx, h2⟩ | ⟨hx, h1⟩)
    · left; left; refine ⟨p.1.toTup, (mem_aef3ConjHTup p.1).mpr hx, ?_⟩
      rw [h2, AEF3G7.toTup_inv]
    · left; right; refine ⟨p.1.toTup, (mem_aef3ConjHTup p.1).mpr hx, ?_⟩
      rw [h2, AEF3G7.toTup_mul]
    · right; refine ⟨p.2⁻¹.toTup, (mem_aef3ConjHTup p.2⁻¹).mpr hx, ?_⟩
      have hi : aef3InvTup p.2⁻¹.toTup = p.2.toTup := by
        rw [← AEF3G7.toTup_inv, inv_inv]
      rw [hi, h1, AEF3G7.toTup_mul]

def aef3U (p q : Option (ZMod 7)) : ℤ :=
  if p = some 0 then (if q = some 0 then -7 else 1) else 0

def aef3SumC7 (w : Option (ZMod 7) → Option (ZMod 7) → ℤ) (p q : Option (ZMod 7)) : ℤ :=
  (aef3O1.map fun ab => w (aef3PhiTup ab.1 p) (aef3PhiTup ab.2 q)).sum +
  (aef3O2.map fun ab => w (aef3PhiTup ab.1 p) (aef3PhiTup ab.2 q)).sum +
  (aef3O3.map fun ab => w (aef3PhiTup ab.1 p) (aef3PhiTup ab.2 q)).sum

theorem aef3SumC7_eq (w : Option (ZMod 7) → Option (ZMod 7) → ℤ) (p q : Option (ZMod 7)) :
    (aef3C7Tup.map fun ab => w (aef3PhiTup ab.1 p) (aef3PhiTup ab.2 q)).sum = aef3SumC7 w p q := by
  simp [aef3C7Tup, aef3SumC7, List.map_append, List.sum_append, add_assoc]

def aef3BuTable : Option (ZMod 7) → Option (ZMod 7) → ℤ
| none, none => 9
  | none, some 0 => 9
  | none, some 1 => -15
  | none, some 2 => -15
  | none, some 3 => 9
  | none, some 4 => -15
  | none, some 5 => 9
  | none, some 6 => 9
  | some 0, none => 9
  | some 0, some 0 => -63
  | some 0, some 1 => 9
  | some 0, some 2 => 9
  | some 0, some 3 => 9
  | some 0, some 4 => 9
  | some 0, some 5 => 9
  | some 0, some 6 => 9
  | some 1, none => 9
  | some 1, some 0 => 9
  | some 1, some 1 => 9
  | some 1, some 2 => 9
  | some 1, some 3 => -15
  | some 1, some 4 => -15
  | some 1, some 5 => -15
  | some 1, some 6 => 9
  | some 2, none => 9
  | some 2, some 0 => 9
  | some 2, some 1 => -15
  | some 2, some 2 => 9
  | some 2, some 3 => -15
  | some 2, some 4 => 9
  | some 2, some 5 => 9
  | some 2, some 6 => -15
  | some 3, none => -15
  | some 3, some 0 => 9
  | some 3, some 1 => 9
  | some 3, some 2 => 9
  | some 3, some 3 => 9
  | some 3, some 4 => -15
  | some 3, some 5 => 9
  | some 3, some 6 => -15
  | some 4, none => 9
  | some 4, some 0 => 9
  | some 4, some 1 => 9
  | some 4, some 2 => -15
  | some 4, some 3 => 9
  | some 4, some 4 => 9
  | some 4, some 5 => -15
  | some 4, some 6 => -15
  | some 5, none => -15
  | some 5, some 0 => 9
  | some 5, some 1 => 9
  | some 5, some 2 => -15
  | some 5, some 3 => -15
  | some 5, some 4 => 9
  | some 5, some 5 => 9
  | some 5, some 6 => 9
  | some 6, none => -15
  | some 6, some 0 => 9
  | some 6, some 1 => -15
  | some 6, some 2 => 9
  | some 6, some 3 => 9
  | some 6, some 4 => 9
  | some 6, some 5 => -15
  | some 6, some 6 => 9

theorem aef3Bu_eq_none : ∀ q : Option (ZMod 7), aef3SumC7 aef3U none q = aef3BuTable none q := by decide
theorem aef3Bu_eq_0 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 0) q = aef3BuTable (some 0) q := by decide
theorem aef3Bu_eq_1 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 1) q = aef3BuTable (some 1) q := by decide
theorem aef3Bu_eq_2 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 2) q = aef3BuTable (some 2) q := by decide
theorem aef3Bu_eq_3 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 3) q = aef3BuTable (some 3) q := by decide
theorem aef3Bu_eq_4 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 4) q = aef3BuTable (some 4) q := by decide
theorem aef3Bu_eq_5 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 5) q = aef3BuTable (some 5) q := by decide
theorem aef3Bu_eq_6 : ∀ q : Option (ZMod 7), aef3SumC7 aef3U (some 6) q = aef3BuTable (some 6) q := by decide

theorem aef3Bu_eq (p q : Option (ZMod 7)) : aef3SumC7 aef3U p q = aef3BuTable p q := by
  cases p with
  | none => exact aef3Bu_eq_none q
  | some x =>
    fin_cases x
    · exact aef3Bu_eq_0 q
    · exact aef3Bu_eq_1 q
    · exact aef3Bu_eq_2 q
    · exact aef3Bu_eq_3 q
    · exact aef3Bu_eq_4 q
    · exact aef3Bu_eq_5 q
    · exact aef3Bu_eq_6 q

theorem aef3B2u_zero_none : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable none q = 0 := by decide
theorem aef3B2u_zero_0 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 0) q = 0 := by decide
theorem aef3B2u_zero_1 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 1) q = 0 := by decide
theorem aef3B2u_zero_2 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 2) q = 0 := by decide
theorem aef3B2u_zero_3 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 3) q = 0 := by decide
theorem aef3B2u_zero_4 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 4) q = 0 := by decide
theorem aef3B2u_zero_5 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 5) q = 0 := by decide
theorem aef3B2u_zero_6 : ∀ q : Option (ZMod 7), aef3SumC7 aef3BuTable (some 6) q = 0 := by decide

theorem aef3B2u_zero (p q : Option (ZMod 7)) : aef3SumC7 aef3BuTable p q = 0 := by
  cases p with
  | none => exact aef3B2u_zero_none q
  | some x =>
    fin_cases x
    · exact aef3B2u_zero_0 q
    · exact aef3B2u_zero_1 q
    · exact aef3B2u_zero_2 q
    · exact aef3B2u_zero_3 q
    · exact aef3B2u_zero_4 q
    · exact aef3B2u_zero_5 q
    · exact aef3B2u_zero_6 q

theorem aef3BuTable_nonzero : aef3BuTable (some 0) (some 0) ≠ 0 := by decide

theorem aef3_C7Tup_mem_toTup :
    ∀ ab ∈ aef3C7Tup, ∃ c : AEF3G7 × AEF3G7, (c.1.toTup, c.2.toTup) = ab := by
  intro ⟨t1, t2⟩ hab
  simp only [aef3C7Tup, aef3O1, aef3O2, aef3O3, List.mem_append, List.mem_map] at hab
  rcases hab with (⟨x, hx, h1⟩ | ⟨x, hx, h2⟩) | ⟨x, hx, h3⟩
  · obtain ⟨q, hq⟩ := mem_aef3ConjHTup_mp x hx
    set g := aef3FromParam q * aef3H * (aef3FromParam q)⁻¹
    have hgx : g.toTup = x := by
      change (aef3FromParam q * aef3H * (aef3FromParam q)⁻¹).toTup = x
      rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq
    refine ⟨(g, g⁻¹), ?_⟩
    change (g.toTup, g⁻¹.toTup) = (t1, t2)
    rw [AEF3G7.toTup_inv, hgx, h1]
  · obtain ⟨q, hq⟩ := mem_aef3ConjHTup_mp x hx
    set g := aef3FromParam q * aef3H * (aef3FromParam q)⁻¹
    have hgx : g.toTup = x := by
      change (aef3FromParam q * aef3H * (aef3FromParam q)⁻¹).toTup = x
      rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq
    refine ⟨(g, g * g), ?_⟩
    change (g.toTup, (g * g).toTup) = (t1, t2)
    rw [AEF3G7.toTup_mul g g, hgx, h2]
  · obtain ⟨q, hq⟩ := mem_aef3ConjHTup_mp x hx
    set g := aef3FromParam q * aef3H * (aef3FromParam q)⁻¹
    have hgx : g.toTup = x := by
      change (aef3FromParam q * aef3H * (aef3FromParam q)⁻¹).toTup = x
      rw [AEF3G7.toTup_conj, aef3FromParam_toTup]; exact hq
    refine ⟨(g⁻¹ * g⁻¹, g⁻¹), ?_⟩
    change ((g⁻¹ * g⁻¹).toTup, g⁻¹.toTup) = (t1, t2)
    rw [AEF3G7.toTup_mul g⁻¹ g⁻¹, AEF3G7.toTup_inv g, hgx, h3]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hdiag := h (AEF3G7 × AEF3G7) aef3Arc aef3Arc_irrefl
    aef3VertexTransitive aef3OnlyTrivialPartitions aef3ArcTransitive
  obtain ⟨P, d, hP, hAP⟩ := hdiag
  let A : Matrix (AEF3G7 × AEF3G7) (AEF3G7 × AEF3G7) ℂ :=
    open Classical in fun u v => if aef3Arc u v then 1 else 0
  have hAP' : A * P = P * Matrix.diagonal d := by convert hAP
  let f : AEF3G7 × AEF3G7 → ℂ :=
    fun u => (aef3U (aef3Phi u.1 (some 0)) (aef3Phi u.2 (some 0)) : ℂ)
  have hsum_step : ∀ (w : Option (ZMod 7) → Option (ZMod 7) → ℤ) (u : AEF3G7 × AEF3G7),
      (Matrix.mulVec A fun v => (w (aef3Phi v.1 (some 0)) (aef3Phi v.2 (some 0)) : ℂ)) u =
        ((aef3SumC7 w (aef3Phi u.1 (some 0)) (aef3Phi u.2 (some 0)) : ℤ) : ℂ) := by
    intro w u
    classical
    simp only [Matrix.mulVec, dotProduct, A, ite_mul, one_mul, zero_mul]
    let e : AEF3G7 × AEF3G7 ≃ AEF3G7 × AEF3G7 :=
      Equiv.prodCongr (Equiv.mulRight u.1) (Equiv.mulRight u.2)
    rw [← Equiv.sum_comp e]
    have hre : ∀ c : AEF3G7 × AEF3G7,
        (if aef3Arc u (e c) then (w (aef3Phi (e c).1 (some 0)) (aef3Phi (e c).2 (some 0)) : ℂ) else 0) =
        if (c.1.toTup, c.2.toTup) ∈ aef3C7Tup then
          (w (aef3PhiTup c.1.toTup (aef3Phi u.1 (some 0))) (aef3PhiTup c.2.toTup (aef3Phi u.2 (some 0))) : ℂ)
        else 0 := by
      intro c
      have harc : aef3Arc u (e c) ↔ (c.1.toTup, c.2.toTup) ∈ aef3C7Tup := by
        rw [mem_aef3C7Tup]
        simp [aef3Arc, e]
      have h1 : (e c).1 = c.1 * u.1 := rfl
      have h2 : (e c).2 = c.2 * u.2 := rfl
      rw [h1, h2, aef3Phi_mul, aef3Phi_mul]
      by_cases hc : (c.1.toTup, c.2.toTup) ∈ aef3C7Tup
      · simp [harc.mpr hc, hc, aef3Phi]
      · simp [mt harc.mp hc, hc]
    simp_rw [hre]
    let toTup2 : AEF3G7 × AEF3G7 → AEF3Tup × AEF3Tup := fun c => (c.1.toTup, c.2.toTup)
    have hInj : Function.Injective toTup2 := by
      intro x y hxy
      exact Prod.ext (AEF3G7.toTup_inj (congrArg Prod.fst hxy)) (AEF3G7.toTup_inj (congrArg Prod.snd hxy))
    let sC7 : Finset (AEF3Tup × AEF3Tup) := ⟨aef3C7Tup, aef3C7Tup_nodup⟩
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter (fun c : AEF3G7 × AEF3G7 => (c.1.toTup, c.2.toTup) ∈ aef3C7Tup)).image toTup2 = sC7 := by
      ext ab
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hab
        obtain ⟨c, hc⟩ := aef3_C7Tup_mem_toTup ab hab
        exact ⟨c, by rw [hc]; exact hab, hc⟩
    rw [← Finset.sum_image (f := fun ab : AEF3Tup × AEF3Tup =>
        (w (aef3PhiTup ab.1 (aef3Phi u.1 (some 0))) (aef3PhiTup ab.2 (aef3Phi u.2 (some 0))) : ℂ))
        (fun _ _ _ _ h => hInj h)]
    rw [himg, ← aef3SumC7_eq, Int.cast_list_sum, List.map_map]
    change (sC7.val.map _).sum = _
    rfl
  have hAf : ∀ u, (Matrix.mulVec A f) u = (aef3BuTable (aef3Phi u.1 (some 0)) (aef3Phi u.2 (some 0)) : ℂ) := by
    intro u
    rw [hsum_step aef3U u, aef3Bu_eq]
  have hA2f : Matrix.mulVec A (Matrix.mulVec A f) = 0 := by
    funext u
    have h1 : Matrix.mulVec A f = fun v => (aef3BuTable (aef3Phi v.1 (some 0)) (aef3Phi v.2 (some 0)) : ℂ) :=
      funext hAf
    rw [h1, hsum_step aef3BuTable u, aef3B2u_zero]
    simp
  have hAf_ne : Matrix.mulVec A f ≠ 0 := by
    intro h0
    have h1 : (Matrix.mulVec A f) (1, 1) = 0 := congrFun h0 (1, 1)
    rw [hAf (1, 1)] at h1
    simp only [aef3Phi_one] at h1
    have h2 : aef3BuTable (some 0) (some 0) = 0 := Int.cast_eq_zero.mp h1
    exact aef3BuTable_nonzero h2
  have hP' : IsUnit P := by convert hP
  obtain ⟨Q, hQ⟩ := hP'
  have hQP : Q.inv * P = 1 := by simpa [hQ] using Q.inv_mul
  have hPQ : P * Q.inv = 1 := by simpa [hQ] using Q.mul_inv
  let w := Matrix.mulVec Q.inv f
  have hPw : Matrix.mulVec P w = f := by
    simp only [w, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hAw : Matrix.mulVec A f = Matrix.mulVec P (Matrix.mulVec (Matrix.diagonal d) w) := by
    rw [← hPw, Matrix.mulVec_mulVec, hAP', ← Matrix.mulVec_mulVec]
  have hA2w : Matrix.mulVec A (Matrix.mulVec A f) = Matrix.mulVec P (Matrix.mulVec (Matrix.diagonal d) (Matrix.mulVec (Matrix.diagonal d) w)) := by
    rw [hAw, Matrix.mulVec_mulVec, hAP', ← Matrix.mulVec_mulVec]
  have hD2 : Matrix.mulVec (Matrix.diagonal d) (Matrix.mulVec (Matrix.diagonal d) w) = 0 := by
    have h1 : Matrix.mulVec Q.inv (Matrix.mulVec A (Matrix.mulVec A f)) = 0 := by rw [hA2f, Matrix.mulVec_zero]
    rw [hA2w, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] at h1
    exact h1
  have hD1 : Matrix.mulVec (Matrix.diagonal d) w = 0 := by
    funext i
    have hi := congrFun hD2 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hd0 | hdw0
    · simp [hd0]
    · exact hdw0
  apply hAf_ne
  rw [hAw, hD1, Matrix.mulVec_zero]
