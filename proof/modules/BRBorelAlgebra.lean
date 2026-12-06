import BRActionGroups

namespace BR.Borel

open Matrix

noncomputable section

abbrev MatrixUnit := Act.GL3
abbrev Group3 := Act.G
abbrev shear := Act.shear
abbrev diagEntry := Act.diagEntry
abbrev scale := Act.scale

def asUnit (z : ℂ) : ℂˣ := if h : z = 0 then 1 else Units.mk0 z h

@[simp] theorem asUnit_coe (u : ℂˣ) : asUnit (u : ℂ) = u := by
  apply Units.ext
  simp [asUnit]

theorem coe_asUnit {z : ℂ} (hz : z ≠ 0) : (asUnit z : ℂ) = z := by
  simp [asUnit, hz]

abbrev place := Act.place

theorem place_mul (f : D) (g h : MatrixUnit) : place f (g * h) = place f g * place f h :=
  Act.place_mul f g h

theorem place_swap {f k : D} (h : f ≠ k) (x y : MatrixUnit) :
    place k y * place f x = place f x * place k y := Act.place_comm h.symm y x

theorem shear_add (i j : D) (h : i ≠ j) (s t : ℂ) :
    shear i j h s * shear i j h t = shear i j h (s + t) := by
  apply Units.ext
  exact transvection_mul_transvection_same i j h s t

theorem scale_mul (i : D) (s t : ℂˣ) :
    scale i s * scale i t = scale i (s*t) := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [Act.diagEntry, hk]

theorem shear_swap {i j k l : D} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (s t : ℂ) :
    shear i j hij s * shear k l hkl t = shear k l hkl t * shear i j hij s := by
  apply Units.ext
  change transvection _ _ _ * transvection _ _ _ = transvection _ _ _ * transvection _ _ _
  simp [transvection, mul_add, add_mul, hjk, hli, add_comm, add_left_comm]

theorem shear_cross (s t : ℂ) :
    shear 0 1 (by decide) s * shear 1 2 (by decide) t =
      shear 1 2 (by decide) t * (shear 0 2 (by decide) (s*t) * shear 0 1 (by decide) s) := by
  apply Units.ext
  change transvection _ _ _ * transvection _ _ _ =
    transvection _ _ _ * (transvection _ _ _ * transvection _ _ _)
  simp [transvection, mul_add, add_mul, add_comm, add_assoc, add_left_comm]

theorem scale_swap (i j : D) (s t : ℂˣ) :
    scale i s * scale j t = scale j t * scale i s := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  simp [diagonal_mul_diagonal, mul_comm]

theorem shear_scale {i j : D} (h : i ≠ j) (d : D) (s : ℂ) (t : ℂˣ) :
    shear i j h s * scale d t =
      scale d t * shear i j h (((diagEntry d t i : ℂ)⁻¹ * s) * (diagEntry d t j : ℂ)) := by
  apply Units.ext
  change transvection _ _ _ * diagonal _ = diagonal _ * transvection _ _ _
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases hab : a = b
  · subst b
    have hn : ¬(i = a ∧ j = a) := fun e => h (e.1.trans e.2.symm)
    simp [transvection, hn]
  · by_cases hpair : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hpair
      simp [transvection, hab, ← mul_assoc]
    · simp [transvection, hab, hpair]

inductive Op where
  | u02 | u01 | u12 | diag (d : D)

def Op.level : Op → ℕ
  | .u02 => 0
  | .u01 => 1
  | .u12 => 2
  | .diag d => 3 + d.val

def Op.run : Op → ℂ → MatrixUnit
  | .u02 => shear 0 2 (by decide)
  | .u01 => shear 0 1 (by decide)
  | .u12 => shear 1 2 (by decide)
  | .diag d => fun z => scale d (asUnit z)

theorem level_lt (p : Op) : p.level < 6 := by
  cases p with
  | diag d => have := d.isLt; simp [Op.level]; omega
  | _ => decide

theorem level_inj {p q : Op} (h : p.level = q.level) : p = q := by
  cases p <;> cases q <;> simp [Op.level] at * <;> first | omega | exact Fin.ext h

theorem has_level (n : ℕ) (hn : n < 6) : ∃ p : Op, p.level = n := by
  interval_cases n
  · exact ⟨.u02, rfl⟩
  · exact ⟨.u01, rfl⟩
  · exact ⟨.u12, rfl⟩
  · exact ⟨.diag 0, rfl⟩
  · exact ⟨.diag 1, rfl⟩
  · exact ⟨.diag 2, rfl⟩

end

end BR.Borel
