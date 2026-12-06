import BRCore

namespace BR.Act
noncomputable section
open Matrix
open scoped Kronecker

abbrev GL3 := (Matrix D D ℂ)ˣ
abbrev G := GL3 × GL3 × GL3
abbrev GI := (Matrix I I ℂ)ˣ

def atU (g : GL3) : G := (g, 1, 1)
def atV (g : GL3) : G := (1, g, 1)
def atW (g : GL3) : G := (1, 1, g)
def place (n : D) (g : GL3) : G :=
  if n = 0 then atU g else if n = 1 then atV g else atW g
def rotG (g : G) : G := (g.2.1, g.2.2, g.1)
def rot (e : Triple) : Triple := ⟨e.bc, e.ca, e.ab⟩

def dual (g : GL3) : GL3 where
  val := g.invᵀ
  inv := g.valᵀ
  val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
  inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]

def factor (g h : GL3) : GI := GeneralLinearGroup.kronecker g (dual h)

theorem factor_entry (g h : GL3) (p q : I) :
    (factor g h).val p q = g.val p.1 q.1 * h.inv q.2 p.2 := rfl

theorem factor_mul (a b c d : GL3) : factor (a*b) (c*d) = factor a c * factor b d := by
  apply Units.ext
  change (a.val * b.val) ⊗ₖ (d.inv * c.inv)ᵀ =
    (a.val ⊗ₖ c.invᵀ) * (b.val ⊗ₖ d.invᵀ)
  rw [transpose_mul, mul_kronecker_mul]

@[simp] theorem factor_one : factor 1 1 = 1 := by
  apply Units.ext
  change (1 : Matrix D D ℂ) ⊗ₖ (1 : Matrix D D ℂ)ᵀ = 1
  rw [transpose_one, one_kronecker_one]

section Lift
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def liftL (A : Matrix I I ℂ) (e : V →ₗ[ℂ] V) : (I → V) →ₗ[ℂ] I → V where
  toFun x i := ∑ j, A i j • e (x j)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib, smul_add]
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

private theorem liftL_comp (A B : Matrix I I ℂ) (e f : V →ₗ[ℂ] V) (x : I → V) :
    liftL (A * B) (e.comp f) x = liftL A e (liftL B f x) := by
  funext i
  simp only [liftL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, mul_apply,
    Finset.sum_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private theorem liftL_id (x : I → V) : liftL 1 LinearMap.id x = x := by
  funext i
  simp [liftL, one_apply, ite_smul]

def lift (A : GI) (e : V ≃ₗ[ℂ] V) : (I → V) ≃ₗ[ℂ] I → V where
  toLinearMap := liftL A.val e.toLinearMap
  invFun := liftL A.inv e.symm.toLinearMap
  left_inv x := by
    change liftL A.inv _ (liftL A.val _ x) = x
    rw [← liftL_comp, A.inv_val, e.symm_comp]
    exact liftL_id x
  right_inv x := by
    change liftL A.val _ (liftL A.inv _ x) = x
    rw [← liftL_comp, A.val_inv, e.comp_symm]
    exact liftL_id x

theorem lift_apply (A : GI) (e : V ≃ₗ[ℂ] V) (x : I → V) (i : I) :
    lift A e x i = ∑ j, A.val i j • e (x j) := rfl

theorem lift_mul (A B : GI) (e f : V ≃ₗ[ℂ] V) :
    lift (A*B) (e*f) = lift A e * lift B f := by
  apply LinearEquiv.ext
  intro x
  exact liftL_comp A.val B.val e.toLinearMap f.toLinearMap x

@[simp] theorem lift_one : lift 1 (1 : V ≃ₗ[ℂ] V) = 1 :=
  LinearEquiv.ext (fun x => liftL_id x)

end Lift

def act2 (a b : GI) : P ≃ₗ[ℂ] P := lift a (lift b (1 : ℂ ≃ₗ[ℂ] ℂ))
def act3 (a b c : GI) : T ≃ₗ[ℂ] T := lift a (act2 b c)

theorem act2_mul (a b c d : GI) : act2 (a*b) (c*d) = act2 a c * act2 b d := by
  unfold act2
  rw [← lift_mul, ← lift_mul, one_mul]

theorem act3_mul (a b c d e f : GI) :
    act3 (a*b) (c*d) (e*f) = act3 a c e * act3 b d f := by
  unfold act3
  rw [act2_mul, lift_mul]

@[simp] theorem act2_one : act2 1 1 = 1 := by simp [act2]
@[simp] theorem act3_one : act3 1 1 1 = 1 := by simp [act3]

theorem act2_apply (a b : GI) (x : P) (p q : I) :
    act2 a b x p q = ∑ i, a.val p i * ∑ j, b.val q j * x i j := by
  simp only [act2, lift_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem act3_apply (a b c : GI) (x : T) (p q r : I) :
    act3 a b c x p q r = ∑ i, a.val p i * ∑ j, b.val q j * ∑ k, c.val r k * x i j k := by
  simp only [act3, lift_apply, Finset.sum_apply, Pi.smul_apply, act2_apply, smul_eq_mul]

def pair (g : G) : P ≃ₗ[ℂ] P := act2 (factor g.1 g.2.1) (factor g.2.1 g.2.2)
def tensor (g : G) : T ≃ₗ[ℂ] T :=
  act3 (factor g.1 g.2.1) (factor g.2.1 g.2.2) (factor g.2.2 g.1)
def plane (g : G) (E : Plane) : Plane := E.map (pair g).toLinearMap
def triple (g : G) (e : Triple) : Triple :=
  ⟨plane g e.ab, plane (rotG g) e.bc, plane (rotG (rotG g)) e.ca⟩

theorem pair_mul_eq (g h : G) : pair (g*h) = pair g * pair h := by
  rcases g with ⟨u,v,w⟩
  rcases h with ⟨u',v',w'⟩
  change act2 (factor (u*u') (v*v')) (factor (v*v') (w*w')) = _
  rw [factor_mul, factor_mul, act2_mul]
  rfl

theorem pair_mul (g h : G) (x : P) : pair (g*h) x = pair g (pair h x) := by
  rw [pair_mul_eq]; rfl

theorem tensor_mul_eq (g h : G) : tensor (g*h) = tensor g * tensor h := by
  rcases g with ⟨u,v,w⟩
  rcases h with ⟨u',v',w'⟩
  change act3 (factor (u*u') (v*v')) (factor (v*v') (w*w')) (factor (w*w') (u*u')) = _
  rw [factor_mul, factor_mul, factor_mul, act3_mul]
  rfl

@[simp] theorem pair_one : pair 1 = 1 := by
  change act2 (factor 1 1) (factor 1 1) = 1
  simp

@[simp] theorem tensor_one : tensor 1 = 1 := by
  change act3 (factor 1 1) (factor 1 1) (factor 1 1) = 1
  simp

theorem plane_mul (g h : G) (E : Plane) : plane (g*h) E = plane g (plane h E) := by
  unfold plane
  rw [← Submodule.map_comp, pair_mul_eq]
  rfl

@[simp] theorem plane_one (E : Plane) : plane 1 E = E := by simp [plane]

theorem triple_mul (g h : G) (e : Triple) : triple (g*h) e = triple g (triple h e) := by
  unfold triple
  change Triple.mk (plane (g*h) _) (plane (rotG g*rotG h) _)
    (plane (rotG (rotG g)*rotG (rotG h)) _) = _
  simp only [plane_mul]

@[simp] theorem triple_one (e : Triple) : triple 1 e = e := by
  change Triple.mk (plane 1 e.ab) (plane 1 e.bc) (plane 1 e.ca) = e
  simp

theorem rot_triple (g : G) (e : Triple) : rot (triple g e) = triple (rotG g) (rot e) := rfl

end
end BR.Act
