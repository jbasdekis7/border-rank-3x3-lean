import BRBorelAlgebra
import BRBorelFrames
import BRActionElementary

namespace BR.Borel

open Filter

theorem op_polynomial (f : D) (p : Op) :
    PolynomialOrbit (fun z => Act.pair (place f (p.run z))) := by
  have hr (i j : D) (hij : i ≠ j) :
      PolynomialOrbit (fun z => Act.pair (place f (shear i j hij z))) := by
    refine ⟨0, fun x i' j' => ?_⟩
    obtain ⟨F, hF⟩ := Act.pair_shear_poly f i j hij x i' j'
    exact ⟨F, fun z _ => by simpa only [pow_zero, one_mul] using hF z⟩
  cases p with
  | u02 => exact hr 0 2 (by decide)
  | u01 => exact hr 0 1 (by decide)
  | u12 => exact hr 1 2 (by decide)
  | diag d =>
    refine ⟨1, fun x i j => ?_⟩
    obtain ⟨F, hF⟩ := Act.pair_scale_poly f d x i j
    exact ⟨F, fun z hz => by simpa only [Op.run, coe_asUnit hz, pow_one] using hF (asUnit z)⟩

theorem triple_orbit_limit (f : D) (p : Op) {e : Triple} (he : Feasible e) :
    ∃ w : Triple, ∀ a b : ℂ, a ≠ 0 →
      TripleLimit atTop (fun n : ℕ => Act.triple (place f (p.run (a*n+b))) e) w := by
  obtain ⟨A, hA⟩ := orbit_plane_limit (op_polynomial f p) he.1.1
  obtain ⟨B, hB⟩ := orbit_plane_limit (op_polynomial (f+2) p) he.2.1.1
  obtain ⟨C, hC⟩ := orbit_plane_limit (op_polynomial ((f+2)+2) p) he.2.2.1.1
  refine ⟨⟨A,B,C⟩, fun a b ha => ⟨hA a b ha, ?_, ?_⟩⟩
  · change PlaneLimit atTop (fun n : ℕ => Act.plane (Act.rotG (Act.place f (p.run (a*n+b)))) e.bc) B
    simp only [Act.rotG_place]
    exact hB a b ha
  · change PlaneLimit atTop (fun n : ℕ =>
      Act.plane (Act.rotG (Act.rotG (Act.place f (p.run (a*n+b))))) e.ca) C
    simp only [Act.rotG_place]
    exact hC a b ha

theorem op_affine (p : Op) (s : ℂ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → p.run s * p.run z = p.run (a*z+b) := by
  have hr (i j : D) (hij : i ≠ j) :
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
        shear i j hij s * shear i j hij z = shear i j hij (a*z+b) :=
    ⟨1,s,one_ne_zero, fun z _ => by rw [shear_add, one_mul, add_comm]⟩
  cases p with
  | u02 => exact hr 0 2 (by decide)
  | u01 => exact hr 0 1 (by decide)
  | u12 => exact hr 1 2 (by decide)
  | diag d =>
    refine ⟨(asUnit s : ℂ), 0, Units.ne_zero _, fun z hz => ?_⟩
    change scale d (asUnit s) * scale d (asUnit z) = scale d (asUnit (_*z+0))
    rw [scale_mul, add_zero]
    congr 1
    apply Units.ext
    rw [Units.val_mul, coe_asUnit hz, coe_asUnit (mul_ne_zero (Units.ne_zero _) hz)]

theorem limit_map {v : ℕ → Triple} {w : Triple} (H : TripleLimit atTop v w) (g : Act.G) :
    TripleLimit atTop (fun n => Act.triple g (v n)) (Act.triple g w) :=
  ⟨H.1.map _, H.2.1.map _, H.2.2.map _⟩

theorem limit_unique {u v : ℕ → Triple} {w w' : Triple}
    (h : TripleLimit atTop u w) (h' : TripleLimit atTop v w') (he : u =ᶠ[atTop] v) : w = w' := by
  apply TripleLimit.unique (e := v) _ h'
  exact ⟨h.1.congr (he.mono fun _ hv => congrArg Triple.ab hv),
    h.2.1.congr (he.mono fun _ hv => congrArg Triple.bc hv),
    h.2.2.congr (he.mono fun _ hv => congrArg Triple.ca hv)⟩

end BR.Borel
