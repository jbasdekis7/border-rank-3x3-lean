import BRBorelChain
import BRBorelLimits
import BRActionFeasible
import BRLimits

namespace BR

open Filter

def BorelAt (f : D) (e : Triple) : Prop :=
  (∀ i j : D, ∀ h : i < j, ∀ z : ℂ, Act.triple (Act.place f (Act.shear i j h.ne z)) e = e) ∧
  ∀ i : D, ∀ z : ℂˣ, Act.triple (Act.place f (Act.scale i z)) e = e

namespace Borel

theorem one_parameter : CanFix Act.triple Feasible := by
  intro f p e he
  obtain ⟨w, hw⟩ := triple_orbit_limit f p he
  let v (z : ℂ) := Act.triple (place f (p.run z)) e
  have hnat : TripleLimit atTop (fun n : ℕ => v n) w := by
    simpa only [one_mul, add_zero] using hw 1 0 one_ne_zero
  refine ⟨w, feasible_limit hnat (.of_forall fun _ => Act.feasible _ he), ?_, ?_⟩
  · intro s
    obtain ⟨a, b, ha, hs⟩ := op_affine p s
    apply limit_unique (limit_map hnat _) (hw a b ha)
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    change Act.triple (place f (p.run s)) (Act.triple (place f (p.run n)) e) =
      Act.triple (place f (p.run (a*n+b))) e
    rw [← Act.triple_mul, ← place_mul, hs n (by exact_mod_cast hn)]
  · intro k q hq s
    exact limit_unique (limit_map hnat _) hnat (.of_forall fun n => hq n s)

theorem at_iff {e : Triple} {f : D} : BorelAt f e ↔ ∀ p, Fixed Act.triple f p e := by
  constructor
  · intro h p z
    cases p with
    | u02 => exact h.1 0 2 (by decide) z
    | u01 => exact h.1 0 1 (by decide) z
    | u12 => exact h.1 1 2 (by decide) z
    | diag d => exact h.2 d (asUnit z)
  · intro h
    constructor
    · intro i j hij z
      have roots : ∀ a b : D, a < b → (a=0 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) := by decide
      rcases roots i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h .u02 z
      · exact h .u01 z
      · exact h .u12 z
    · intro d z
      simpa only [Op.run, asUnit_coe] using h (.diag d) (z : ℂ)

theorem rotated (f : D) {e : Triple} (h : BorelAt (f+1) e) : BorelAt f (Act.rot e) := by
  apply at_iff.mpr
  intro p z
  have rot_place (g : MatrixUnit) : Act.rotG (place (f+1) g) = place f g := by
    fin_cases f <;> rfl
  simpa only [Act.rot_triple, rot_place] using congrArg Act.rot (at_iff.mp h p z)

end Borel

theorem fix_B_first {e : Triple} (he : Feasible e) (S : Set D) (hS : 0 ∉ S)
    (hfix : ∀ k ∈ S, BorelAt k e) :
    ∃ w : Triple, Feasible w ∧ BorelAt 0 w ∧ ∀ k ∈ S, BorelAt k w := by
  obtain ⟨w, hw, hrest, hnew⟩ := Borel.fixFactor Act.triple Act.triple_mul Feasible
    Borel.one_parameter 0 S hS he (fun k hk => Borel.at_iff.mp (hfix k hk))
  exact ⟨w, hw, Borel.at_iff.mpr hnew, fun k hk => Borel.at_iff.mpr (hrest k hk)⟩

theorem exists_borel_fixed (h : ∃ e : Triple, Feasible e) :
    ∃ w : Triple, Feasible w ∧ ∀ f : D, BorelAt f w := by
  obtain ⟨e, he⟩ := h
  obtain ⟨u, hu, hu0, _⟩ := fix_B_first he ∅ (by simp) (by simp)
  have hu2 : BorelAt 2 (Act.rot u) := Borel.rotated 2 hu0
  obtain ⟨v, hv, hv0, hv2⟩ := fix_B_first (Act.rot_feasible hu) {2} (by decide)
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hu2)
  have hv1 : BorelAt 1 (Act.rot v) := Borel.rotated 1 (hv2 2 rfl)
  have hv2' : BorelAt 2 (Act.rot v) := Borel.rotated 2 hv0
  obtain ⟨w, hw, hw0, hw12⟩ := fix_B_first (Act.rot_feasible hv) {1,2} (by decide)
    (by intro k hk; rcases hk with (rfl | rfl); exacts [hv1, hv2'])
  refine ⟨Act.rot w, Act.rot_feasible hw, fun f => Borel.rotated f ?_⟩
  fin_cases f
  · exact hw12 1 (by decide)
  · exact hw12 2 (by decide)
  · exact hw0

end BR
