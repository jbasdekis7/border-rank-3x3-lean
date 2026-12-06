import BRActionElementary
import GridWeights

namespace BR.Act
noncomputable section

private theorem mem_of_fixed_plane {g : G} {E : Plane} (h : plane g E = E)
    {x : P} (hx : x ∈ E) : pair g x ∈ E :=
  h ▸ (show pair g x ∈ plane g E from ⟨x,hx,rfl⟩)

theorem gridFixed {E : Plane}
    (hd : ∀ (n i : D) (t : ℂˣ), plane (place n (scale i t)) E = E)
    (hs : ∀ (n i j : D) (h : i < j) (t : ℂ), plane (place n (shear i j h.ne t)) E = E) :
    BR.Grid.Fixed E := by
  constructor
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 0 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleU i (Units.mk0 t ht) x p q).symm
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 1 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleV i (Units.mk0 t ht) x p q).symm
  · intro i t ht x hx
    convert mem_of_fixed_plane (hd 2 i (Units.mk0 t ht)) hx using 1
    funext p q
    exact (pair_scaleW i (Units.mk0 t ht) x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 0 i j h t) hx using 1
    funext p q
    exact (pair_shearU i j h.ne t x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 1 i j h t) hx using 1
    funext p q
    exact (pair_shearV i j h.ne t x p q).symm
  · intro i j h t x hx
    convert mem_of_fixed_plane (hs 2 i j h t) hx using 1
    funext p q
    exact (pair_shearW i j h.ne t x p q).symm

private theorem rot_all (e : Triple) (u : GL3)
    (h : ∀ n : D, triple (place n u) e = e) (n : D) : triple (place n u) (rot e) = rot e := by
  have hr := congrArg rot (h (n+1))
  rw [rot_triple, rotG_place] at hr
  have hn : n+1+2 = n := by fin_cases n <;> rfl
  simpa only [hn] using hr

theorem triple_gridFixed {e : Triple}
    (hd : ∀ (n i : D) (t : ℂˣ), triple (place n (scale i t)) e = e)
    (hs : ∀ (n i j : D) (h : i < j) (t : ℂ), triple (place n (shear i j h.ne t)) e = e) :
    BR.Grid.Fixed e.ab ∧ BR.Grid.Fixed e.bc ∧ BR.Grid.Fixed e.ca := by
  have ab (v : Triple)
      (d : ∀ (i : D) (t : ℂˣ) (n : D), triple (place n (scale i t)) v = v)
      (s : ∀ (i j : D) (h : i < j) (t : ℂ) (n : D),
        triple (place n (shear i j h.ne t)) v = v) : BR.Grid.Fixed v.ab :=
    gridFixed (fun n i t => congrArg Triple.ab (d i t n))
      (fun n i j h t => congrArg Triple.ab (s i j h t n))
  refine ⟨ab e (fun i t n => hd n i t) (fun i j h t n => hs n i j h t), ?_, ?_⟩
  · exact ab (rot e) (fun i t => rot_all e _ (fun n => hd n i t))
      (fun i j h t => rot_all e _ (fun n => hs n i j h t))
  · exact ab (rot (rot e))
      (fun i t => rot_all _ _ (rot_all e _ (fun n => hd n i t)))
      (fun i j h t => rot_all _ _ (rot_all e _ (fun n => hs n i j h t)))

end
end BR.Act
