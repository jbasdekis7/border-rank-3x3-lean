import SCCut

namespace BR.SC

theorem nonflat (a b : ℂ) (hn : (a,b) ≠ (0,0)) :
    ¬ (hval a b 0 = hval a b 1 ∧ hval a b 1 = hval a b 2) := by
  rintro ⟨h,k⟩
  change a = b-a at h
  change b-a = -b at k
  apply hn
  apply Prod.ext
  · change a = 0
    linear_combination (2/3 : ℂ)*h + (1/3 : ℂ)*k
  · change b = 0
    linear_combination (1/3 : ℂ)*h + (2/3 : ℂ)*k

theorem stratum_values (a b : ℂ) (hn : (a,b) ≠ (0,0)) (i j : D) :
    color (stratumOf a b) i = color (stratumOf a b) j ↔ hval a b i = hval a b j := by
  classical
  have h01 : b = 2*a ↔ hval a b 0 = hval a b 1 := by
    change b = 2*a ↔ a=b-a
    constructor <;> intro h <;> linear_combination -h
  have h12 : a = 2*b ↔ hval a b 1 = hval a b 2 := by
    change a = 2*b ↔ b-a= -b
    constructor <;> intro h <;> linear_combination -h
  have h02 : a = -b ↔ hval a b 0 = hval a b 2 := Iff.rfl
  have hn' := nonflat a b hn
  unfold stratumOf
  simp only [h01,h12,h02]
  clear h01 h12 h02
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    first | exact iff_of_true (by decide) (by grind only) | exact iff_of_false (by decide) (by grind only)

theorem restriction_comp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : M →ₗ[ℂ] (D → ℂ)) (J : Finset D) (w : M →ₗ[ℂ] (J → ℂ))
    (hw : ∀ x j, w x j = u x j) :
    LinearMap.range (restriction (LinearMap.range u) J) = LinearMap.range w := by
  ext v
  constructor
  · rintro ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨x,funext (hw x)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨u x,⟨x,rfl⟩⟩,(funext (hw x)).symm⟩

theorem constant_dim {ι : Type*} [Nonempty ι] :
    Module.finrank ℂ (LinearMap.range (constantMap ι)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (f := constantMap ι) (fun _ _ he => congrFun he (Classical.arbitrary ι))]
  exact Module.finrank_self ℂ

theorem affine_inj {ι : Type*} {h : ι → ℂ} {i j : ι} (hne : h i ≠ h j) :
    Function.Injective (affineMap h) := by
  intro u v e
  have hi := congrFun e i
  have hj := congrFun e j
  change u.1 + u.2*h i = v.1 + v.2*h i at hi
  change u.1 + u.2*h j = v.1 + v.2*h j at hj
  have mul : (u.2 - v.2) * (h i - h j) = 0 := by linear_combination hi-hj
  have h2 : u.2 = v.2 := sub_eq_zero.mp (mul_eq_zero.mp mul |>.resolve_right (sub_ne_zero.mpr hne))
  exact Prod.ext (add_right_cancel (h2 ▸ hi)) h2

theorem affine_dim {γ : Type*} [DecidableEq γ] {h : D → ℂ} {c : D → γ} (hc : ∀ i j, c i = c j ↔ h i = h j)
    (J : Finset D) (hn : J.Nonempty) :
    Module.finrank ℂ (LinearMap.range (affineMap (fun i : J => h i))) =
      min 2 (J.image c).card := by
  classical
  obtain ⟨i,hi⟩ := hn
  let _ : Nonempty J := ⟨⟨i,hi⟩⟩
  by_cases hs : (J.image c).card ≤ 1
  · have hc1 : (J.image c).card = 1 :=
      le_antisymm hs (Finset.one_le_card.mpr ⟨c i, Finset.mem_image_of_mem c hi⟩)
    have hconst (j : J) : h j = h i := (hc _ _).mp
      (Finset.card_le_one.mp hs _ (Finset.mem_image_of_mem c j.2) _ (Finset.mem_image_of_mem c hi))
    have hr : LinearMap.range (affineMap (fun j : J => h j)) = LinearMap.range (constantMap J) := by
      ext w
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u.1+u.2*h i, funext fun j => by simp [affineMap,constantMap,hconst]⟩
      · rintro ⟨u,rfl⟩
        exact ⟨(u,0), funext fun j => by simp [affineMap,constantMap]⟩
    rw [hr,constant_dim,hc1]
    decide
  · obtain ⟨u,v,hu,hv,hne⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hs)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hinj := affine_inj (h := fun x : J => h x) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)
      (fun he => hne ((hc i j).mpr he))
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
    omega

noncomputable def projDim (S : Submodule ℂ (D → ℂ)) (J : Finset D) : Nat :=
  Module.finrank ℂ (LinearMap.range (restriction S J))

open scoped Classical in
theorem line_rank (a b : ℂ) (J : Finset D) :
    projDim (LinearMap.range (affineMap (hval a b))) J = min 2 (J.image (hval a b)).card := by
  classical
  unfold projDim
  by_cases hn : J.Nonempty
  · rw [restriction_comp (affineMap (hval a b)) J (affineMap (fun i : J => hval a b i)) (fun _ _ => rfl)]
    exact affine_dim (fun _ _ => Iff.rfl) J hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    have hle := Submodule.finrank_le (LinearMap.range (restriction (LinearMap.range (affineMap (hval a b))) ∅))
    rw [Module.finrank_pi,Fintype.card_coe,Finset.card_empty] at hle
    simpa only [Finset.image_empty,Finset.card_empty,Nat.min_zero] using Nat.eq_zero_of_le_zero hle

theorem diag_rankOn (p : Code) (a b : ℂ) (v : Valid p a b) (J : Finset D) :
    Module.finrank ℂ (LinearMap.range (restriction (codeCell p a b).diag J)) = rankOn p J := by
  classical
  by_cases hJ : J.Nonempty
  · by_cases h0 : p.dim = 0
    · have he : (codeCell p a b).diag = LinearMap.range (constantMap D) := by
        simp only [codeCell,if_pos h0]
      change projDim _ J = _
      rw [he,rankOn,if_pos h0,projDim]
      rw [restriction_comp (constantMap D) J (constantMap J) (fun _ _ => rfl)]
      let _ : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
      rw [constant_dim, Nat.min_eq_left (Finset.one_le_card.mpr hJ)]
    · by_cases h1 : p.dim = 1
      · obtain ⟨hn,hs⟩ := v h1
        have he : (codeCell p a b).diag = LinearMap.range (affineMap (hval a b)) := by
          simp only [codeCell,if_neg h0,if_pos h1]
        change projDim _ J = _
        rw [he,rankOn,if_neg h0,if_pos h1,projDim]
        rw [restriction_comp (affineMap (hval a b)) J (affineMap (fun j : J => hval a b j)) (fun _ _ => rfl), hs]
        exact affine_dim (stratum_values a b hn) J hJ
      · have he : (codeCell p a b).diag = ⊤ := by simp only [codeCell,if_neg h0,if_neg h1]
        change projDim _ J = _
        rw [he,rankOn,if_neg h0,if_neg h1,projDim]
        have sur : Function.Surjective (restriction ⊤ J) := by
          intro w
          refine ⟨⟨fun i => if hi : i ∈ J then w ⟨i,hi⟩ else 0, trivial⟩, ?_⟩
          funext j
          simp [restriction,j.2]
        rw [LinearMap.range_eq_top.mpr sur,finrank_top, Module.finrank_pi,Fintype.card_coe]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    have hle := Submodule.finrank_le (LinearMap.range (restriction (codeCell p a b).diag ∅))
    rw [Module.finrank_pi,Fintype.card_coe,Finset.card_empty] at hle
    simp [Nat.eq_zero_of_le_zero hle,rankOn]

structure Law (rev : Bool) (p : Code) (cell : Cell) : Prop where
  roots : cell.root = root rev p
  dimension : Module.finrank ℂ cell.diag = 1 + p.dim.val
  proj : ∀ J, Module.finrank ℂ (LinearMap.range (restriction cell.diag J)) = rankOn p J

theorem codeLaw (rev : Bool) (p : Code) (a b : ℂ) (hv : Valid p a b) :
    Law rev p (orient rev (codeCell p a b)) := by
  refine ⟨orient_root .., ?_, ?_⟩
  · rw [orient_diag]
    have hi : Function.Injective (restriction (codeCell p a b).diag Finset.univ) := by
      intro u w eq
      exact Subtype.ext (funext fun j => congrFun eq ⟨j,Finset.mem_univ _⟩)
    have h := diag_rankOn p a b hv Finset.univ
    rw [LinearMap.finrank_range_of_inj hi] at h
    rw [h]
    have hall : ∀ (d : Fin 3) (s : Fin 4), rankOn ⟨0,d,s⟩ Finset.univ = 1+d.val := by decide
    exact hall p.dim p.stratum
  · intro J
    rw [orient_diag]
    exact diag_rankOn p a b hv J

end BR.SC
