import BRCore

open Filter Set Matrix Topology

namespace BR.Generic

abbrev L := Fin 16
abbrev Family := L → I → ℂ

def pair (a b : Family) (l : L) : P := fun p q => a l p * b l q

def cube (a b c : Family) (l : L) : T := fun p q r => a l p * b l q * c l r

def IndepPair (a b : Family) : Prop :=
  LinearIndependent ℂ (pair a b) ∧ LinearIndependent ℂ (cube a b a) ∧
    LinearIndependent ℂ (cube a b b)

def Indep (a b c : Family) : Prop :=
  IndepPair a b ∧ IndepPair b c ∧ IndepPair c a ∧ LinearIndependent ℂ (cube a b c)

private def embedLabel (n : ℕ) : I :=
  (⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

private def labelA (l : L) : I := embedLabel (l.val / 4)
private def labelB (l : L) : I := embedLabel (l.val % 4)
private def labelC (l : L) : I := embedLabel ((l.val / 4 + l.val % 4) % 4)

private theorem labelsAB : Function.Injective (fun l => (labelA l, labelB l)) := by
  intro i j
  decide +revert

private theorem labelsBC : Function.Injective (fun l => (labelB l, labelC l)) := by
  intro i j
  decide +revert

private theorem labelsCA : Function.Injective (fun l => (labelC l, labelA l)) := by
  intro i j
  decide +revert

noncomputable def interpolate (f : Family) (u : L → I) (l : L) (p : I) : Polynomial ℂ :=
  (1 - Polynomial.X) * Polynomial.C (f l p) +
    Polynomial.X * Polynomial.C (if u l = p then 1 else 0)

noncomputable def along (f : Family) (u : L → I) (z : ℂ) (l : L) (p : I) : ℂ :=
  (interpolate f u l p).eval z

@[simp] theorem along_zero (f : Family) (u : L → I) : along f u 0 = f := by
  funext l p
  by_cases h : u l = p <;> simp [along, interpolate, h]

private theorem endpoint_pair (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) (r s : L) :
    (if u s = u r then (1 : ℂ) else 0) * (if v s = v r then 1 else 0) =
      (1 : Matrix L L ℂ) r s := by
  by_cases h : r = s
  · simp [h, Matrix.one_apply]
  · by_cases hu : u s = u r
    · have hv : v s ≠ v r := fun e => h (hinj (Prod.ext hu e)).symm
      simp [h, hv]
    · simp [h, hu]

private theorem indep_near {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : ℂ → L → E) (read : E →ₗ[ℂ] (L → ℂ)) (m : Matrix L L (Polynomial ℂ))
    (heval : ∀ z r s, (m r s).eval z = read (f z s) r)
    (hunit : ∀ r s, (m r s).eval 1 = (1 : Matrix L L ℂ) r s) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (f z) := by
  have hM : m.map (Polynomial.eval 1) = 1 := Matrix.ext hunit
  have eval_det (z : ℂ) : m.det.eval z = (m.map (Polynomial.eval z)).det :=
    (Polynomial.evalRingHom z).map_det m
  have hp : m.det.eval 1 ≠ 0 := by
    rw [eval_det, hM, Matrix.det_one]
    exact one_ne_zero
  have hpoly : m.det ≠ 0 := fun h => hp (by simp [h])
  have ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), m.det.eval z ≠ 0 :=
    nhdsNE_le_cofinite (0 : ℂ) (m.det.finite_setOfPred_isRoot hpoly).compl_mem_cofinite
  filter_upwards [ha] with z hz
  have hdet : (m.map (Polynomial.eval z)).det ≠ 0 := by
    rwa [← eval_det]
  apply LinearIndependent.of_comp read
  have heq : read ∘ f z = (m.map (Polynomial.eval z)).col := by
    funext s r
    exact (heval z r s).symm
  rw [heq]
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

private def readPair (u v : L → I) : P →ₗ[ℂ] (L → ℂ) where
  toFun t r := t (u r) (v r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def readCube (u v w : L → I) : T →ₗ[ℂ] (L → ℂ) where
  toFun t r := t (u r) (v r) (w r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pair_near (a b : Family) (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (pair (along a u z) (along b v z)) := by
  let m : Matrix L L (Polynomial ℂ) := fun r s =>
    interpolate a u s (u r) * interpolate b v s (v r)
  apply indep_near _ (readPair u v) m
  · intro z r s
    exact Polynomial.eval_mul
  · intro r s
    simp only [m, interpolate, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, one_mul,
      zero_add]
    exact endpoint_pair u v hinj r s

private theorem cube_near (a b c : Family) (u v w : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      LinearIndependent ℂ (cube (along a u z) (along b v z) (along c w z)) := by
  let m : Matrix L L (Polynomial ℂ) := fun r s =>
    interpolate a u s (u r) * interpolate b v s (v r) * interpolate c w s (w r)
  apply indep_near _ (readCube u v w) m
  · intro z r s
    simp only [m, Polynomial.eval_mul]
    rfl
  · intro r s
    simp only [m, interpolate, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, one_mul,
      zero_add, endpoint_pair u v hinj]
    by_cases h : r = s <;> simp [Matrix.one_apply, h]

private theorem indepPair_near (a b : Family) (u v : L → I)
    (hinj : Function.Injective (fun l => (u l, v l))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), IndepPair (along a u z) (along b v z) := by
  exact (pair_near a b u v hinj).and
    ((cube_near a b a u v u hinj).and (cube_near a b b u v v hinj))

noncomputable def varyA (a : Family) := along a labelA
noncomputable def varyB (b : Family) := along b labelB
noncomputable def varyC (c : Family) := along c labelC

theorem indep_near_origin (a b c : Family) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Indep (varyA a z) (varyB b z) (varyC c z) := by
  exact (indepPair_near a b labelA labelB labelsAB).and
    ((indepPair_near b c labelB labelC labelsBC).and
      ((indepPair_near c a labelC labelA labelsCA).and
        (cube_near a b c labelA labelB labelC labelsAB)))

end BR.Generic
