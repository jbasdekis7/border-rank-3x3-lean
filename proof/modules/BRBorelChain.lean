import BRBorelAlgebra

namespace BR.Borel

variable {X : Type*} (act : Group3 → X → X)
variable (hm : ∀ g h x, act (g*h) x = act g (act h x))

def Fixed (f : D) (p : Op) (x : X) : Prop := ∀ s, act (place f (p.run s)) x = x

def Factors (S : Set D) (x : X) : Prop := ∀ f ∈ S, ∀ p, Fixed act f p x

include hm in
private theorem exchange {a b c : Group3} {x : X}
    (he : a*b = b*c) (hc : act c x = x) : act a (act b x) = act b x := by
  rw [← hm, he, hm, hc]

include hm in
private theorem exchangeOne {f : D} {a b c : MatrixUnit} {x : X}
    (he : a*b = b*c) (hc : act (place f c) x = x) :
    act (place f a) (act (place f b) x) = act (place f b) x :=
  exchange act hm (by rw [← place_mul, ← place_mul, he]) hc

include hm in
theorem normalized {f : D} {p q : Op} {x : X}
    (hprev : ∀ r : Op, r.level < p.level → Fixed act f r x)
    (hq : q.level < p.level) (t : ℂ) :
    Fixed act f q (act (place f (p.run t)) x) := by
  intro s
  have hfix := hprev q hq
  cases p with
  | u02 => exact False.elim (Nat.not_lt_zero _ hq)
  | u01 =>
    cases q with
    | u02 => exact exchangeOne act hm (shear_swap (i := 0) (j := 2) (k := 0) (l := 1)
        (by decide) (by decide) (by decide) (by decide) s t) (hfix s)
    | u01 | u12 | diag _ => simp [Op.level] at hq
  | u12 =>
    cases q with
    | u02 => exact exchangeOne act hm (shear_swap (i := 0) (j := 2) (k := 1) (l := 2)
        (by decide) (by decide) (by decide) (by decide) s t) (hfix s)
    | u01 =>
      apply exchangeOne act hm (shear_cross s t)
      rw [place_mul, hm]
      exact (congrArg (act (place f (shear 0 2 (by decide) (s*t)))) (hfix s)).trans
        (hprev .u02 (by decide) (s*t))
    | u12 => simp [Op.level] at hq
    | diag d => simp [Op.level] at hq; omega
  | diag d =>
    have hr (i j : D) (hn : i ≠ j) (H : ∀ z, act (place f (shear i j hn z)) x = x) :
        act (place f (shear i j hn s)) (act (place f (scale d (asUnit t))) x) =
          act (place f (scale d (asUnit t))) x :=
      exchangeOne act hm (shear_scale hn d s (asUnit t)) (H _)
    cases q with
    | u02 => exact hr 0 2 (by decide) hfix
    | u01 => exact hr 0 1 (by decide) hfix
    | u12 => exact hr 1 2 (by decide) hfix
    | diag i => exact exchangeOne act hm (scale_swap i d (asUnit s) (asUnit t)) (hfix s)

def CanFix (good : X → Prop) : Prop :=
  ∀ f p x, good x → ∃ w, good w ∧ Fixed act f p w ∧
    ∀ k q, (∀ t, Fixed act k q (act (place f (p.run t)) x)) → Fixed act k q w

include hm in
theorem fixFactor (good : X → Prop) (step : CanFix act good) (f : D) (S : Set D)
    (hf : f ∉ S) {x : X} (hx : good x) (hS : Factors act S x) :
    ∃ w, good w ∧ Factors act S w ∧ ∀ p, Fixed act f p w := by
  have aux (n : ℕ) (hn : n ≤ 6) :
      ∃ w, good w ∧ Factors act S w ∧ ∀ p : Op, p.level < n → Fixed act f p w := by
    induction n with
    | zero => exact ⟨x, hx, hS, fun p h => False.elim (Nat.not_lt_zero p.level h)⟩
    | succ n ih =>
      obtain ⟨v, hv, hVS, hV⟩ := ih (by omega)
      obtain ⟨p, hp⟩ := has_level n (by omega)
      obtain ⟨w, hw, hwp, hkeep⟩ := step f p v hv
      refine ⟨w, hw, ?_, ?_⟩
      · intro k hk q
        apply hkeep
        intro t s
        have hfk : f ≠ k := fun e => hf (e ▸ hk)
        exact exchange act hm (place_swap hfk (p.run t) (q.run s)) (hVS k hk q s)
      · intro q hq
        by_cases h : q.level = p.level
        · exact level_inj h ▸ hwp
        · apply hkeep
          exact normalized act hm (fun r hr => hV r (hp ▸ hr)) (by omega)
  obtain ⟨w, hw, hrest, H⟩ := aux 6 (by decide)
  exact ⟨w, hw, hrest, fun q => H q (level_lt q)⟩

end BR.Borel
