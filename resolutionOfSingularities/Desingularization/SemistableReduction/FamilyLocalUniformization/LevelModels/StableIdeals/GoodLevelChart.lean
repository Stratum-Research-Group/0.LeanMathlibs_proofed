import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelCharts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureOfStable
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

structure IsGoodLevelChart (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.LogRegularModels.Model kk L.formField) (A₀ : Subalgebra g.vE.integer K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K)
    (B : Subalgebra kk L.formField) : Prop where
  chart : Desingularization.LogRegularModels.IsAffineChart B
  sub : Desingularization.LogRegularModels.spec B ⊆ V
  le : B ≤ L.comapSubalgebra A₀
  loc : ∀ x ∈ L.comapSubalgebra A₀, ∃ a ∈ B, ∃ u ∈ B, u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u
  up : ∀ R : Subalgebra g.vE.integer K, L.comapSubalgebra A₀ ≤ L.comapSubalgebra R → A₀ ≤ R
  alg : ∀ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p' → p'.IsAlgebraicOn B
  rad : ∀ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p' → p'.T ∈ B ∧ p'.T ≠ 0 ∧ ∃ (n : ℕ) (b : L.formField), b ∈ B ∧ L.formUniformizer ^ n = p'.T * b
end

section
variable {kk : Type u} [Field kk]

def ExistsLevelChartOfChart (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) → Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L, ∀ m ∈ A.c.M, ∀ i : m.ι,
    ∃ B, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsGoodLevelChart L D.F.X (m.A i) (m.p i) B ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i), L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B

def ExistsUnitCoverByCharts (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (s : Set (Subalgebra kk L.formField)), s.Finite →
    (∀ B ∈ s, Desingularization.LogRegularModels.IsAffineChart B ∧ Desingularization.LogRegularModels.spec B ⊆ D.F.X) → (∀ R ∈ A.variety, ∃ B ∈ s, L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec B) →
    ∃ h : L.formField, h ≠ 0 ∧ h ∈ L.subfieldIntegers ∧ h⁻¹ ∈ L.subfieldIntegers ∧ (∀ S ∈ D.F.X, h ∈ S) ∧
      ∀ S ∈ D.F.X, Desingularization.LogRegularModels.IsUnitIn S h → ∃ B ∈ s, S ∈ Desingularization.LogRegularModels.spec B

def LevelFrameRestrictsToUnitLocus (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (h : L.formField), h ≠ 0 → h ∈ L.subfieldIntegers → h⁻¹ ∈ L.subfieldIntegers →
    (∀ S ∈ D.F.X, h ∈ S) → ∃ D' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L, D'.F.X = {S | S ∈ D.F.X ∧ Desingularization.LogRegularModels.IsUnitIn S h}
end

def LocalPresentationIsAlgebraicOnAway : Prop :=
  ∀ (kk Ks : Type u) [Field kk] [Field Ks] [Algebra kk Ks] (p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk Ks) (B : Subalgebra kk Ks) (h : Ks),
    p.IsAlgebraicOn B → h ∈ B → h ≠ 0 → p.τ h = C h → p.IsAlgebraicOn (Desingularization.SemistableReduction.BirationalAlgebra.away B h)

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem expand_eq_C_of_mem_subfieldIntegers {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') {y : L.formField}
    (hy : y ∈ L.subfieldIntegers) : p'.τ y = C y := by
  obtain ⟨x, -, -, hx⟩ := hy
  obtain ⟨hN, -, -, hτ⟩ := h
  have h0 : p.τ (L.incl y) = C (L.incl y) := by
    rw [hx, p.τ.commutes, MvPowerSeries.algebraMap_apply]
  ext d
  apply L.incl.injective
  rw [hτ, h0, coeff_C, coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have h1 : Finsupp.equivMapDomain (finCongr hN) d ≠ 0 := by
      intro h2; apply hd; ext i; have := congrArg (fun e => e (finCongr hN i)) h2; simpa using this
    simp [hd, h1]

theorem mem_comapSubalgebra_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (hy : y ∈ L.subfieldIntegers) : y ∈ L.comapSubalgebra R := by
  obtain ⟨x, -, hx1, hx⟩ := hy
  show L.incl y ∈ R
  rw [hx]; exact R.algebraMap_mem (⟨x, hx1⟩ : g.vE.integer)

theorem mul_mem_subfieldIntegers {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {y z : L.formField} (hy : y ∈ L.subfieldIntegers) (hz : z ∈ L.subfieldIntegers) : y * z ∈ L.subfieldIntegers := by
  obtain ⟨x, hxE, hx1, hx⟩ := hy
  obtain ⟨w, hwE, hw1, hw⟩ := hz
  exact ⟨x * w, L.E.mul_mem hxE hwE, by rw [map_mul]; exact mul_le_one' hx1 hw1, by rw [map_mul, map_mul, hx, hw]⟩

theorem one_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : (1 : L.formField) ∈ L.subfieldIntegers := ⟨1, L.E.one_mem, by simp, by simp⟩
end

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem exists_eq_mul_of_mem_pullback_principalIdeal {W : Desingularization.LogRegularModels.Model kk Ks} {ϖ : Ks} {S : Subalgebra kk Ks} {x : Ks}
    (hx : x ∈ Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) S) : ∃ s ∈ S, x = ϖ * s := by
  refine Submodule.span_induction (p := fun f _ => ∃ s ∈ S, f = ϖ * s) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨R', -, hdom, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a, hdom.1 a.2, by simp [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  · exact ⟨0, S.zero_mem, by simp⟩
  · rintro x y - - ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, S.add_mem hs ht, by ring⟩
  · rintro r x - ⟨s, hs, rfl⟩
    exact ⟨r * s, S.mul_mem r.2 hs, by simp [Subalgebra.smul_def, smul_eq_mul]; ring⟩

theorem normalizedBlowup_congr {W : Desingularization.LogRegularModels.Model kk Ks} {J J' : Desingularization.LogRegularModels.IdealSheaf kk Ks} (h : ∀ R ∈ W, J R = J' R) :
    Desingularization.LogRegularModels.normalizedBlowup W J = Desingularization.LogRegularModels.normalizedBlowup W J' := by
  ext R'
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hR', hd⟩
    exact ⟨R, hR, j, by rwa [← h R hR], hj0, A, by rw [hA, h R hR], hR', hd⟩
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hR', hd⟩
    exact ⟨R, hR, j, by rwa [h R hR], hj0, A, by rw [hA, h R hR], hR', hd⟩

theorem isUnitIn_of_isUnitIn_mul {S : Subalgebra kk Ks} {a b : Ks} (ha : a ∈ S) (hb : b ∈ S) (h : Desingularization.LogRegularModels.IsUnitIn S (a * b)) :
    Desingularization.LogRegularModels.IsUnitIn S a := by
  obtain ⟨-, h0, hi⟩ := h
  refine ⟨ha, left_ne_zero_of_mul h0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm b, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]
  rw [this]; exact S.mul_mem hb hi
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem LevelFrame.space_eq_spreadOut {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk)
    (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) : D.F.X = D.spr.𝒳 := by
  obtain ⟨-, hid, -, hdn, hX⟩ := D.sp
  have hone : ∀ R ∈ D.spr.𝒳, D.𝔰 R = Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R := by
    intro R hR
    obtain ⟨C, hC, hRC, hCX⟩ := hV.pt D.spr.var hR
    obtain ⟨T, -, hTC, -, hT⟩ := hid C hC hCX
    have hCR : C ≤ R := (hB.spec_iff.1 hRC).2.1
    have h1 : (1 : L.formField) ∈ D.𝔰 R := by
      by_cases hu : Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer
      · exact hdn.2 R hR hu
      · obtain ⟨R₀, hR₀, -, rfl⟩ := D.spr.vert R hR ⟨D.spr.pin R hR, hu⟩
        rw [(hdn.1 R₀ hR₀).2]
        show L.incl 1 ∈ R₀
        rw [map_one]; exact R₀.one_mem
    rw [hT R hRC] at h1 ⊢
    ext x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun x _ => x ∈ R) ?_ R.zero_mem (fun _ _ _ _ => R.add_mem) ?_ hx
      · intro y hy; exact hCR (hTC hy)
      · intro r y _ hy; rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy
    · intro hx
      have := Submodule.smul_mem (Submodule.span R T) (⟨x, hx⟩ : R) h1
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  rw [hX, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_congr hone]
  exact Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.UnitIdealBlowup.normalizedBlowup_oneIdeal hB hV hI hN D.spr.var hid

theorem LevelFrame.verticalPointsAreLevelForms {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk)
    (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) : D.VerticalPointsAreLevelForms := by
  intro S hS hv
  rw [D.space_eq_spreadOut hB hV hI hN] at hS
  have hpis : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S := by
    rcases hv with h | h
    · exact h
    · refine ⟨D.spr.pin S hS, fun hu => h ?_⟩
      have hm : L.formUniformizer ∈ Desingularization.LogRegularModels.pullback D.F.X D.F.π S := by
        apply Submodule.subset_span
        refine ⟨S, by rw [D.space_eq_spreadOut hB hV hI hN]; exact hS, ⟨le_rfl, subset_rfl⟩, ?_⟩
        rw [D.hπ]; exact Submodule.subset_span rfl
      have := Submodule.smul_mem _ (⟨_, hu.2.2⟩ : S) hm
      rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
  obtain ⟨R, hR, hVR, rfl⟩ := D.spr.vert S hS hpis
  exact ⟨R, hR, hVR, D.spr.lev R hR hVR, rfl⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
