import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLevelChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem list_prod_induction {M : Type*} [CommMonoid M] (P : M → Prop) (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (l : List M) (hl : ∀ x ∈ l, P x) : P l.prod := by
  induction l with
  | nil => simpa using h1
  | cons a l ih =>
    rw [List.prod_cons]
    exact hm _ _ (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem isUnitIn_of_isUnitIn_prod {S : Subalgebra kk Ks} (l : List Ks) (hl : ∀ y ∈ l, y ∈ S) (h : Desingularization.LogRegularModels.IsUnitIn S l.prod) :
    ∀ x ∈ l, Desingularization.LogRegularModels.IsUnitIn S x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx
    rw [List.prod_cons] at h
    have hlS : l.prod ∈ S := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.list_prod_induction (· ∈ S) S.one_mem (fun a b ha hb => S.mul_mem ha hb) l
      (fun y hy => hl y (by simp [hy]))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_isUnitIn_mul (hl _ (by simp)) hlS h
    · exact ih (fun y hy => hl y (by simp [hy])) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_isUnitIn_mul hlS (hl a (by simp)) (by rwa [mul_comm])) x hx
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem existsLevelCharts_of_presAlgLocalizes (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk)
    (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g) (hAL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalPresentationIsAlgebraicOnAway.{u}) (hCS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsUnitCoverByCharts g) (hSh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrameRestrictsToUnitLocus g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g := by
  intro A hne
  obtain ⟨L₀, hL₀⟩ := hCL A hne
  refine ⟨L₀, fun L hL hD => ?_⟩
  obtain ⟨D₀⟩ := hD
  have hch := hL₀ L hL D₀
  choose B₀ hB₀ hB₀R using hch
  have hsh : ∀ m (hm : m ∈ A.c.M), ∃ h : L.formField, h ≠ 0 ∧ h ∈ L.subfieldIntegers ∧ h⁻¹ ∈ L.subfieldIntegers ∧ (∀ S ∈ D₀.F.X, h ∈ S) ∧
      ∀ S ∈ D₀.F.X, Desingularization.LogRegularModels.IsUnitIn S h → ∃ i, S ∈ Desingularization.LogRegularModels.spec (B₀ m hm i) := by
    intro m hm
    have := m.fin
    obtain ⟨h, h0, h1, h2, h3, h4⟩ := hCS A L D₀ (Set.range (B₀ m hm)) (Set.finite_range _)
      (by rintro _ ⟨i, rfl⟩; exact ⟨(hB₀ m hm i).chart, (hB₀ m hm i).sub⟩)
      (fun R hR => by obtain ⟨i, hi⟩ := m.cover R hR; exact ⟨_, ⟨i, rfl⟩, hB₀R m hm i R hi⟩)
    exact ⟨h, h0, h1, h2, h3, fun S hS hU => by obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h4 S hS hU; exact ⟨i, hi⟩⟩
  choose hh hh0 hh1 hh2 hh3 hh4 using hsh
  have hQ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.list_prod_induction (fun y : L.formField => y ≠ 0 ∧ y ∈ L.subfieldIntegers ∧ y⁻¹ ∈ L.subfieldIntegers ∧ ∀ S ∈ D₀.F.X, y ∈ S)
    ⟨one_ne_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_subfieldIntegers L, by rw [inv_one]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_subfieldIntegers L, fun S _ => S.one_mem⟩
    (by
      rintro a b ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      exact ⟨mul_ne_zero a0 b0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_subfieldIntegers a1 b1, by rw [mul_inv]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_subfieldIntegers a2 b2,
        fun S hS => S.mul_mem (a3 S hS) (b3 S hS)⟩)
    (A.c.M.attach.map fun x => hh x.1 x.2)
    (by
      intro y hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨hh0 x.1 x.2, hh1 x.1 x.2, hh2 x.1 x.2, hh3 x.1 x.2⟩)
  set H : L.formField := (A.c.M.attach.map fun x => hh x.1 x.2).prod with hHdef
  obtain ⟨H0, H1, H2, H3⟩ := hQ
  have hHu : ∀ S ∈ D₀.F.X, Desingularization.LogRegularModels.IsUnitIn S H → ∀ m (hm : m ∈ A.c.M), Desingularization.LogRegularModels.IsUnitIn S (hh m hm) := by
    intro S hS hU m hm
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_isUnitIn_prod _ ?_ hU _ (List.mem_map.2 ⟨⟨m, hm⟩, List.mem_attach _ _, rfl⟩)
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact hh3 x.1 x.2 S hS
  obtain ⟨D, hDX⟩ := hSh A L D₀ H H0 H1 H2 H3
  have hVD := D.verticalPointsAreLevelForms hB hV hI hN
  have hXD : ∀ R ∈ A.variety, L.comapSubalgebra R ∈ D.F.X := fun R hR => by rw [D.space_eq_spreadOut hB hV hI hN]; exact D.spr.sub R hR
  have hpin : ∀ S ∈ D.F.X, L.formUniformizer ∈ S := fun S hS => by rw [D.space_eq_spreadOut hB hV hI hN] at hS; exact D.spr.pin S hS
  have hlocD : ∀ S ∈ D.F.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := fun S hS => by
    obtain ⟨C, -, hSC, -⟩ := hV.pt D.F.var hS; exact (hB.spec_iff.1 hSC).1
  have hlocA : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := fun R hR => by
    obtain ⟨C, -, hRC, -⟩ := hVS.pt A.F.var hR; exact (hBS.spec_iff.1 hRC).1
  refine ⟨D, hVD, fun m hm => ⟨?_⟩⟩
  have G := hB₀ m hm
  have HB : ∀ i, H ∈ B₀ m hm i := fun i => hB.mem_local.2 fun R hR => H3 R ((G i).sub hR)
  have hac := fun i => hB.away_chart (G i).chart (HB i) H0
  have hBB : ∀ i, B₀ m hm i ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H := fun i x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : ∀ i (R : Subalgebra g.vE.integer A.K), B₀ m hm i ≤ L.comapSubalgebra R → m.A i ≤ R := fun i R h =>
    (G i).up R (fun x hx => by
      obtain ⟨a, ha, u, -, -, hu', rfl⟩ := (G i).loc x hx
      rw [div_eq_mul_inv]; exact (L.comapSubalgebra R).mul_mem (h ha) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L R hu'))
  have hawle : ∀ i (R : Subalgebra g.vE.integer A.K), m.A i ≤ R → Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H ≤ L.comapSubalgebra R :=
    fun i R h => Algebra.adjoin_le (by
      rintro x (hx | hx)
      · exact (show L.incl x ∈ R from h ((G i).le hx))
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L R H2)
  have hsub : ∀ i, Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H) ⊆ D.F.X := fun i S hS => by
    rw [(hac i).2] at hS; rw [hDX]; exact ⟨(G i).sub hS.1, hS.2⟩
  exact
  { B := fun i => Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H
    chart := fun i => ⟨(hac i).1, hsub i⟩
    alg := fun i p' hp' => hAL kk L.formField p' _ H ((G i).alg p' hp') (HB i) H0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_eq_C_of_mem_subfieldIntegers hp' H1)
    rad := fun i p' hp' S hS => by
      obtain ⟨hT, hT0, n, b, hb, heq⟩ := (G i).rad p' hp'
      have hBS' : Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H ≤ S := (hB.spec_iff.1 hS).2.1
      refine ⟨hBS' (hBB i hT), hT0, fun x hx => ?_⟩
      rw [D.hπ] at hx
      obtain ⟨s, hs, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_mul_of_mem_pullback_principalIdeal hx
      refine ⟨S.mul_mem (hpin S (hsub i hS)) hs, n, ?_⟩
      rw [mul_pow, heq]
      refine Submodule.mem_span_singleton.2 ⟨⟨b * s ^ n, S.mul_mem (hBS' (hBB i hb)) (S.pow_mem hs n)⟩, ?_⟩
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    cover := fun S hS => by
      rw [hDX] at hS
      obtain ⟨i, hi⟩ := hh4 m hm S hS.1 (hHu S hS.1 hS.2 m hm)
      exact ⟨i, by rw [(hac i).2]; exact ⟨hi, hS.2⟩⟩
    at_iff := fun S hS R₀ hR₀ hdom i => by
      have hS0 : S = L.comapSubalgebra R₀ := hV.dom_eq D.F.var hS (hXD R₀ hR₀) (hlocD S hS) ⟨le_rfl, subset_rfl⟩ hdom
      subst hS0
      constructor
      · rintro ⟨S₀, hS₀, hd⟩
        have h1 : Desingularization.SemistableReduction.BirationalAlgebra.away (B₀ m hm i) H ≤ L.comapSubalgebra R₀ := le_trans (hB.spec_iff.1 hS₀).2.1 hd.1
        obtain ⟨R', ⟨hR', hd'⟩, -⟩ := hBS.centre (hlocA R₀ hR₀) (hle i R₀ (le_trans (hBB i) h1))
        exact ⟨R', hR', hd'⟩
      · rintro ⟨R', hR', hd⟩
        have h2 : m.A i ≤ R₀ := le_trans (hBS.spec_iff.1 hR').2.1 hd.1
        obtain ⟨S₀, ⟨hS₀, hd'⟩, -⟩ := hB.centre (hlocD _ hS) (hawle i R₀ h2)
        exact ⟨S₀, hS₀, hd'⟩
    vert := fun i l S hS hv => by
      obtain ⟨R, hR, -, -, rfl⟩ := hVD S (hsub i hS.1) (Or.inr hv)
      refine ⟨R, ⟨?_, ?_⟩, rfl⟩
      · exact hVS.chart_mem A.F.var (m.chart i).2.1 hR (hle i R (le_trans (hBB i) (hB.spec_iff.1 hS.1).2.1))
      · exact hVS.chart_mem A.F.var (m.chart l).2.1 hR (hle l R (le_trans (hBB l) (hB.spec_iff.1 hS.2).2.1))
    meet := fun i l => ⟨⊤, hBS.top (m.chart i).1.2.1, hBS.top (m.chart l).1.2.1⟩
    sep := fun S hS i S₀ hS₀ hd => hV.dom_eq D.F.var hS (hsub i hS₀) (hlocD S hS) ⟨le_rfl, subset_rfl⟩ hd }

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
