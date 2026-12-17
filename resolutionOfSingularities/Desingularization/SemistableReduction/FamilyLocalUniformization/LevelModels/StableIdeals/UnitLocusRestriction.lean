import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLevelChart
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

namespace UnitLocus
section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

def unitLocus (W : Desingularization.LogRegularModels.Model kk Ks) (h : Ks) : Desingularization.LogRegularModels.Model kk Ks := {S | S ∈ W ∧ Desingularization.LogRegularModels.IsUnitIn S h}

theorem mem_of_spec_subset_of_forall_mem (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {W : Desingularization.LogRegularModels.Model kk Ks} {A : Subalgebra kk Ks} {h : Ks}
    (hA : Desingularization.LogRegularModels.spec A ⊆ W) (hreg : ∀ S ∈ W, h ∈ S) : h ∈ A :=
  hB.mem_local.2 fun R hR => hreg R (hA hR)

theorem isNormalVariety_unitLocus (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {W : Desingularization.LogRegularModels.Model kk Ks} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {h : Ks} (h0 : h ≠ 0)
    (hreg : ∀ S ∈ W, h ∈ S) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus W h) := by
  obtain ⟨⟨s, hs, hne, hch, hWs⟩, hsep⟩ := hW
  have hsub : ∀ C ∈ s, Desingularization.LogRegularModels.spec C ⊆ W := fun C hC S hS => by rw [hWs]; exact Set.mem_biUnion hC hS
  have hac := fun C (hC : C ∈ s) => hB.away_chart (hch C hC) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.mem_of_spec_subset_of_forall_mem hB (hsub C hC) hreg) h0
  refine ⟨⟨(fun C => Desingularization.SemistableReduction.BirationalAlgebra.away C h) '' s, hs.image _, hne.image _, ?_, ?_⟩, fun R hR R' hR' => hsep R hR.1 R' hR'.1⟩
  · rintro _ ⟨C, hC, rfl⟩; exact (hac C hC).1
  · ext S
    constructor
    · rintro ⟨hS, hU⟩
      rw [hWs] at hS
      obtain ⟨C, hC, hSC⟩ := Set.mem_iUnion₂.1 hS
      refine Set.mem_iUnion₂.2 ⟨_, ⟨C, hC, rfl⟩, ?_⟩
      rw [(hac C hC).2]; exact ⟨hSC, hU⟩
    · intro hS
      obtain ⟨_, ⟨C, hC, rfl⟩, hSC⟩ := Set.mem_iUnion₂.1 hS
      rw [(hac C hC).2] at hSC
      exact ⟨hsub C hC hSC.1, hSC.2⟩

theorem isCoveredByInvariantCharts_unitLocus (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading kk Ks j} {W : Desingularization.LogRegularModels.Model kk Ks} (hW : G.IsCoveredByInvariantCharts W)
    {h : Ks} (hh : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G h) (h0 : h ≠ 0) (hreg : ∀ S ∈ W, h ∈ S) : G.IsCoveredByInvariantCharts (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus W h) := by
  rintro R ⟨hR, hU⟩
  obtain ⟨C, hC, hI, hRC, hCW⟩ := hW R hR
  obtain ⟨hC', hsp⟩ := hB.away_chart hC (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.mem_of_spec_subset_of_forall_mem hB hCW hreg) h0
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away C h, hC', Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties.inv_away_of_isHomogeneous G hI hh, by rw [hsp]; exact ⟨hRC, hU⟩, ?_⟩
  rw [hsp]; rintro S ⟨hS, hSU⟩; exact ⟨hCW hS, hSU⟩
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem centerIdeal_eq_oneIdeal {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) :
    ∀ R ∈ D.spr.𝒳, D.𝔰 R = Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R := by
  obtain ⟨-, hid, -, hdn, -⟩ := D.sp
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
end
end UnitLocus

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

def _root_.Desingularization.SemistableReduction.LevelSubrings.SpreadingOut.restrictUnitLocus {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X)
    (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (h : L.formField) (h0 : h ≠ 0) (h1 : h ∈ L.subfieldIntegers) (h2 : h⁻¹ ∈ L.subfieldIntegers) (hreg : ∀ S ∈ spr.𝒳, h ∈ S) :
    Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X where
  𝒳 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus spr.𝒳 h
  var := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.isNormalVariety_unitLocus hB spr.var h0 hreg
  pin := fun S hS => spr.pin S hS.1
  sub := fun R hR => ⟨spr.sub R hR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L R h1, h0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L R h2⟩
  lev := spr.lev
  cov := spr.cov
  vert := fun S hS hp => spr.vert S hS.1 hp
  loc := fun S hS hO => spr.loc S hS.1 hO
  chart := fun A hA hAX hAL => by
    obtain ⟨A', hA', hA'X, hiff⟩ := spr.chart A hA hAX hAL
    obtain ⟨hc, hsp⟩ := hB.away_chart hA' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.mem_of_spec_subset_of_forall_mem hB hA'X hreg) h0
    have hle : Desingularization.SemistableReduction.BirationalAlgebra.away A' h ≤ L.comapSubalgebra A := Algebra.adjoin_le (by
      rintro x (hx | hx)
      · exact (hiff x).2 ⟨x, hx, 1, A'.one_mem, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_subfieldIntegers L, by rw [inv_one]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_subfieldIntegers L, by rw [div_one]⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L A h2)
    refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A' h, hc, by rw [hsp]; rintro S ⟨hS, hU⟩; exact ⟨hA'X hS, hU⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨a, ha, u, hu, hu1, hu2, rfl⟩ := (hiff x).1 hx
      exact ⟨a, Algebra.subset_adjoin (Or.inl ha), u, Algebra.subset_adjoin (Or.inl hu), hu1, hu2, rfl⟩
    · obtain ⟨a, ha, u, -, -, hu2, rfl⟩ := hx
      rw [div_eq_mul_inv]; exact (L.comapSubalgebra A).mul_mem (hle ha) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_comapSubalgebra_of_mem_subfieldIntegers L A hu2)

theorem levelFrameRestrictsToUnitLocus (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrameRestrictsToUnitLocus g := by
  intro A L D h h0 h1 h2 hreg
  have hX := D.space_eq_spreadOut hB hV hI hN
  have hreg' : ∀ S ∈ D.spr.𝒳, h ∈ S := fun S hS => hreg S (by rw [hX]; exact hS)
  have hHom : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous D.F.G h := by
    refine ⟨0, (D.gr 0 h).2 ?_⟩
    obtain ⟨x, -, -, hx⟩ := h1
    rw [hx, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ x A.F.G.one
  let F' : Desingularization.LogRegularModels.TorusInvariantPair kk L.formField A.j :=
    { X := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus D.F.X h
      G := D.F.G
      π := D.F.π
      var := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.isNormalVariety_unitLocus hB D.F.var h0 hreg
      inv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.isCoveredByInvariantCharts_unitLocus hB D.F.inv hHom h0 hreg
      idl := fun C hC hs => D.F.idl C hC (fun S hS => (hs hS).1)
      πinv := fun C hC hIv hs => D.F.πinv C hC hIv (fun S hS => (hs hS).1)
      reg := fun R hR => D.F.reg R hR.1 }
  let spr' := D.spr.restrictUnitLocus hB h h0 h1 h2 hreg'
  obtain ⟨hHor, hid, hcs, hdn, -⟩ := D.sp
  have hid' : Desingularization.LogRegularModels.IsCoherentIdeal spr'.𝒳 D.𝔰 := fun C hC hs => hid C hC (fun S hS => (hs hS).1)
  have hXe : F'.X = Desingularization.LogRegularModels.normalizedBlowup spr'.𝒳 D.𝔰 := by
    have e1 : F'.X = spr'.𝒳 := by
      show Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus D.F.X h = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.unitLocus D.spr.𝒳 h
      rw [hX]
    rw [e1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_congr (by intro R hR; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitLocus.centerIdeal_eq_oneIdeal D hB hV R hR.1)]
    exact (Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.UnitIdealBlowup.normalizedBlowup_oneIdeal hB hV hI hN spr'.var hid').symm
  exact ⟨⟨F', D.hπ, D.gr, D.t, D.isTor, D.tor, spr', D.𝔰,
    ⟨fun S hS hu => hHor S hS.1 hu, hid', fun R hR => hcs R hR.1, ⟨hdn.1, fun S hS hu => hdn.2 S hS.1 hu⟩, hXe⟩⟩, rfl⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
