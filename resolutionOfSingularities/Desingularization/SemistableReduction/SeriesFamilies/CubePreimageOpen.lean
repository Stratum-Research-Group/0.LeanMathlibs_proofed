import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousGeneratorsPullback
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace CubePreimageInvariantOpen
theorem isOpenIn_self {k K : Type u} [Field k] [Field K] [Algebra k K] (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, h1, h2⟩ := hV.pt hW hR
    exact ⟨A, hA, h1, h2⟩⟩
end CubePreimageInvariantOpen

open Desingularization.SemistableReduction.BallFamilies.CubePreimageInvariantOpen

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubePreimageInvariantOpen (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup k) (hQP : CubePullbackIdeals k) : CubePreimageInvariantOpen k := by
  intro A B i ι _ v N hc s V hs hVo hVi J' hJ' V'
  have hQV : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨σ, hσ⟩ := hc.wt
  have hhom : ∀ f, IsHomogeneous A.F.G f → IsHomogeneous B.F.G (i f) := by
    rintro f ⟨l, hf⟩
    exact ⟨_, by simpa using hσ l 0 f hf⟩
  have hvh : ∀ a, IsHomogeneous B.F.G (v a) := by
    classical
    intro a
    have := hσ 0 (Pi.single a 1) 1 A.F.G.one
    rw [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [hb]),
      Pi.single_eq_same, zpow_one] at this
    exact ⟨_, this⟩
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨hYv, -, -, hYi⟩ := hN.var hXv hs.1
  have hYinv := hYi A.F.G A.F.inv hs.2.1
  have hXe : B.space = cubeExtensionSpace i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨-, hPs⟩ := hQP i ι v N A.F hQV A.pp
  obtain ⟨hPi, -, hPG⟩ := hPs s hs.1
  obtain ⟨-, hPinv⟩ := hPG B.F.G hhom hvh
  have hPinv' := hPinv hs.2.1
  rw [← hXe] at hPi hPinv'
  have hBv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hMi : Desingularization.LogRegularModels.IsCoherentIdeal B.space (mulIdeal (pullAlong i A.space s) J') := (hI.ops hPi hJ'.1).1
  have hMinv : B.F.G.IsInvariantIdeal B.space (mulIdeal (pullAlong i A.space s) J') := (hI.ops_inv hPi hPinv' hJ'.2.1).1
  obtain ⟨hWv, -, -, hWi⟩ := hN.var hBv hMi
  have hWinv := hWi B.F.G B.F.inv hMinv
  have hdom : ∀ z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J'), ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.Dominates z (y.map i) := by
    intro z hz
    obtain ⟨hW1v, hW1m, -, -⟩ := hN.var hBv hPi
    have hJ1 := (hI.pull_idl hBv (isOpenIn_self hV hW1v) hW1m.1 hJ'.1).1
    rw [(hN2.mul hBv hPi hJ'.1).1] at hz
    obtain ⟨-, hm, -, -⟩ := hN.var hW1v hJ1
    obtain ⟨z', hz', hdz⟩ := hm.1 z hz
    rw [hXe] at hz'
    obtain ⟨y, hy, hdy, -⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F hQV A.pp s hs z' hz'
    exact ⟨y, hy, dominates_trans hdz hdy⟩
  by_cases hne : V.Nonempty
  swap
  · refine ⟨⟨fun z hz => hz.1, fun z hz => ?_⟩, fun z hz => ?_⟩ <;>
      obtain ⟨y, hy, -⟩ := hz.2 <;> exact absurd ⟨y, hy⟩ hne
  set Iy : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R => {f | f ∈ R ∧ ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, R ≤ R' → R' ∉ V → f ∈ Desingularization.LogRegularModels.nonUnits R'} with hIy
  have hcpl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) Iy ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, (1 : A.K) ∈ Iy R ↔ R ∈ V) ∧
      ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k A.K j), G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup A.space s) → G.IsCoveredByInvariantCharts V → G.IsInvariantIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) Iy :=
    hI.compl hYv hVo hne
  obtain ⟨hIi, hI1, hIG⟩ := hcpl
  have hIinv := hIG A.F.G hYinv hVi
  have hloc := exists_local_homogeneous_generators_pullAlong hB hV hG hI i hYv hWv hYinv hWinv hIi hIinv hhom hdom
  have hI'i : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J')) (pullAlong i (Desingularization.LogRegularModels.normalizedBlowup A.space s) Iy) := by
    apply hI.loc
    intro z hz
    obtain ⟨A', S, h1, -, h3, -, h5, -, h7, h8⟩ := hloc z hz
    obtain ⟨f, hf⟩ := h8
    exact ⟨A', S, h1, h3, h5, f, hf, h7 f hf⟩
  have hI'inv : B.F.G.IsInvariantIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J')) (pullAlong i (Desingularization.LogRegularModels.normalizedBlowup A.space s) Iy) := by
    apply hI.inv_loc
    intro z hz
    obtain ⟨A', S, h1, h2, h3, -, h5, h6, -, -⟩ := hloc z hz
    exact ⟨A', S, h1, h2, h3, h5, h6⟩
  obtain ⟨ho, -, hinv⟩ := hI.unit_open (isOpenIn_self hV hWv) hI'i
  have hEq : V' = {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J') | (1 : B.K) ∈ pullAlong i (Desingularization.LogRegularModels.normalizedBlowup A.space s) Iy R} := by
    ext z
    constructor
    · rintro ⟨hzW, y, hyV, hd⟩
      refine ⟨hzW, Submodule.subset_span ⟨y, hVo.1 hyV, hd, 1, (hI1 y (hVo.1 hyV)).mpr hyV, (map_one i).symm⟩⟩
    · rintro ⟨hzW, h1⟩
      refine ⟨hzW, ?_⟩
      by_contra hno'
      have hno : ∀ y ∈ V, ¬ Desingularization.LogRegularModels.Dominates z (y.map i) := fun y hy hd => hno' ⟨y, hy, hd⟩
      have hzl := isLocalSubalgebra_of_mem_variety hB hV hWv hzW
      have hsub : {g | ∃ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.Dominates z (R.map i) ∧ ∃ f ∈ Iy R, g = i f} ⊆ Desingularization.LogRegularModels.nonUnits z := by
        rintro _ ⟨R, hR, hdR, f, hf, rfl⟩
        have hRV : R ∉ V := fun h => hno R h hdR
        exact apply_mem_nonUnits_of_dominates i hdR (hf.2 R hR le_rfl hRV)
      have h1' : (1 : B.K) ∈ Desingularization.LogRegularModels.nonUnits z := by
        rw [← hB.nonU_add hzl]
        exact (Submodule.span_mono hsub : _ ≤ _) h1
      exact h1'.2 ⟨z.one_mem, one_ne_zero, by simp [z.one_mem]⟩
  rw [hEq]
  exact ⟨ho, hinv B.F.G hWinv hI'inv⟩

end Desingularization.SemistableReduction.BallFamilies
