import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantChartPullbackIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace CubePreimageOpenInvariant
theorem isOpenIn_self {k K : Type u} [Field k] [Field K] [Algebra k K] (hV : VarietyProperties k) {W : BirationalSpace k K}
    (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, h1, h2⟩ := hV.pt hW hR
    exact ⟨A, hA, h1, h2⟩⟩
end CubePreimageOpenInvariant

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePreimageOpenInvariant_of_normalizedBlowupProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hCubeBlowupLiesOver : CubeBlowupLiesOver k) (hQP : CubePullbackIdeals k) : CubePreimageOpenInvariant k := by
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
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨hYv, -, -, hYi⟩ := hN.var hXv hs.1
  have hYinv := hYi A.F.G A.F.inv hs.2.1
  have hXe : B.space = monomialCube i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨-, hPs⟩ := hQP i ι v N A.F hQV A.pp
  obtain ⟨hPi, -, hPG⟩ := hPs s hs.1
  obtain ⟨-, hPinv⟩ := hPG B.F.G hhom hvh
  have hPinv' := hPinv hs.2.1
  rw [← hXe] at hPi hPinv'
  have hBv : IsNormalSeparatedVariety B.space := B.F.var
  have hMi : IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space s) J') := (hI.ops hPi hJ'.1).1
  have hMinv : B.F.G.IsHomogeneousIdeal B.space (mulIdeal (pullbackIdeal i A.space s) J') := (hI.ops_inv hPi hPinv' hJ'.2.1).1
  obtain ⟨hWv, -, -, hWi⟩ := hN.var hBv hMi
  have hWinv := hWi B.F.G B.F.inv hMinv
  have hdom : ∀ z ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J'), ∃ y ∈ normalizedBlowup A.space s, Dominates z (y.map i) := by
    intro z hz
    obtain ⟨hW1v, hW1m, -, -⟩ := hN.var hBv hPi
    have hJ1 := (hI.pull_idl hBv (isOpenIn_self hV hW1v) hW1m.1 hJ'.1).1
    rw [(hN2.mul hBv hPi hJ'.1).1] at hz
    obtain ⟨-, hm, -, -⟩ := hN.var hW1v hJ1
    obtain ⟨z', hz', hdz⟩ := hm.1 z hz
    rw [hXe] at hz'
    obtain ⟨y, hy, hdy, -⟩ := hCubeBlowupLiesOver i ι v N A.F hQV A.pp s hs z' hz'
    exact ⟨y, hy, dominates_trans hdz hdy⟩
  by_cases hne : V.Nonempty
  swap
  · refine ⟨⟨fun z hz => hz.1, fun z hz => ?_⟩, fun z hz => ?_⟩ <;>
      obtain ⟨y, hy, -⟩ := hz.2 <;> exact absurd ⟨y, hy⟩ hne
  set Iy : IdealSheaf k A.K := fun R => {f | f ∈ R ∧ ∀ R' ∈ normalizedBlowup A.space s, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'} with hIy
  have hcpl : IsCoherentIdeal (normalizedBlowup A.space s) Iy ∧ (∀ R ∈ normalizedBlowup A.space s, (1 : A.K) ∈ Iy R ↔ R ∈ V) ∧
      ∀ {j} (G : TorusGrading k A.K j), G.IsCoveredByGradedCharts (normalizedBlowup A.space s) → G.IsCoveredByGradedCharts V → G.IsHomogeneousIdeal (normalizedBlowup A.space s) Iy :=
    hI.compl hYv hVo hne
  obtain ⟨hIi, hI1, hIG⟩ := hcpl
  have hIinv := hIG A.F.G hYinv hVi
  have hloc := exists_invariantChart_isGeneratedOn_pullbackIdeal hB hV hG hI i hYv hWv hYinv hWinv hIi hIinv hhom hdom
  have hI'i : IsCoherentIdeal (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J')) (pullbackIdeal i (normalizedBlowup A.space s) Iy) := by
    apply hI.loc
    intro z hz
    obtain ⟨A', S, h1, -, h3, -, h5, -, h7, h8⟩ := hloc z hz
    obtain ⟨f, hf⟩ := h8
    exact ⟨A', S, h1, h3, h5, f, hf, h7 f hf⟩
  have hI'inv : B.F.G.IsHomogeneousIdeal (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J')) (pullbackIdeal i (normalizedBlowup A.space s) Iy) := by
    apply hI.inv_loc
    intro z hz
    obtain ⟨A', S, h1, h2, h3, -, h5, h6, -, -⟩ := hloc z hz
    exact ⟨A', S, h1, h2, h3, h5, h6⟩
  obtain ⟨ho, -, hinv⟩ := hI.unit_open (isOpenIn_self hV hWv) hI'i
  have hEq : V' = {R ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J') | (1 : B.K) ∈ pullbackIdeal i (normalizedBlowup A.space s) Iy R} := by
    ext z
    constructor
    · rintro ⟨hzW, y, hyV, hd⟩
      refine ⟨hzW, Submodule.subset_span ⟨y, hVo.1 hyV, hd, 1, (hI1 y (hVo.1 hyV)).mpr hyV, (map_one i).symm⟩⟩
    · rintro ⟨hzW, h1⟩
      refine ⟨hzW, ?_⟩
      by_contra hno'
      have hno : ∀ y ∈ V, ¬ Dominates z (y.map i) := fun y hy hd => hno' ⟨y, hy, hd⟩
      have hzl := isLocalSubalgebra_of_mem hB hV hWv hzW
      have hsub : {g | ∃ R ∈ normalizedBlowup A.space s, Dominates z (R.map i) ∧ ∃ f ∈ Iy R, g = i f} ⊆ nonUnitsIn z := by
        rintro _ ⟨R, hR, hdR, f, hf, rfl⟩
        have hRV : R ∉ V := fun h => hno R h hdR
        exact apply_mem_nonUnitsIn_of_dominates i hdR (hf.2 R hR le_rfl hRV)
      have h1' : (1 : B.K) ∈ nonUnitsIn z := by
        rw [← hB.nonU_add hzl]
        exact (Submodule.span_mono hsub : _ ≤ _) h1
      exact h1'.2 ⟨z.one_mem, one_ne_zero, by simp [z.one_mem]⟩
  rw [hEq]
  exact ⟨ho, hinv B.F.G hWinv hI'inv⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
