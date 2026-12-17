import Desingularization.SemistableReduction.PolydiscInvariance.BaseVariableChart
import Desingularization.SemistableReduction.PolydiscInvariance.PureTranscendentalDegree
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

theorem LocalRingAtCenter.exists_logCoordinateSystem_of_isPureTranscendentalExtension (hB : SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K']
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPureTranscendentalExtension i v → IsRestriction i η' η → (∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : LogCoordinateSystem η') (hr : C'.r = C.r + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a)) := by
  intro K _ _ K' _ _ η η' C i s v hV hres hv
  let C' : LogCoordinateSystem η' :=
    { r := C.r + s, c := C.c, d := C.d, R := LocalRingAtCenter.localRingAtCenter C hres hv,
      x := Fin.append (fun b => i (C.x b)) v, y := fun a => i (C.y a), W := fun a => i (C.W a),
      pt := LocalRingAtCenter.isPoint_localRingAtCenter C hres hv hB hV
      cen := LocalRingAtCenter.hasCenter_localRingAtCenter C hres hv hB
      x_ne := fun j => by
        refine Fin.addCases (fun b => ?_) (fun a => ?_) j
        · simp only [Fin.append_left]; exact (map_ne_zero i).2 (C.x_ne b)
        · simp only [Fin.append_right]; exact (hv a).1.2.1
      maxl := LocalRingAtCenter.nonUnits_localRingAtCenter_eq_spanIn C hres hv hB
      res := LocalRingAtCenter.isResidueTranscendenceBasis_localRingAtCenter C hres hv hB
      sep := LocalRingAtCenter.exists_simple_root_over_residueCoord C hres hv hB
      dim := by
        rw [LocalRingAtCenter.trdeg_eq_add_of_isPureTranscendentalExtension i v hV, C.dim]
        push_cast; ring }
  refine ⟨C', rfl, rfl, rfl, (hB.spec_iff.1 (LocalRingAtCenter.localRingAtCenter_mem_spec C hres hv)).2, fun a => by simp [C'],
    fun a => by simp [C'], fun a => by simp [C']⟩

end Desingularization.SemistableReduction.CubeTranslations
