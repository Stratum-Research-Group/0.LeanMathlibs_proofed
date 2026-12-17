import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BaseAdjoinVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TrdegPurelyTranscendental
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem AdjoinVariablesLocalization.exists_framedSemistableRing_localization_adjoin (hB : SpecLocalizationProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra k K']
    {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (C : FramedSemistableRing η) (i : K →ₐ[k] K') {s : ℕ}
    (v : Fin s → K'), IsPurelyTranscendentalBy i v → IsRestriction i η' η → (∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) →
    ∃ (C' : FramedSemistableRing η') (hr : C'.r = C.r) (hs : C'.s = C.s + s) (hc : C'.c = C.c) (hd : C'.d = C.d),
      IsLocalizationOf (Algebra.adjoin vk.integer (i '' (C.R : Set K) ∪ Set.range v)) C'.R ∧
      (∀ a, C'.x a = i (C.x (Fin.cast hr a))) ∧ (∀ a, C'.x' a = Fin.append (fun b => i (C.x' b)) v (Fin.cast hs a)) ∧
      (∀ a, C'.y a = i (C.y (Fin.cast hc a))) ∧ ∀ a, C'.W a = i (C.W (Fin.cast hd a)) := by
  intro K _ _ K' _ _ η η' C i s v hV hres hv
  have hx0 : algebraMap k K' C.ϖ / ∏ b, i (C.x b) ∈ AdjoinVariablesLocalization.adjoinVariablesLocalization C hres hv := by
    have h : i (algebraMap k K C.ϖ / ∏ b, C.x b) ∈ AdjoinVariablesLocalization.adjoinVariables C i v :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨_, C.x0, rfl⟩)
    rw [map_div₀, map_prod, AlgHom.commutes] at h
    exact AdjoinVariablesLocalization.adjoinVariables_le_adjoinVariablesLocalization C hres hv h
  have hx'u : ∀ a, IsUnitIn η'.R (Fin.append (fun b => i (C.x' b)) v a) := by
    intro a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · rw [Fin.append_left]
      obtain ⟨h1, h2, h3⟩ := C.x'unit b
      rw [hres.1] at h1 h3
      refine ⟨h1, (map_ne_zero i).2 h2, ?_⟩
      rw [← map_inv₀]; exact h3
    · rw [Fin.append_right]; exact (hv b).1
  let C' : FramedSemistableRing η' :=
    { r := C.r, c := C.c, d := C.d, R := AdjoinVariablesLocalization.adjoinVariablesLocalization C hres hv,
      x := fun b => i (C.x b), y := fun a => i (C.y a), W := fun a => i (C.W a),
      pt := AdjoinVariablesLocalization.adjoinVariablesLocalization_isPoint C hres hv hB hV
      cen := AdjoinVariablesLocalization.hasCenter_adjoinVariablesLocalization C hres hv hB
      x_ne := fun b => (map_ne_zero i).2 (C.x_ne b)
      ϖ := C.ϖ
      ϖne := C.ϖne
      ϖlt := C.ϖlt
      x0 := hx0
      s := C.s + s
      x' := Fin.append (fun b => i (C.x' b)) v
      x'unit := hx'u
      maxl := AdjoinVariablesLocalization.nonunitsIn_adjoinVariablesLocalization_eq_span C hres hv hB
      res := AdjoinVariablesLocalization.adjoinVariablesLocalization_isResidueTranscendenceBasis C hres hv hB
      sep := AdjoinVariablesLocalization.exists_simple_root_residue_polynomial C hres hv hB
      dim := by
        rw [AdjoinVariablesLocalization.trdeg_eq_add_of_isPurelyTranscendentalBy i v hV, C.dim]
        push_cast; ring }
  exact ⟨C', rfl, rfl, rfl, rfl, (hB.spec_iff.1 (AdjoinVariablesLocalization.adjoinVariablesLocalization_mem_spec C hres hv)).2, fun a => rfl, fun a => rfl,
    fun a => rfl, fun a => rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
