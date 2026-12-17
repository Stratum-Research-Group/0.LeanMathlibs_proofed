import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.exists_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (f : Γ(V, ⊤)) : ∃ Tl : χ.S, χ.IsLiftOfSection f Tl := by
  obtain ⟨Tl, hTl⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f))
  exact ⟨Tl, hTl.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (f : Γ(V, ⊤)) {Tl : χ.S} (hT : χ.IsLiftOfSection f Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm
  have hset : {r | ∃ Tl' : χ.S, χ.IsLiftOfSection f Tl' ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl')} =
      {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Tl', hT', rfl⟩
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span
      have h1 : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl' = Ideal.Quotient.mk _ Tl := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at hT hT'
        rw [← hT, ← hT']
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
      obtain ⟨k, hk⟩ := h1
      rw [Ideal.mem_span_singleton']
      exact ⟨j k, by rw [← map_sub, ← hk, map_mul]⟩
    · rintro rfl
      exact ⟨Tl, hT, rfl⟩
  rw [hset, csSup_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltPoint_global_section_eq_of_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (f : Γ(V, ⊤)) {Tl : χ.S}
    (hT : χ.IsLiftOfSection f Tl) :
    (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop f) = Ideal.Quotient.mk _ (j Tl) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hn := congrArg (fun φ => φ (χ.c.appTop f)) (congrArg (fun ψ => ψ.hom) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))))))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
  rw [hn]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at hT
  rw [hT]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_unit_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ u y : WittVector p O} (hu : u * y - 1 ∈ Ideal.span {ξ})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (u * x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have hle : Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (by simp)
  constructor
  · intro h
    have h2 : x = y * (u * x) - (u * y - 1) * x := by ring
    rw [h2]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (hle hu))
  · intro h
    exact Ideal.mul_mem_left _ _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage {E E₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f : E₁.EE ⟶ E.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom f) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E₁.EE p) (j₁ : χ₁.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (j : χ.S →+* WittVector p O)
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage f χ₁ j₁ χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ E₁.boundaryFunction = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction := by
  obtain ⟨h, hc⟩ := hI
  obtain ⟨v, hv, hfv⟩ := hf.2.2.1
  obtain ⟨Tl, hTl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.exists_lift χ E.boundaryFunction
  obtain ⟨Tl₁, hTl₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.exists_lift χ₁ E₁.boundaryFunction
  obtain ⟨Lv, hLv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.exists_lift χ₁ v
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j _ hTl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ₁ j₁ _ hTl₁]
  have he := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
    (g.appTop E.boundaryFunction)) hc
  simp only at he
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltPoint_global_section_eq_of_lift χ j _ hTl, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply] at he
  have hfT : f.appTop E.boundaryFunction = v * E₁.boundaryFunction := hfv
  rw [hfT, map_mul] at he
  have hn := congrArg (fun φ => φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁).appTop v * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₁ j₁).appTop E₁.boundaryFunction))
    (congrArg (fun ψ => ψ.hom) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom)))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
  rw [hn, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltPoint_global_section_eq_of_lift χ₁ j₁ _ hLv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltPoint_global_section_eq_of_lift χ₁ j₁ _ hTl₁] at he
  simp only [CommRingCat.hom_ofHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
    Ideal.quotEquivOfEq_mk] at he
  rw [← map_mul, Ideal.Quotient.eq] at he
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {j₁ (χ₁.C.equation p)}) (j₁ Lv)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltPoint_global_section_eq_of_lift χ₁ j₁ _ hLv]
    exact (hv.map _).map _
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (hu.unit⁻¹ : (WittVector p O ⧸ Ideal.span {j₁ (χ₁.C.equation p)})ˣ).1
  have hy1 : j₁ Lv * y - 1 ∈ Ideal.span {j₁ (χ₁.C.equation p)} := by
    rw [← Ideal.Quotient.eq, map_mul, hy, map_one]
    exact hu.mul_val_inv
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span Vp he, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq Vp h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltNorm_unit_mul Vp hy1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
