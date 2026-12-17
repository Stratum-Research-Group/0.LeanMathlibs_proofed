import Desingularization.LogResolution.PurelyInseparableApproximation.HullRestriction
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}

theorem exists_isometry_of_isGenericIntegralPoint (hUE : FiberSystems.IsometryExtends.{u}) (hR : ResIsMultiplicativeIsometric T) (E : BigIsometricExtension k P) [CompleteSpace E.Q]
    (hcard : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) (hinf : Cardinal.aleph0 ≤ #P) {z : Fin m → E.Q}
    (hz : IsGenericIntegralPoint (E.i : P →+* E.Q) E.iso z) :
    ∃ σ : E.Q ≃+* E.Q, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ c ∈ T.K', σ (E.i c) = E.i c) ∧
      ∀ h : K, σ (E.i (η h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)) := by
  classical
  set iQ : P →+* E.Q := (E.i : P →+* E.Q)
  set S : Set P := (T.K' : Set P) ∪ Set.range η
  set R := Subring.closure S
  have hRK : ∀ y ∈ R, y ∈ T.KK := by
    intro y hy
    have hle0 : R ≤ T.KK.toSubring := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨h, rfl⟩)
      · exact T.le₂ hx
      · exact T.L_le h
    exact hle0 hy
  have hRA : ∀ y ∈ R, y ∈ T.toUltrametricSetting.adjoinRangeClosure := fun y hy => subset_closure hy
  let rr : R → MvPowerSeries (Fin m) P := fun y => T.restrictTaylor ⟨y, hRK y y.2⟩
  have hrr : ∀ y, Desingularization.NonarchimedeanAnalysis.IsRestricted (rr y) := fun y => hR.2.2.2.2 _ (hRA y y.2)
  have hrrm : ∀ y, Desingularization.NonarchimedeanAnalysis.IsRestricted (map iQ (rr y)) := fun y => isRestricted_map iQ E.iso (hrr y)
  have hK'R : ∀ c ∈ T.K', c ∈ R := fun c hc => Subring.subset_closure (Or.inl hc)
  have hrrC : ∀ (c : P) (hc : c ∈ T.K'), rr ⟨c, hK'R c hc⟩ = C c := fun c hc => hR.2.2.1 _ hc
  have hev : ∀ (c : P) (hc : c ∈ T.K'), Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr ⟨c, hK'R c hc⟩)) = iQ c := by
    intro c hc; rw [hrrC c hc, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  let φ : R →+* E.Q :=
    { toFun := fun y => Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr y))
      map_one' := (hev 1 T.K'.one_mem).trans (map_one iQ)
      map_mul' := fun y y' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (T.restrictTaylor ((⟨y, hRK y y.2⟩ : T.KK) * ⟨y', hRK y' y'.2⟩))) = _
        rw [(hR.1 _ _).2, map_mul]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hz.1 (hrrm y) (hrrm y')
      map_zero' := (hev 0 T.K'.zero_mem).trans (map_zero iQ)
      map_add' := fun y y' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (T.restrictTaylor ((⟨y, hRK y y.2⟩ : T.KK) + ⟨y', hRK y' y'.2⟩))) = _
        rw [(hR.1 _ _).1, map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hz.1 (hrrm y) (hrrm y') }
  have hφn : ∀ y : R, ‖φ y‖ = ‖(y : P)‖ := by
    intro y
    show ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ (rr y))‖ = _
    rw [norm_evalTsum_map_eq_supNorm iQ E.iso (hrr y) hz]
    exact (hR.2.1 _).2.2
  have hφinj : Function.Injective φ := by
    intro y y' hyy
    have h0 : ‖φ (y - y')‖ = 0 := by rw [map_sub, hyy, sub_self, norm_zero]
    rw [hφn, norm_eq_zero] at h0
    exact sub_eq_zero.1 (Subtype.ext h0)
  set Mf := Subfield.closure S
  have hle : R ≤ Mf.toSubring := Subfield.subring_closure_le S
  let inc : R →+* Mf := Subring.inclusion hle
  letI : Algebra R Mf := inc.toAlgebra
  haveI : FaithfulSMul R Mf :=
    (faithfulSMul_iff_algebraMap_injective R Mf).2 (Subring.inclusion_injective hle)
  have hsurj : ∀ x : Mf, ∃ a b : R, x = algebraMap R Mf a / algebraMap R Mf b := by
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 x.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [← hab]; rfl)⟩
  haveI : IsFractionRing R Mf := IsFractionRing.of_field R Mf hsurj
  let φ' : Mf →+* E.Q := IsFractionRing.lift hφinj
  have hφ' : ∀ r : R, φ' (algebraMap R Mf r) = φ r := IsFractionRing.lift_algebraMap hφinj
  have hφ'n : ∀ x : Mf, ‖φ' x‖ = ‖(x : P)‖ := by
    intro x
    obtain ⟨a, b, rfl⟩ := hsurj x
    rw [map_div₀, hφ', hφ', norm_div, hφn, hφn]
    have hq : ((algebraMap R Mf a / algebraMap R Mf b : Mf) : P) = (a : P) / (b : P) := rfl
    rw [hq, norm_div]
  set f0 : Mf →+* E.Q := iQ.comp Mf.subtype
  set e := f0.rangeRestrictFieldEquiv
  let σ₀ : f0.fieldRange →+* E.Q := φ'.comp e.symm.toRingHom
  have hσ₀ : ∀ x : Mf, σ₀ (e x) = φ' x := by intro x; simp [σ₀]
  have hiso : ∀ x : f0.fieldRange, ‖σ₀ x‖ = ‖(x : E.Q)‖ := by
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [hσ₀, hφ'n]
    show _ = ‖iQ (y : P)‖
    exact (E.iso _).symm
  have hMq : #(f0.fieldRange) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    refine lt_of_le_of_lt ?_ hcard
    rw [← Cardinal.mk_congr e.toEquiv]
    exact Cardinal.mk_subtype_le _
  obtain ⟨g', hg'iso, hg'⟩ := hUE E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ f0.fieldRange σ₀ hiso
    (Or.inl ⟨lt_of_le_of_lt hinf hcard, hMq⟩)
  have hg'e : ∀ y : Mf, g' (iQ y) = φ' y := by
    intro y
    have hy := hg' (e y)
    rw [hσ₀] at hy
    rw [← hy]; rfl
  refine ⟨g', hg'iso, fun c hc => ?_, fun h => ?_⟩
  · have hcM : c ∈ Mf := hle (hK'R c hc)
    have h2 : φ' ⟨c, hcM⟩ = φ ⟨c, hK'R c hc⟩ := hφ' ⟨c, hK'R c hc⟩
    rw [show E.i c = iQ ((⟨c, hcM⟩ : Mf) : P) from rfl, hg'e, h2]
    exact hev c hc
  · have hR' : η h ∈ R := Subring.subset_closure (Or.inr ⟨h, rfl⟩)
    have hcM : η h ∈ Mf := hle hR'
    have h2 : φ' ⟨η h, hcM⟩ = φ ⟨η h, hR'⟩ := hφ' ⟨η h, hR'⟩
    rw [show E.i (η h) = iQ ((⟨η h, hcM⟩ : Mf) : P) from rfl, hg'e, h2]
    exact congrArg (fun f => Desingularization.NonarchimedeanAnalysis.evalTsum z (map iQ f)) (restrictTaylor_mk_map h)

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
