import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
section
section
open IsLocalRing
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {π J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {A : Subalgebra k K} {g : K}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal X π) (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ X) (hg : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g})
    {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) J) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} := by
  obtain ⟨R0, hR0, -, -, -, B, -, hRB, hdom⟩ := hR
  rw [hI.pull_at (J := π) hX (hAX hR0) (hB.spec_iff.1 hRB).1 hdom, ← hI.pull_self hX hπ (hAX hR0), hg R0 hR0,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hdom.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.span_is_ideal_sheaf (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {A : Subalgebra k K} {T : Finset K} (hT : ∀ f ∈ T, f ∈ A)
    (hT0 : ∃ f ∈ T, f ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K)) := by
  intro A' _ hsub
  refine ⟨(T : Set K), T.finite_toSet, ?_, ?_, fun _ _ => rfl⟩
  · intro f hf
    exact hB.mem_local.2 fun R hR => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.le_of_mem_spec hB (hsub hR) (hT f hf)
  · obtain ⟨f, hf, h0⟩ := hT0
    exact ⟨f, hf, h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.normalized_blowup_is_variety (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) {A : Subalgebra k K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    {T : Finset K} (hT : ∀ f ∈ T, f ∈ A) (hT0 : ∃ f ∈ T, f ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) :=
  (hN.var (hV.spec_var hA) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.span_is_ideal_sheaf hB hT hT0)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_is_ideal_sheaf (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) {X W0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {π J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal X π) (hW0 : W0 ⊆ X) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W0 J)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W0 J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π) :=
  (hI.pull_idl hX ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩ (fun R' hR' => by
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR'
    exact ⟨R0, hW0 hR0, hdom⟩) hπ).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.one_not_mem_span_of_not_unit {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R g) : (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {g} from h)
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr
  have hg0 : g ≠ 0 := by rintro rfl; simp at hr
  refine hnu ⟨hg, hg0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hr]
  exact r.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.spanIn_eq_of_span_eq {R : Subalgebra k K} (a b : R) (h : Ideal.span {a} = Ideal.span {b}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(a : K)} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(b : K)} := by
  have key : ∀ a b : R, a ∈ Ideal.span {b} → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(a : K)} ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {(b : K)} := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hab
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    refine fun x hx => (Submodule.span_le.2 ?_ : Submodule.span R {((c * b : R) : K)} ≤ Submodule.span R {(b : K)}) hx
    refine Set.singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨c, ?_⟩)
    simp [Subalgebra.smul_def]
  exact Set.Subset.antisymm (key a b (by rw [← h]; exact Ideal.mem_span_singleton_self a))
    (key b a (by rw [h]; exact Ideal.mem_span_singleton_self b))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.eval_monomial_eq_tilt_uniformizer (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τ : D.S →+* O) :
    τ (∏ i, D.C.coord i ^ D.C.α i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.tilt_boundary_not_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) {Rb : Subalgebra kb Kb} {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb} (hO : τP.LiesOver w) (hc : w.IsCentredAt Rb)
    (hπ : ((D.πRb : D.Rb) : Kb) ∈ Rb) : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((D.πRb : D.Rb) : Kb) := by
  obtain ⟨h, -, htp, heta⟩ := hτ
  have e := heta D.πRb _ D.hπb.symm
  have hv : τP.seminorm ((D.πRb : D.Rb) : Kb) < 1 := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (h D.πRb)]
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.eval_monomial_eq_tilt_uniformizer D τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]
    exact_mod_cast htp.2
  exact ((hc.2 _ hπ).2).1 (by rw [hO.2]; exact hv)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.untilt_boundary_not_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
    (hC : D.Corresponds V P τP) {R : Subalgebra Λ K} {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K} (hO : P.LiesOver w) (hc : w.IsCentredAt R)
    (hπ : ((D.πR : D.R) : K) ∈ R) : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((D.πR : D.R) : K) := by
  obtain ⟨j, τ, ⟨h, -, -, -, hspan, heta⟩, -, ⟨htp, -, hcorr⟩⟩ := hC
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have e := heta D.πR _ D.hπ.symm
  have hmem : j (∏ i, D.C.coord i ^ D.C.α i) ∈
      Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ), P.ξ} : Set (WittVector p O)) := by
    have h1 := hcorr (∏ i, D.C.coord i ^ D.C.α i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.eval_monomial_eq_tilt_uniformizer D τ] at h1
    have h2 : Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ), j (D.C.equation p)} : Set (WittVector p O)) =
        Ideal.span {WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ), P.ξ} := by
      rw [Ideal.span_insert, Ideal.span_insert, hspan]
    rw [h2] at h1
    have h3 : WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) ∈
        Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ), P.ξ} : Set (WittVector p O)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h4 := Ideal.add_mem _ h1 h3
    rwa [sub_add_cancel] at h4
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j (∏ i, D.C.coord i ^ D.C.α i)) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) :=
    ((hN P.ξ P.dist).2.2.2.1 _ _).2 hmem
  have hv : P.seminorm ((D.πR : D.R) : K) < 1 := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (h D.πR)]
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V _ hN P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN P.dist]
    have := lt_of_le_of_lt hle htp.2
    exact_mod_cast this
  exact ((hc.2 _ hπ).2).1 (by rw [hO.2]; exact hv)

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
