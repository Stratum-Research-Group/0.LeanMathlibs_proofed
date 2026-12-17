import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SpanAndPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
section
section
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_singleton_subset_radicalIn {R : Subalgebra kb Kb} {g : Kb} (hg : g ∈ R) {T : Set Kb} {m : ℕ} (hm : g ^ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨?_, m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem ?_⟩
  · rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem a.2 hg
  · rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
    have : ((a : Kb) ^ m) * g ^ m = (a ^ m : R) • g ^ m := by rw [Subalgebra.smul_def, smul_eq_mul]; simp
    rw [this]
    exact Submodule.smul_mem (Submodule.span R T) (a ^ m) hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isModel_normalizedBlowup (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (F0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb 0) {A : Subalgebra kb Kb} (hX : F0.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A)
    (hG : F0.G.pc 0 = ⊤) (Tb : Finset Kb) (hTA : ∀ f ∈ Tb, f ∈ A) (hne : ∃ f ∈ Tb, f ≠ 0)
    (hcos : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F0.X F0.π R ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tb : Set Kb))) :
    F0.IsBlowupModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) := by
  have hsubA : ∀ A' : Subalgebra kb Kb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A → ((Tb : Set Kb)) ⊆ A' := by
    intro A' hsub f hf
    exact (hB.mem_local).2 fun R hR => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec (hsub hR) (hTA f hf)
  refine ⟨fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb), ⟨?_, ?_, ?_⟩, by rw [hX]⟩
  · rw [hX]
    intro A' _ hsub
    obtain ⟨f, hf, h0⟩ := hne
    exact ⟨Tb, Tb.finite_toSet, hsubA A' hsub, ⟨f, hf, h0⟩, fun R _ => rfl⟩
  · rw [hX]
    intro A' _ _ hsub
    exact ⟨Tb, hsubA A' hsub, fun f _ => ⟨0, by rw [hG]; exact Submodule.mem_top⟩, fun R _ => rfl⟩
  · intro R hR
    rw [hX] at hR
    exact hcos R hR

end

section
variable {p : ℕ} [Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) : D.S →+* D.Rb :=
  (RingEquiv.ofBijective D.ιb hb).symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_eq_of_mk (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) (x : D.Rb) (s : D.S)
    (h : D.ιb x = Ideal.Quotient.mk _ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hb s = x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
  exact h.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_ker (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hb) = Ideal.span {(p : D.S)} := by
  ext s
  rw [RingHom.mem_ker]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_eq_zero_iff _ (RingEquiv.injective _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hb) := by
  intro y
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((RingEquiv.ofBijective D.ιb hb) y)
  exact ⟨s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_eq_of_mk D hb y s (by rw [hs]; rfl)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_boundaryMonomial (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hb (∏ i, D.C.coord i ^ D.C.α i) = D.πRb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_eq_of_mk D hb _ _ D.hπb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartTilt_equation_eq_natCast {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (q : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation q = (q : S) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltZariskiChart (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hb : Function.Bijective D.ιb) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (q : ℕ)
    (hq : q = p) (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb) (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πRb : D.Rb) : Kb)}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart q π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) where
  n := D.n
  S := D.S
  C := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C
  A := D.Rb
  chart := hch
  sub := subset_rfl
  σ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection D hb
  surj := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_surjective D hb
  ker := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartTilt_equation_eq_natCast, hq]
  pi := by
    intro R hR
    rw [hπ R hR]
    have : (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C).α i) = ∏ i, D.C.coord i ^ D.C.α i := rfl
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltChartSurjection_boundaryMonomial]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
