import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TiltPreimage
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ThirdDescentCondition
section
universe u

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.eq_mul_of_relations {Q : Type*} [CommRing Q] (Af A₀ X cf m₀ : Q) (w u : Qˣ) (rf : (w : Q) * Af = X * cf)
    (r₀ : m₀ * A₀ = X * u) : Af = A₀ * (m₀ * ((u⁻¹ : Qˣ) : Q) * cf * ((w⁻¹ : Qˣ) : Q)) := by
  have hw : ((w⁻¹ : Qˣ) : Q) * w = 1 := Units.inv_mul w
  have hu : (u : Q) * ((u⁻¹ : Qˣ) : Q) = 1 := Units.mul_inv u
  linear_combination (-Af) * hw + ((w⁻¹ : Qˣ) : Q) * rf + (-(((w⁻¹ : Qˣ) : Q) * cf * X)) * hu +
    (-(((w⁻¹ : Qˣ) : Q) * cf * ((u⁻¹ : Qˣ) : Q))) * r₀

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.map_unit_inv {S Q : Type*} [CommRing S] [CommRing Q] (π : S →+* Q) {x : S} (hx : IsUnit x) :
    π ((hx.unit⁻¹ : Sˣ) : S) = (((hx.map π).unit⁻¹ : Qˣ) : Q) := by
  apply Units.eq_inv_of_mul_eq_one_left
  rw [IsUnit.unit_spec, ← map_mul, IsUnit.mul_val_inv, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.thirdDescentCondition_of_units {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (hT : ∀ f ∈ T, f ∈ D.R)
    {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂] [Algebra S₁ S₂] (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S₁) (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C₁)
    (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S₂) (L₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C₂) (δ : Fin D.n → ℕ)
    (hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap (algebraMap S₁ S₂) C₁ C₂) (hΦ : L₂.Φ = (algebraMap S₁ S₂).comp L₁.Φ)
    (fo : K) (hfo : fo ∈ T) (c m : K → S₁)
    (hrelT : ∀ f ∈ T, m f * L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f) - (∏ l, C₁.coord l ^ δ l) * c f ∈ Ideal.span {C₁.equation p})
    (hm : ∀ f ∈ T, IsUnit (algebraMap S₁ S₂ (m f))) (hc : IsUnit (algebraMap S₁ S₂ (c fo))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltGeneratorIsMonomial D T C₂ L₂ δ := by
  set φ := algebraMap S₁ S₂
  set I₂ := Ideal.span {C₂.equation p}
  set π := Ideal.Quotient.mk I₂
  have hF : C₂.equation p = φ (C₁.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel
  have hX : ∏ l, C₂.coord l ^ δ l = φ (∏ l, C₁.coord l ^ δ l) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map hrel δ
  have hmap : ∀ y ∈ Ideal.span {C₁.equation p}, π (φ y) = 0 := fun y hy => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, ← hF]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hr : ∀ f ∈ T, π (φ (m f)) * π (L₂.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f)) = π (φ (∏ l, C₁.coord l ^ δ l)) * π (φ (c f)) := fun f hf => by
    have := hmap _ (hrelT f hf)
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, sub_eq_zero] at this
    rw [hΦ, RingHom.comp_apply]; exact this
  set so := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D fo
  set cinv : S₂ := ((hc.unit⁻¹ : S₂ˣ) : S₂)
  have hcu : π (φ (c fo)) * π cinv = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
  refine ⟨fo, hT, hfo, so, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_untiltPreimage D (hT fo hfo)).symm, ⟨φ (m fo) * cinv, ?_, ?_⟩, ?_⟩
  · exact (hm fo hfo).mul (Units.isUnit _) |>.map π
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hX, map_mul, map_mul]
    linear_combination π cinv * hr fo hfo + π (φ (∏ l, C₁.coord l ^ δ l)) * hcu
  · intro f hf s hs
    refine ⟨φ (m fo) * cinv * φ (c f) * (((hm f hf).unit⁻¹ : S₂ˣ) : S₂), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change π (L₂.Φ s) = π (L₂.Φ so * (φ (m fo) * cinv * φ (c f) * (((hm f hf).unit⁻¹ : S₂ˣ) : S₂)))
    have e1 : π cinv = (((hc.map π).unit⁻¹ : (S₂ ⧸ I₂)ˣ) : S₂ ⧸ I₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.map_unit_inv π hc
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.map_unit_inv π (hm f hf)
    have hs' : π (L₂.Φ s) = π (L₂.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f)) := by
      have h1 : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) s = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f) := by
        rw [← hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_untiltPreimage D (hT f hf)]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
      obtain ⟨d, hd⟩ := h1
      have h2 : L₁.Φ s - L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f) ∈ Ideal.span {C₁.equation p} := by
        rw [← map_sub, ← hd, map_mul, L₁.map_relation]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      have h3 := hmap _ h2
      rw [map_sub, map_sub, sub_eq_zero] at h3
      rw [hΦ, RingHom.comp_apply, RingHom.comp_apply]; exact h3
    rw [hs', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.eq_mul_of_relations (π (L₂.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f))) (π (L₂.Φ so)) (π (φ (∏ l, C₁.coord l ^ δ l))) (π (φ (c f)))
      (π (φ (m fo))) ((hm f hf).map π).unit ((hc.map π).unit) (hr f hf) (hr fo hfo),
      map_mul, map_mul, map_mul, map_mul, e1, e2]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ThirdDescentCondition
