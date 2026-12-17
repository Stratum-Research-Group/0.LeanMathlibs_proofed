import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.RegularityOfEmbeddings
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.MatchedRegularParameters
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.spanIn_eq_of_span_eq {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb)
    (a b : Rb) (h : Ideal.span {a} = Ideal.span {b}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {(a : Kb)} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {(b : Kb)} := by
  have hab : a ∈ Ideal.span {b} := h ▸ Ideal.mem_span_singleton_self a
  have hba : b ∈ Ideal.span {a} := h.symm ▸ Ideal.mem_span_singleton_self b
  rw [Ideal.mem_span_singleton'] at hab hba
  obtain ⟨c, hc⟩ := hab
  obtain ⟨d, hd⟩ := hba
  ext y
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r * c, ?_⟩
    rw [← hc]
    simp [Algebra.smul_def, mul_assoc]
  · rintro ⟨r, rfl⟩
    refine ⟨r * d, ?_⟩
    rw [← hd]
    simp [Algebra.smul_def, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.matched_regular_parameters_of_values (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj)
    (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) (R : Subalgebra Λ K)
    (Rb : Subalgebra kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (A' : Subalgebra Λ K) (σ' : S' →+* A')
    [hRloc : IsLocalRing R] [i1 : IsLocalRing Rb] (hAR : A' ≤ R) (hRreg : IsRegularLocalRing R)
    (hRrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : K),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : R)))
    (hRbreg : IsRegularLocalRing Rb) (x0 : Fin C'.xs.card → Rb) (hx0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x0)
    (hpiR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K)})
    (πb : Rb) (hpiRb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rb {(πb : Kb)})
    (hx0π : Ideal.span {πb} = Ideal.span {∏ l, x0 l ^ C'.α (C'.xs.orderEmbOfFin rfl l)})
    (hnorm : ∀ (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra kb Kb), D.Corresponds V P' τP' →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) P' R' →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (Tb : Set Kb))) τP' Rb' → R ≤ R' →
        ∀ l, P'.seminorm ((σ' (C'.coord (C'.xs.orderEmbOfFin rfl l)) : A') : K) = τP'.seminorm (x0 l)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasMatchedRegularParameters V F Fb D T Tb R Rb := by
  refine ⟨hRloc, i1, C'.xs.card,
    fun i => ⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : K), hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩, x0,
    fun i => C'.α (C'.xs.orderEmbOfFin rfl i), hRreg, hRbreg, hRrsp, hx0,
    fun l => C'.α_pos _ (Finset.orderEmbOfFin_mem _ _ _), ?_, ?_, hnorm⟩
  · rw [hpiR]
    congr 2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.prod_pow_eq_prod_over_support C'.xs C'.coord C'.α C'.α_zero, map_prod]
    simp only [map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  · rw [hpiRb]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.spanIn_eq_of_span_eq Rb _ _ hx0π

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.MatchedRegularParameters
