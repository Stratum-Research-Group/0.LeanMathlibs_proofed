import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.IdealNormCongruence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartPointLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresOfDomination
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Algebra k (WittVector p O)]
  {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_one_of_isUnit (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {R : Subalgebra k K} (hR : ∀ f ∈ R, f ∈ P.R ∧ P.seminorm f ≤ 1) {f : K}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) : P.seminorm f = 1 := by
  obtain ⟨hfR, hf0, hfi⟩ := hf
  have h1 := hR f hfR
  have h2 := hR _ hfi
  have hmul := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P h1.1 h2.1
  rw [mul_inv_cancel₀ hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one] at hmul
  by_contra hne
  have hlt : P.seminorm f < 1 := lt_of_le_of_ne h1.2 hne
  have hlt2 : P.seminorm f * P.seminorm f⁻¹ < 1 :=
    (mul_le_of_le_one_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P _) h2.2).trans_lt hlt
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_of_dominates (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1)
    {R : Subalgebra k K} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
  have hR : ∀ f ∈ R, f ∈ P.R ∧ P.seminorm f ≤ 1 := fun f hf => hd.1 hf
  refine ⟨fun f hf => (hR f hf).1, fun f hf => ⟨(hR f hf).2, ?_, ?_⟩⟩
  · intro hlt hu
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_one_of_isUnit P hR hu] at hlt
    exact lt_irrefl _ hlt
  · intro hnu
    obtain ⟨hfo, hnuo⟩ := hd.2 ⟨hf, hnu⟩
    refine lt_of_le_of_ne hfo.2 fun h1 => hnuo ?_
    obtain ⟨h0, hinv, hv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.inv_mem_of_valuation_eq_one P hfo.1 h1
    exact ⟨hfo, h0, hinv, hv.le⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_isCentre_on (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R ∧ ∀ a ∈ A, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a ↔ P.seminorm a = 1) := by
  have hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1 :=
    fun c => hA _ (A.algebraMap_mem c)
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf_mem_spec P hk)).1
  obtain ⟨R, ⟨hRs, hRd⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hloc (fun a ha => hA a ha)
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_of_dominates P hk hRd
  refine ⟨R, hRs, hC, fun a ha => ⟨fun hu => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_one_of_isUnit P (fun f hf => ⟨hC.1 hf, (hC.2 f hf).1⟩) hu,
    fun h1 => ?_⟩⟩
  have haR := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRs ha
  by_contra hnu
  have hlt := (hC.2 a haR).2.2 hnu
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_on_unique (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (A : Subalgebra k K) {R R' : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A)
    (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hPR : ∀ a ∈ A, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a ↔ P.seminorm a = 1)) (hQR : ∀ a ∈ A, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' a ↔ Q.seminorm a = 1))
    (hPQ : ∀ a ∈ A, (P.seminorm a = 1 ↔ Q.seminorm a = 1)) : R = R' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff hR hR' fun a => by rw [hPR a a.2, hQR a a.2, hPQ a a.2]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.constantCoeff_valuation_lt_one_iff_of_sameCentre (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j j' : S →+* WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') (s : S) :
    Vp.v (WittVector.constantCoeff (j s)) < 1 ↔ Vp.v (WittVector.constantCoeff (j' s)) < 1 := by
  have hd := h s
  rw [map_sub] at hd
  constructor
  · intro h1
    have e : WittVector.constantCoeff (j' s) =
        (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) + WittVector.constantCoeff (j s) := by
      ring
    rw [e]
    exact (Vp.v.map_add _ _).trans_lt (max_lt hd h1)
  · intro h1
    have e : WittVector.constantCoeff (j s) =
        -(WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) + WittVector.constantCoeff (j' s) := by
      ring
    rw [e]
    refine (Vp.v.map_add _ _).trans_lt (max_lt ?_ h1)
    rw [Valuation.map_neg]
    exact hd

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.CentresOfDomination
