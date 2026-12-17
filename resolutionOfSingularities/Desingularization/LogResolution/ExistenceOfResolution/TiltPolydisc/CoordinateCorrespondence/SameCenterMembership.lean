import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CoordinateNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SectionEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UntiltNormArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SameCenterMembership
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.span_lift_equation_eq_span (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'}
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K} {j : S' →+* WittVector p O} (hL : D.IsChartLiftOf V X (j.comp L.Φ)) :
    Ideal.span {j (C'.equation p)} = Ideal.span {X.ξ} := by
  obtain ⟨-, -, -, -, hspan, -⟩ := hL
  rw [← hspan, RingHom.comp_apply, L.map_relation, map_mul,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (L.v_unit.map j)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_liftEval (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {S' : Type u} [CommRing S'] (j : S' →+* WittVector p O) (s : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V X.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ (j s) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V X.ξ X.dist
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval, RingHom.comp_apply]
  rw [h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_coord_sub_lt {n : ℕ} {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (A' : Subalgebra Λ K)
    (hA : A' ≤ X.R) (σ' : S' →+* A') {j : S' →+* WittVector p O} {s : S' →+* O}
    (hlink : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j)
    (hspan : Ideal.span {j (C'.equation p)} = Ideal.span {X.ξ}) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j s) {l : Fin n} (hl : l ∈ C'.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V X.ξ (X.η ⟨_, hA (σ' (C'.coord l)).2⟩ - algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)
      (Ideal.Quotient.mk (Ideal.span {X.ξ}) (WittVector.teichmuller p (s (C'.coord l))))) < V.v (s (C'.coord l)) := by
  have e : X.η ⟨_, hA (σ' (C'.coord l)).2⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j (C'.coord l) := by rw [← hlink]; rfl
  rw [e]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval, RingHom.comp_apply]
  rw [← map_sub, ← map_sub]
  obtain ⟨h1, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V X.ξ X.dist
  rw [h6, h1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V hspan]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_coord_sub_teichmuller_lt V hc hl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_untiltNorm_lt_one_of_center {S' : Type u} [CommRing S'] (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R A' : Subalgebra Λ K) (hAR : A' ≤ R)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf X R) (σ' : S' →+* A') (z : Ideal S') (j : S' →+* WittVector p O)
    (hlink : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' (hAR.trans hc.1) σ' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j)
    (hnon : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) (hker : ∀ s, σ' s = 0 → s ∈ z) (s : S') :
    s ∈ z ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ (j s) < 1 := by
  have hv : X.seminorm ((σ' s : A') : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ (j s) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos (hc.1 (hAR (σ' s).2))]
    have e : X.η ⟨_, hc.1 (hAR (σ' s).2)⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j s := by rw [← hlink]; rfl
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_liftEval]
  have hu := (hc.2 _ (hAR (σ' s).2)).2
  rw [hv] at hu
  have hz : s ∈ z ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' s : A') : K) := by
    constructor
    · intro hs
      exact ((hnon (σ' s)).2 ⟨s, hs, rfl⟩).2
    · intro hn
      obtain ⟨s₁, hs₁, he⟩ := (hnon (σ' s)).1 ⟨hAR (σ' s).2, hn⟩
      have h0 : σ' (s - s₁) = 0 := by rw [map_sub, he, sub_self]
      have := z.add_mem hs₁ (hker _ h0)
      rwa [add_sub_cancel] at this
  rw [hz, ← hu]
  exact_mod_cast Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_val_lt_one_of_sameCenter {n : ℕ} {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (z : Ideal S')
    {j : S' →+* WittVector p O} {s σ : S' →+* O} (hz : ∀ s', s' ∈ z ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ (j s') < 1)
    (hspan : Ideal.span {j (C'.equation p)} = Ideal.span {X.ξ}) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j s) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p)))
    (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V s σ) (s' : S') : s' ∈ z ↔ V.v (σ s') < 1 := by
  rw [hz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V hspan,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_lt_one_iff_of_sub_lt_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V hd) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V hd) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_lt_one V hc hd s'), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V hd]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_lt_one_iff_of_sub_lt_one V.v (fun x y => V.v.map_add x y) (fun x => V.v.map_neg x) (hsc s')).symm
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_sub_lt_one_of_sameGeometricCenter {n : ℕ} {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (R A' : Subalgebra Λ K)
    (hAR : A' ≤ R) (hsg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HasSameGeometricCenter P Q R) (σ' : S' →+* A') {jP jQ : S' →+* WittVector p O}
    {sP sQ σP σQ : S' →+* O}
    (hlP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V P A' (hAR.trans hsg.1.1) σ' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V P jP) (hlQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V Q A' (hAR.trans hsg.2.1.1) σ' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V Q jQ)
    (hspQ : Ideal.span {jQ (C'.equation p)} = Ideal.span {Q.ξ})
    (hcP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' jP sP) (hcQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' jQ sQ) (hdP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jP (C'.equation p))) (hdQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jQ (C'.equation p)))
    (hscP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V sP σP) (hscQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V sQ σQ) (s' : S') : V.v (σQ s' - σP s') < 1 := by
  have hf : ((σ' s' : A') : K) ∈ R := hAR (σ' s').2
  have eP : P.η ⟨_, hsg.1.1 hf⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V P jP s' := by rw [← hlP]; rfl
  have eQ : Q.η ⟨_, hsg.2.1.1 hf⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V Q jQ s' := by rw [← hlQ]; rfl
  have h1 := hsg.2.2 _ (hsg.1.1 hf) (hsg.2.1.1 hf) hf (jP s') eP.symm
  rw [eQ] at h1
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval, RingHom.comp_apply] at h1
  rw [← map_sub, ← map_sub] at h1
  obtain ⟨hc1, -, -, -, -, hc6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V Q.ξ Q.dist
  rw [hc6, hc1] at h1
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (jQ s' - WittVector.teichmuller p (sQ s')) < 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V hspQ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_sub_teichmuller_lt_one V hcQ hdQ s'
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (jP s' - WittVector.teichmuller p (sP s')) < 1 := by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hcP.2.2 s')
    rw [← hab]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V Q.dist _ _).trans_lt (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul_le V Q.dist _ _) ?_
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_teichmuller V Q.dist]
      exact hcP.1.2
    · exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_mul_le V Q.dist _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_distinguished_lt_one V Q.dist hdP)
  have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (WittVector.teichmuller p (sQ s') - WittVector.teichmuller p (sP s')) < 1 := by
    have e : WittVector.teichmuller p (sQ s') - WittVector.teichmuller p (sP s') =
        -(jQ s' - WittVector.teichmuller p (sQ s')) +
          ((jQ s' - jP s') + (jP s' - WittVector.teichmuller p (sP s'))) := by ring
    rw [e]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V Q.dist _ _).trans_lt (max_lt (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_neg V Q.dist]; exact h2) ?_)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltNorm_add_le V Q.dist _ _).trans_lt (max_lt h1 h3)
  have h5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_sub_lt_one_of_untiltNorm_teichmuller_sub V Q.dist h4
  have e : σQ s' - σP s' = (σQ s' - sQ s') + ((sQ s' - sP s') + -(σP s' - sP s')) := by ring
  rw [e]
  refine (V.v.map_add _ _).trans_lt (max_lt (hscQ s') ?_)
  refine (V.v.map_add _ _).trans_lt (max_lt h5 ?_)
  rw [Valuation.map_neg]
  exact hscP s'
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SameCenterMembership
