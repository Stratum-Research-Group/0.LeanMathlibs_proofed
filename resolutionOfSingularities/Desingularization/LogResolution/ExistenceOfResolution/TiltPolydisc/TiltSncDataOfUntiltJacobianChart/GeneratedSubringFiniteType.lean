import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringFiniteType
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toGeneratedSubring {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) {S' : Type u}
    [CommRing S'] (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (hin : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) : Rb →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin).codRestrict _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_mem Rb z ιK hin)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_finiteType {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    (Rb : Subalgebra kb Kb) (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (hin : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b)
    (hιK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsCompatibleFractionFieldEmbedding D C' L z ιK) (hbij : Function.Bijective D.ιb) (hDR : D.Rb ≤ Rb)
    (hft : ∃ algΛ' : Λ →+* S', algΛ'.FiniteType ∧ L.Φ.comp D.algΛ = algΛ') :
    @Algebra.FiniteType Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toGeneratedSubring Rb z ιK hin).toAlgebra := by
  classical
  letI : Algebra Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toGeneratedSubring Rb z ιK hin).toAlgebra
  obtain ⟨algΛ', hft, hcomp⟩ := hft
  letI : Algebra Λ S' := algΛ'.toAlgebra
  obtain ⟨G, hG⟩ := hft.out
  have hΛ : ∀ a : Λ, ∃ x : Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin x = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (algΛ' a) := by
    intro a
    obtain ⟨y, hy⟩ := hbij.2 (Ideal.Quotient.mk _ (D.algΛ a))
    refine ⟨⟨y, hDR y.2⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_eq Rb z ιK hin ?_⟩
    rw [← hcomp]
    exact hιK y _ hy
  refine ⟨⟨G.image fun s => (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK), ?_⟩⟩
  rw [eq_top_iff]
  rintro y -
  set A₀ := Algebra.adjoin Rb ((G.image fun s => (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) :
    Finset (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK)) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK)) with hA₀
  let T : Subring (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := (A₀.toSubring).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK).subtype
  have halg : ∀ x : Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin x ∈ T :=
    fun x => ⟨algebraMap Rb _ x, Subalgebra.algebraMap_mem _ _, rfl⟩
  have hψ : ∀ s : S', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s ∈ T := by
    intro s
    have hs : s ∈ Algebra.adjoin Λ (G : Set S') := by rw [hG]; trivial
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK x⟩,
        Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)), rfl⟩
    | algebraMap a =>
      obtain ⟨x, hx⟩ := hΛ a
      have e : algebraMap Λ S' a = algΛ' a := rfl
      rw [e, ← hx]; exact halg x
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK ≤ T := by
    refine Subring.closure_le.2 ?_
    rintro b (⟨x, hx, e⟩ | ⟨s, rfl⟩)
    · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_eq Rb z ιK hin (x := ⟨x, hx⟩) e]; exact halg _
    · exact hψ s
  obtain ⟨y', hy', e⟩ := hle y.2
  have : y' = y := Subtype.ext e
  rw [← this]; exact hy'

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringFiniteType
