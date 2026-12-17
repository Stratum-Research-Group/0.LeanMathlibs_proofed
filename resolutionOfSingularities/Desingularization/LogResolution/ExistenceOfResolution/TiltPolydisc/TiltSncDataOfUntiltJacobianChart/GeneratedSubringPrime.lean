import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringPrime
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime]

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) {S' : Type u}
  [CommRing S'] (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
  (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := (maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)).comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime_isPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime Rb z ιK).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_localization_at_prime (hpz : (p : S') ∈ z) : IsLocalization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime Rb z ιK) := by
  refine ⟨fun y => ?_, fun b => ?_, fun {x y} h => ?_⟩
  · have hy : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) y ∉ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := y.2
    by_contra hu
    exact hy ((mem_maximalIdeal _).2 hu)
  · obtain ⟨b₀, s₀, hs₀, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
    have hmem : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s₀⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime Rb z ιK).primeCompl := by
      intro hm
      exact (mem_maximalIdeal _).1 hm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hs₀)
    refine ⟨(⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK b₀⟩, ⟨_, hmem⟩), ?_⟩
    show b * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀
    rw [mul_comm, e]
  · exact ⟨1, by rw [Subtype.ext (h : (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) = y)]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) y = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) :=
  IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_isFractionRing [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)] (hpz : (p : S') ∈ z) :
    IsFractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := by
  have hB : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, IsUnit (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ∧ b * y = x := fun b => by
    obtain ⟨b₀, s₀, hs₀, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
    exact ⟨⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK b₀⟩, ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s₀⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hs₀, by
      show b * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀
      rw [mul_comm, e]⟩
  haveI : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq] at h
    exact Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.inj z h)
  refine IsFractionRing.of_field _ _ (fun c => ?_)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨xa, ya, hya, ea⟩ := hB a
  obtain ⟨xb, yb, hyb, eb⟩ := hB b
  refine ⟨xa * yb, ya * xb, ?_⟩
  have hxb : (xb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ≠ 0 := by
    rw [← eb]; exact mul_ne_zero hb0 hyb.ne_zero
  have i1 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (ya : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ≠ 0 :=
    (map_ne_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.inj z)).2 hya.ne_zero
  have i2 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (yb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ≠ 0 :=
    (map_ne_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.inj z)).2 hyb.ne_zero
  have i3 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b ≠ 0 := (map_ne_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.inj z)).2 hb0
  rw [map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, ← ea, ← eb, map_mul, map_mul]
  field_simp
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringPrime
