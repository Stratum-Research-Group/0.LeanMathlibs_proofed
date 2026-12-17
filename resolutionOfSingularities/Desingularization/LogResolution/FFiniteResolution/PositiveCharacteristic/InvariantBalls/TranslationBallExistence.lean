import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledBallIsCarried
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem rescale_C {σ : Type} (a : σ → K) (c : K) : rescale a (C c : MvPowerSeries σ K) = C c := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X {σ : Type} (a : σ → K) (s : σ) : rescale a (X s : MvPowerSeries σ K) = C (a s) * X s := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem isPBasis_of_generatesOverPthPowers {σ : Type} [Fintype σ] [DecidableEq σ] (x : σ → K) (hs : GeneratesOverPthPowers k x)
    (ht : HasPDegree (ringExpChar K) K (Fintype.card σ)) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar K) x := by
  obtain ⟨hp, t', ht'⟩ := ht
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp
  haveI : Fact (ringExpChar K).Prime := ⟨hpp⟩
  have h := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield.isPBasis_of_forall_mem_closure (ringExpChar K) x (Fintype.card σ) rfl ⟨t', ht'⟩ (fun f => by
    refine Subring.closure_mono ?_ (hs.2.2 f Algebra.mem_top)
    rintro _ (⟨g, -, rfl⟩ | h)
    · exact Or.inl ⟨g, rfl⟩
    · exact Or.inr h)
  exact h

theorem exists_isTranslationBall {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool) (hs : GeneratesOverPthPowers k x)
    (ht : HasPDegree (ringExpChar K) K (Fintype.card σ)) (hε : ∀ i, ε i = true → x i ≠ 0) :
    ∃ q : PowerSeriesHom k K σ, IsTranslationBall k q x ε := by
  classical
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K ht.1
  have : Fact (ringExpChar K).Prime := ⟨hpp⟩
  obtain ⟨T0, ⟨hT0, hc0⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (ringExpChar K) K x (isPBasis_of_generatesOverPthPowers x hs ht)
  let a : σ → K := fun i => if ε i then x i else 1
  refine ⟨Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom ((rescale a).comp T0), fun f => ?_, hs, ht, fun i => ?_, hε⟩
  · show constantCoeff (rescale a (T0 f)) = f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, hc0]
  · show rescale a (T0 (x i)) = _
    rw [hT0 i, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, rescale_C,
      rescale_X]
    by_cases h : ε i <;> simp [a, h, mul_add]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledBallIsCarried
