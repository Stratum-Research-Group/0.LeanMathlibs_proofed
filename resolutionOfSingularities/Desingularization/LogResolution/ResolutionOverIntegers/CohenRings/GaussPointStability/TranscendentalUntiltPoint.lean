import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendentalExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.comapBase_extensionSubalgebra (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    comapBase (K := K') (extensionSubalgebra P T hT t) = P.R := by
  ext f
  rw [comapBase, Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom']
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := mem_extensionSubalgebra_iff.mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalNonvanishingSubmonoid P t) y
    have hι := evalAtElement_eq_mul_liftEvalAtElement_mk P T hT t a s
    simp only at hy
    rw [hy] at hι
    have hpoly : a.map (P.R.val : P.R →+* K') = C f * (s : P.R[X]).map (P.R.val : P.R →+* K') := by
      apply transcendental_iff_injective.mp hT
      rw [map_mul, aeval_C, ← evalAtElement_eq_aeval, ← evalAtElement_eq_aeval, hι, mul_comm]
    obtain ⟨i, hi⟩ : ∃ i, P.η ((s : P.R[X]).coeff i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply mem_evalNonvanishingSubmonoid_iff.mp s.2
      rw [evalAtPoint, coe_eval₂RingHom, eval₂_eq_sum_range]
      exact Finset.sum_eq_zero (fun i _ => by rw [hall i, zero_mul])
    have hu : IsUnitIn P.R ((s : P.R[X]).coeff i : K') := by
      by_contra h
      exact hi ((P.ker _).mpr h)
    have hc := congrArg (fun q => q.coeff i) hpoly
    simp only [coeff_map, coeff_C_mul] at hc
    have hfe : f = ((a.coeff i : P.R) : K') * ((s : P.R[X]).coeff i : K')⁻¹ := by
      have hc' : ((a.coeff i : P.R) : K') = f * (((s : P.R[X]).coeff i : P.R) : K') := hc
      rw [hc']
      field_simp [hu.2.1]
    rw [hfe]
    exact P.R.mul_mem (a.coeff i).2 hu.2.2
  · intro hf
    exact algebraMap_mem_extensionSubalgebra P T hT t hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.untiltPointLiesOver_extendByTranscendental (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    UntiltPointLiesOver (extendByTranscendental P T hT t) P := by
  refine ⟨comapBase_extensionSubalgebra P T hT t, fun f h h'' a => ?_⟩
  show untiltFieldNorm V P.ξ (extensionHom P T hT t ⟨_, h''⟩ - _) = _
  rw [extensionHom_algebraMap_of_mem P T hT t h h'']
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isTiltAt_extendByTranscendental_teichmuller (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (c : O) :
    IsTiltAt (extendByTranscendental P T hT (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c)))) T c :=
  ⟨element_mem_extensionSubalgebra P T hT _, extensionHom_element P T hT _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extendByTranscendental_support (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    (extendByTranscendental P T hT t).R = extensionSubalgebra P T hT t := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extendByTranscendental_seminorm_algebraMap (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) (f : K') :
    (extendByTranscendental P T hT t).seminorm (algebraMap K' K'' f) = P.seminorm f := by
  unfold UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have h'' := algebraMap_mem_extensionSubalgebra P T hT t hf
    split_ifs with h1
    · show ((untiltFieldNorm V P.ξ (extensionHom P T hT t ⟨_, h1⟩) : ℝ)) = _
      rw [extensionHom_algebraMap_of_mem P T hT t hf h1]
    · exact absurd h'' h1
  · have h'' : algebraMap K' K'' f ∉ extensionSubalgebra P T hT t := by
      intro h
      rw [← comapBase_extensionSubalgebra P T hT t] at hf
      exact hf (by rw [comapBase, Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom']; exact h)
    split_ifs with h1
    · exact absurd h1 h''
    · rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
