import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.QuasiProjectiveDataOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.functionFieldTrdegFinite : TorusFrameHypotheses.FunctionFieldTrdegFinite Λ p κ red sb tb φb := by
  intro _ K _ _ _ F _
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, -⟩, -⟩ := F.var
  exact RadiusTorsorChartBase.trdeg_lt_alephZero_of_isNormalAffineChart A (hch A hA)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorDominatesBase (hD : FrobeniusLiftBase Λ p κ red sb tb φb) : TorusFrameHypotheses.RadiusTorsorDominatesBase Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V _ _ _ _ R' hR'
  obtain ⟨A, m₁, m₂, hRadiusTorsor, hR'B⟩ := hR'
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hs := hB.spec_iff.1 hR'B
  have hloc : IsLocalSubalgebra (comapBase (K := K) R') := RadiusTorsorChartBase.isLocalSubalgebra_comapBase hs.1
  have hAle : A ≤ comapBase (K := K) R' := fun a ha => hs.2.1 (RadiusTorsorChartBase.algebraMap_mem_radiusTorsorChart ha)
  obtain ⟨R, hR, hdom⟩ := (hB.centre hloc hAle).exists
  exact ⟨R, hRadiusTorsor.2.2.1 hR, hdom⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsRadiusTorsor_of_existsRadiusTorsorFrame (hFN : FiniteNormalization Λ) (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ tb) : TorusFrameHypotheses.ExistsRadiusTorsor Λ p κ red sb tb φb := by
  intro hD K _ _ _ F hF r₀ hr
  have := hD.charZero
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD
  have hN2 := BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hD hFN
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hinj : Function.Injective (algebraMap Λ (RatFunc K)) := by
    rw [IsScalarTower.algebraMap_eq Λ K (RatFunc K)]
    exact (algebraMap K (RatFunc K)).injective.comp (FaithfulSMul.algebraMap_injective Λ K)
  have : FaithfulSMul Λ (RatFunc K) := (faithfulSMul_iff_algebraMap_injective Λ _).2 hinj
  have hp0 : (F.p : K) ≠ 0 := by
    have : (F.p : Λ) ≠ 0 := Nat.cast_ne_zero.2 F.p_prime.ne_zero
    intro h; apply this
    apply FaithfulSMul.algebraMap_injective Λ K
    simpa using h
  have hmono : ∀ R ∈ F.X, (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, F.π R = spanIn R {m}) ∧
      ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, (unitIdeal : IdealSheaf Λ K) R = spanIn R {m} := by
    intro R hR
    refine ⟨?_, 1, ToricResolution.SimplicialReduction.one_mem_boundaryMonoid_pullback F.var F.idl R, (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm⟩
    obtain ⟨g, hg⟩ := F.pinv R hR
    have hpull : pullback F.X F.π R = F.π R := hI.pull_self F.var F.idl hR
    have hgR : g ∈ F.π R := by rw [hg]; exact Submodule.subset_span rfl
    refine ⟨g, ⟨ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F.var F.idl hR hgR, ?_, ?_⟩, hg⟩
    · rintro rfl
      have h := F.pπ R hR
      rw [hg] at h
      simp [spanIn] at h
      exact hp0 h
    · intro f hf
      rw [hpull] at hf
      refine ⟨ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F.var F.idl hR hf, 1, ?_⟩
      rw [pow_one, ← hg]; exact hf
  have hinv1 : F.G.IsHomogeneousIdeal F.X (unitIdeal : IdealSheaf Λ K) := by
    intro A _ _ _
    refine ⟨{1}, ?_, ?_, fun R _ => (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm⟩
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact A.one_mem
    · intro f hf; rw [Set.mem_singleton_iff.mp hf]; exact ⟨0, F.G.one⟩
  obtain ⟨F', hX, hπ, hp', hgr, hT, hchart, -, -⟩ := hRadiusTorsorFrame K 0 F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal F.X F.X F.π unitIdeal r₀
    (ModelProperties.isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal hI hN2 F.toEquivariantBoundaryVariety).1 (ToricResolution.StarShape.isOpenSubspace_self F.var) ⟨_, hV.top F.var⟩ F.inv hr F.idl
    (ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _) F.πinv hinv1 (fun R hR => ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F.var F.idl hR) hmono
    (RatFunc K) RatFunc.X RatFunc.transcendental_X RatFunc.adjoin_X
  exact ⟨RatFunc K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, F', RatFunc.X,
    RatFunc.transcendental_X, RatFunc.adjoin_X, hX, hπ, hp', hgr, hT, fun A m₁ m₂ h => (hchart A m₁ m₂ h).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusQuotientIsUnitOverTorsor (hD : FrobeniusLiftBase Λ p κ red sb tb φb) : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V _ hT _ hO hL R hR
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  obtain ⟨R₂, hR₂, hd⟩ := hO R hR
  rw [hT.2.2.1] at hR₂
  obtain ⟨A, m₁, m₂, hRadiusTorsor, hR₂B⟩ := hR₂
  have hu := hT.2.2.2.2.2.2.2 A m₁ m₂ hRadiusTorsor R₂ hR₂B
  have hs := hB.spec_iff.1 hR₂B
  have hAle : A ≤ comapBase (K := K) R₂ := fun a ha => hs.2.1 (RadiusTorsorChartBase.algebraMap_mem_radiusTorsorChart ha)
  obtain ⟨R₀, hR₀A, hd₀⟩ := (hB.centre (RadiusTorsorChartBase.isLocalSubalgebra_comapBase hs.1) hAle).exists
  have hR₀X : R₀ ∈ F.X := hRadiusTorsor.2.2.1 hR₀A
  have hdS : Dominates (comapBase (K := K) R) R₀ := RadiusTorsorChartBase.dominates_trans (RadiusTorsorChartBase.dominates_comapBase hd) hd₀
  have hπ₀ := hRadiusTorsor.2.2.2.2.2.2.2 R₀ hR₀A
  have hm₂ : m₂⁻¹ ∈ R₀ ∧ m₂ ≠ 0 := by
    have h1 : (1 : K) ∈ spanIn R₀ {m₂} := by rw [← hπ₀.2]; exact R₀.one_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    have hne : m₂ ≠ 0 := by rintro rfl; simp at hc
    refine ⟨?_, hne⟩
    have : m₂⁻¹ = (c : K) := by rw [← mul_one m₂⁻¹, ← hc]; field_simp
    rw [this]; exact c.2
  refine ⟨m₁ / m₂, ?_, ?_⟩
  · have hset : {f | ∃ R₁ ∈ F.X, Dominates (comapBase (K := K) R) R₁ ∧ f ∈ F.π R₁} = F.π R₀ := by
      ext f; constructor
      · rintro ⟨R₁, hR₁, hd1, hf⟩
        rwa [hV.dom_eq F.var hR₁ hR₀X (RadiusTorsorChartBase.isLocalSubalgebra_comapBase (hL R hR)) hd1 hdS] at hf
      · intro hf; exact ⟨R₀, hR₀X, hdS, hf⟩
    show spanIn R _ = _
    rw [hset, hπ₀.1]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap K K₂ ((c : K) * m₂), hdS.1 (R₀.mul_mem c.2 (ToricResolution.SimplicialReduction.le_of_mem_spec hR₀A hRadiusTorsor.2.2.2.2.1))⟩, ?_⟩
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]
      simp only [map_mul, map_div₀]
      have : algebraMap K K₂ m₂ ≠ 0 := by simpa using hm₂.2
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.subset_span ⟨m₁ / m₂, Submodule.mem_span_singleton.2 ⟨⟨m₂⁻¹, hm₂.1⟩, ?_⟩, rfl⟩
      rw [Subalgebra.smul_def, smul_eq_mul]; ring
  · have heq : T ^ r₀ / algebraMap K K₂ (m₁ / m₂) = algebraMap K K₂ (m₂ / m₁) * T ^ r₀ := by
      rw [map_div₀, map_div₀, div_eq_mul_inv, inv_div, mul_comm]
    rw [heq]
    exact ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.nonemptyQuasiProjectiveSections (hFN : FiniteNormalization Λ) : TorusFrameHypotheses.NonemptyQuasiProjectiveSections Λ p κ red sb tb φb := by
  intro hD K _ _ _ F hF
  refine JacobianCriterion.SncLeaves.RadiusTorsorFrame.CubeQuasiProjectivity.nonemptyQuasiProjectiveData_of_frobeniusLiftBase hD hFN K K F.toEquivariantBoundaryVariety F.toEquivariantBoundaryVariety Function.bijective_id hF.1 ?_ fun f => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure.piece_zero_eq_top_of_rank_zero F.G]; trivial
  have : ∀ A : Subalgebra Λ K, mapToExtensionField (K' := K) A = A := fun A => by ext x; simp [mapToExtensionField]
  simp [this]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
