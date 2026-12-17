import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InvariantIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace UntiltRestriction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion

section
variable {Λ K : Type u} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)] [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.ne_zero_and_div_mem_of_isRadiusTorsorChartData {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {A : Subalgebra Λ K} {m₁ m₂ : K}
    (hD : IsRadiusTorsorChartData F.G F.X F.π unitIdeal A m₁ m₂) : m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ / m₂ ∈ A := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms Λ
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hπ : IsCoherentIdeal F.X F.π := (hM.self F).2.1
  have htop : (⊤ : Subalgebra Λ K) ∈ spec A := hb.top hD.1.2.1
  have h₁ : m₁ ≠ 0 := by
    intro h0
    obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hπ A hD.1 hD.2.2.1
    have e := (hD.2.2.2.2.2.2.2 ⊤ htop).1
    rw [hS ⊤ htop, h0] at e
    have hf : f ∈ spanIn (⊤ : Subalgebra Λ K) S := Submodule.subset_span hfS
    rw [e] at hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
    apply hf0
    rw [← hc]
    simp
  have h₂ : m₂ ≠ 0 := by
    intro h0
    have e := (hD.2.2.2.2.2.2.2 ⊤ htop).2
    rw [h0] at e
    have h1 : (1 : K) ∈ (unitIdeal : IdealSheaf Λ K) (⊤ : Subalgebra Λ K) := Subalgebra.one_mem _
    rw [e] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    simp at hc
  refine ⟨h₁, h₂, hb.mem_local.2 fun R hR => ?_⟩
  obtain ⟨e1, e2⟩ := hD.2.2.2.2.2.2.2 R hR
  have hm₁ : m₁ ∈ R := by
    have hsub := (hI.at_pt hXo hπ (hD.2.2.1 hR)).1
    exact hsub (by rw [e1]; exact Submodule.subset_span rfl)
  have h1 : (1 : K) ∈ (unitIdeal : IdealSheaf Λ K) R := Subalgebra.one_mem _
  rw [e2] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hc' : (c : K) * m₂ = 1 := hc
  have hinv : m₂⁻¹ = (c : K) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ h₂]; exact hc'
  rw [div_eq_mul_inv, hinv]
  exact mul_mem hm₁ c.2

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)] [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.exists_homogeneous_chart_isGeneratedOn_pullToExtension {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} {T : K₂} {r₀ : ℕ}
    (hTo : IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂) (hr : 0 < r₀) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal F.X J)
    (hJi : F.G.IsHomogeneousIdeal F.X J) {R' : Subalgebra Λ K₂} (hR' : R' ∈ F₂.X) :
    ∃ B S, ToricExtension.IsNormalAffineChart B ∧ F₂.G.IsHomogeneous B ∧ R' ∈ spec B ∧ IsGeneratedOn B (pullToExtension F.X J) S ∧ (∀ f ∈ S, IsHomogeneous F₂.G f) ∧
      ∃ f ∈ S, f ≠ 0 := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  obtain ⟨_, hadj, hX2, -, -, hup, hTd, -⟩ := hTo
  rw [hX2] at hR'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR'
  obtain ⟨h₁, h₂, hq⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hD
  have hBc := RadiusTorsor.isNormalAffineChart_radiusTorsorChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizationFinite Λ) hD.1 h₁ h₂ hr hq hadj
  have hBi := ExtendedGrading.isHomogeneous_radiusTorsorChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.gradingProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizationInvariant Λ) hD h₁ h₂ hr hq hadj hup hTd
  obtain ⟨S, -, ⟨hSA, hgen⟩, hhom, hne, hSne⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ).inv_fin hJ hJi hD.1 hD.2.1 hD.2.2.1
  refine ⟨_, (algebraMap K K₂) '' S, hBc, hBi, hRB, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact algebraMap_mem_radiusTorsorChart (hSA ha)
  · intro R'' hR''
    obtain ⟨R₀, hR₀, hd, e⟩ := pullToExtension_eq_spanIn_image hXv hD.2.2.1 (fun a ha => algebraMap_mem_radiusTorsorChart ha) hR'' J
    rw [e, hgen R₀ hR₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_image_spanIn R'' hd.1 S]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨l, hl⟩ := hhom s hs
    exact ⟨_, hup l s hl⟩
  · obtain ⟨s, hs⟩ := hSne
    exact ⟨_, ⟨s, hs, rfl⟩, (map_ne_zero _).2 (hne s hs)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.exists_dominated_point_pullToExtension_eq_spanIn {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} {T : K₂} {r₀ : ℕ}
    (hTo : IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂) (J : IdealSheaf Λ K) {R' : Subalgebra Λ K₂} (hR' : R' ∈ F₂.X) :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A m₁ m₂ ∧ ∃ R₀ ∈ spec A, Dominates (comapBase (K := K) R') R₀ ∧
      pullToExtension F.X J R' = spanIn R' ((algebraMap K K₂) '' J R₀) := by
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  rw [hTo.2.2.1] at hR'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR'
  exact ⟨A, m₁, m₂, hD, pullToExtension_eq_spanIn_image hXv hD.2.2.1 (fun a ha => algebraMap_mem_radiusTorsorChart ha) hRB J⟩

end
end UntiltRestriction

section
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.pullUpAlongRadiusTorsor : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullToExtensionInvertibleOfTorsor Λ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ J hTo _ hr hJ hJi hJp
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties Λ
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties Λ
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hX2v : IsNormalVariety F₂.X := (hM.var (hM.self F₂).1).1
  have hX2o : IsOpenSubspace F₂.X F₂.X := ⟨subset_rfl, fun R hR => hV.pt hX2v hR⟩
  have hpt : ∀ R' ∈ F₂.X, ∃ R₀ ∈ F.X, Dominates (comapBase (K := K) R') R₀ ∧
      pullToExtension F.X J R' = spanIn R' ((algebraMap K K₂) '' J R₀) := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hD, R₀, hR₀, hd, e⟩ := UntiltRestriction.exists_dominated_point_pullToExtension_eq_spanIn hTo J hR'
    exact ⟨R₀, hD.2.2.1 hR₀, hd, e⟩
  refine ⟨hI.loc fun R' hR' => ?_, hI.inv_loc fun R' hR' => ?_, fun R' hR' => ?_,
    fun S hS ⟨R₀, hR₀, hSR₀⟩ => ?_⟩
  · obtain ⟨B, S, h1, -, h3, h4, -, h6⟩ := UntiltRestriction.exists_homogeneous_chart_isGeneratedOn_pullToExtension hTo hr hJ hJi hR'
    exact ⟨B, S, h1, h3, h4, h6⟩
  · obtain ⟨B, S, h1, h2, h3, h4, h5, -⟩ := UntiltRestriction.exists_homogeneous_chart_isGeneratedOn_pullToExtension hTo hr hJ hJi hR'
    exact ⟨B, S, h1, h2, h3, h4, h5⟩
  · obtain ⟨R₀, hR₀, hd, e⟩ := hpt R' hR'
    obtain ⟨f, hf, hf0, hJf⟩ := hJp R₀ hR₀
    refine ⟨algebraMap K K₂ f, hd.1 hf, (map_ne_zero _).2 hf0, ?_⟩
    rw [e, hJf, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_image_spanIn R' hd.1, Set.image_singleton]
  · obtain ⟨R₁, hR₁, hd, -⟩ := hpt R₀ hR₀
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullback_pullToExtension hV hI hXv hX2v hR₀ hS hSR₀ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase hS)
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hX2o hR₀)) hR₁ hd

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
