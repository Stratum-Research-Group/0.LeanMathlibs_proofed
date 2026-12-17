import Desingularization.SemistableReduction.Patching.LogBlowupPointTransitivity
import Desingularization.FunctorialResolution.BlockChains.Patching.LogBlowupPointOfIntegralClosure
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.LogBlowupPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k)
include L

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isOpenSubspace_self {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => L.var.pt F.var hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.pullback_boundaryIdeal_subset_spanIn {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R S : Subalgebra k K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (lS : BirationalAlgebra.IsLocalSubalgebra S) (hSR : Desingularization.LogRegularModels.Dominates S R) :
    Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R ∧ (∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, f ∈ Desingularization.LogRegularModels.pullback F.X F.π S) ∧
      Desingularization.LogRegularModels.pullback F.X F.π S ⊆ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π R) := by
  have hX := F.var
  have ptR := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.spanIn R (F.π R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : Desingularization.LogRegularModels.pullback F.X F.π S = Desingularization.LogRegularModels.spanIn S (F.π R0) := L.idls.pull_at hX hR0 lS (dominates_trans hSR dRR0)
  have h0 : F.π R0 ⊆ R0 := (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isOpenSubspace_self L F) F.idl hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact spanIn_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ subset_spanIn R _ hy) hx

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_trans {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {R S T : Subalgebra k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (hg : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R) (h1 : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S)
    (h2 : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) S T) : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R T := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L F.var hs.1 hR
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := h1
  obtain ⟨dTS, E', hE'f, hE'm, hTE'⟩ := h2
  have lS := (hB.spec_iff.1 hSE).1
  obtain ⟨hπR, hπRS, hπSR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.pullback_boundaryIdeal_subset_spanIn L hs hR lS dSR
  obtain ⟨D, hDf, hD⟩ := exists_finite_adjoin_laurentMonomial_eq C.e (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (fun m hm => let ⟨a, _, h⟩ := L.monoForm K _ R ptR C m hm; ⟨a, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨ptS, C', φ, hφs, hφu, -⟩ :=
    exists_logCoordinates_of_mem_spec_normalization_adjoin hB L.goodChart L.chartGood L.chartSat ptR hπR hπRS hπSR C D hDf hSE
  have hMS : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) S, ∃ a, Desingularization.LogRegularModels.IsUnitIn S (m / laurentMonomial C.e a) := by
    intro m hm
    obtain ⟨b, -, hb⟩ := L.monoForm K _ S ptS C' m hm
    obtain ⟨a, rfl⟩ := hφs b
    refine ⟨a, ?_⟩
    have h := isUnitIn_mul hb (isUnitIn_inv (hφu a))
    have e : m / laurentMonomial C'.e (φ a) * (laurentMonomial C.e a / laurentMonomial C'.e (φ a))⁻¹ = m / laurentMonomial C.e a := by
      have := laurentMonomial_ne_zero C'.e (φ a); have := laurentMonomial_ne_zero C.e a; field_simp
    rwa [e] at h
  obtain ⟨D', hD'f, hD'⟩ := exists_finite_adjoin_laurentMonomial_eq C.e _ hMS hE'f hE'm
  rw [hD'] at hTE'
  have hl1 := (hB.spec_iff.1 hSE).2
  have hl2 := isLocalizationOf_normalization hB L.icl (isLocalizationOf_adjoin hl1 (laurentMonomial C.e '' D'))
  have heq : Desingularization.LogRegularModels.normalization (Algebra.adjoin k
      ((Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D)) : Set K) ∪ laurentMonomial C.e '' D')) =
      Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (laurentMonomial C.e '' D ∪ laurentMonomial C.e '' D'))) := by
    apply le_antisymm
    · refine normalization_le hB (Algebra.adjoin_le ?_) (isNormal_normalization hB _)
      rintro z (hz | hz)
      · exact normalization_mono hB (Algebra.adjoin_mono
          (Set.union_subset_union_right _ Set.subset_union_left)) hz
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr hz)))
    · refine normalization_mono hB (Algebra.adjoin_le ?_)
      rintro z (hz | hz | hz)
      · exact Algebra.subset_adjoin (Or.inl (le_normalization _ (Algebra.subset_adjoin (Or.inl hz))))
      · exact Algebra.subset_adjoin (Or.inl (le_normalization _ (Algebra.subset_adjoin (Or.inr hz))))
      · exact Algebra.subset_adjoin (Or.inr hz)
  rw [heq] at hl2
  obtain ⟨lT, hl3⟩ := hB.spec_iff.1 hTE'
  have hT := hB.spec_iff.2 ⟨lT, isLocalizationOf_trans hl2 hl3⟩
  refine ⟨dominates_trans dTS dSR, laurentMonomial C.e '' D ∪ laurentMonomial C.e '' D', (hDf.image _).union (hD'f.image _), ?_, hT⟩
  rintro x (⟨d, -, rfl⟩ | ⟨d, -, rfl⟩) <;>
  · obtain ⟨q, hq, hdq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents.exists_mem_add_mem_of_closure_eq_top C.gen d
    have m1 := (L.monomialsMemMono K _ R ptR hπR C _ hdq).1
    have m2 := (L.monomialsMemMono K _ R ptR hπR C _ hq).1
    refine ⟨_, m1, _, m2, ?_⟩
    rw [← laurentMonomial_sub, add_sub_cancel_right]

end
end Desingularization.SemistableReduction.Cubes.LogBlowupPoint
