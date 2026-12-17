import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelSetCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AdmissibleIdealProducts
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem tube_mono {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A B : PointSpace k K} (h : A ⊆ B) : F.tube A ⊆ F.tube B := by
  rintro w ⟨h1, h2, R, hR, hc⟩
  exact ⟨h1, h2, R, h hR, hc⟩

theorem mem_comapBase_iff {R' : Subalgebra k K'} {f : K} : f ∈ comapBase (K := K) R' ↔ algebraMap K K' f ∈ R' := by
  unfold comapBase
  rw [Subalgebra.mem_comap]
  rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {f : K} : IsUnitIn (comapBase (K := K) R') f ↔ IsUnitIn R' (algebraMap K K' f) := by
  unfold IsUnitIn
  rw [mem_comapBase_iff, mem_comapBase_iff, map_inv₀]
  simp only [ne_eq, map_eq_zero_iff _ (algebraMap K K').injective]

theorem isCentredAt_comapBase {w' : LocalSeminorm k K'} {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) {R' : Subalgebra k K'} (hc : w'.IsCentredAt R') :
    w.IsCentredAt (comapBase (K := K) R') := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hres.1]
    intro x hx
    rw [mem_comapBase_iff] at hx ⊢
    exact hc.1 hx
  · rw [mem_comapBase_iff] at hf
    rw [hres.2 f, isUnitIn_comapBase_iff]
    exact hc.2 _ hf
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isBlowupModel_normalizedBlowup_extendByClosure (hB : ChartAxioms k) (hv : VarietyProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {J : IdealSheaf k K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hVne : V.Nonempty)
    (hVinv : F.G.IsCoveredByHomogeneousCharts V) (hQ : F.IsAdmissibleIdeal V J) :
    F.IsBlowupModel (normalizedBlowup W (extendByClosure V J)) ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W (extendByClosure V J)) ∧ (normalizedBlowup V J).Nonempty ∧
      F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V J) ∧ ∀ w ∈ F.tube V, ∃ R ∈ normalizedBlowup V J, w.IsCentredAt R := by
  obtain ⟨hQcl, hcleq⟩ := hm.closeUp K j F W V J hW hVW hVne hVinv hQ
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hcong : normalizedBlowup V J = normalizedBlowup V (extendByClosure V J) := hN.congr (fun R hR => (hcleq R hR).symm)
  have hres := hN.res hWv hQcl.1 hVW
  have hW1 : F.IsBlowupModel (normalizedBlowup W (extendByClosure V J)) := hm.isModel_blowup hW hQcl
  have hVv : IsNormalVariety V := hv.openVar K V W hWv hVW hVne
  refine ⟨hW1, ?_, normalizedBlowup_nonempty hB hv hN hN2 hVv hQ.1 hVne, (hN.var hVv hQ.1).2.2.2 F.G hVinv hQ.2.1, ?_⟩
  · rw [hcong]; exact hres.2
  · intro w hw
    have hwW : w ∈ F.tube W := tube_mono F hVW.1 hw
    rw [(hm.var hW).2.2.2.2.1] at hwW
    obtain ⟨R₁, ⟨hR₁, hc₁⟩, -⟩ := hm.centre hW1 hwW
    obtain ⟨R₂, hR₂, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR₁
    have hc₂ : w.IsCentredAt R₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc₁ hd
    obtain ⟨-, -, R₀, hR₀, hc₀⟩ := hw
    have he : R₂ = R₀ := hp.cen_uniq hWv hR₂ (hVW.1 hR₀) hc₂ hc₀
    refine ⟨R₁, ?_, hc₁⟩
    rw [hcong, hres.1]
    exact ⟨hR₁, R₀, hR₀, he ▸ hd⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent
