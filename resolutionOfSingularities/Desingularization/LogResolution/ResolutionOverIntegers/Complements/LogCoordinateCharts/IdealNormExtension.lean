import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealNorm_unitIdeal {X : PointSpace k K} {w : LocalSeminorm k K} (h : ∃ R ∈ X, w.IsCentredAt R) : idealNorm X unitIdeal w = 1 := by
  obtain ⟨R, hR, hc⟩ := h
  unfold idealNorm
  refine IsGreatest.csSup_eq ⟨⟨R, hR, hc, 1, R.one_mem, w.one.symm⟩, ?_⟩
  rintro t ⟨R', -, hc', f, hf, rfl⟩
  exact (hc'.2 f hf).1

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [FaithfulSMul k K']

theorem idealNorm_congr {W : PointSpace k K'} {J J' : IdealSheaf k K'} (h : ∀ R ∈ W, J R = J' R) (w : LocalSeminorm k K') :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR) ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem pullToExtension_congr {X : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ X, J R = J' R) (R' : Subalgebra k K') :
    pullToExtension X J R' = pullToExtension X J' R' := by
  unfold pullToExtension
  congr 3
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem idealNorm_pullToExtension (X₀ : PointSpace k K) (X' : PointSpace k K') (J : IdealSheaf k K) (w' : LocalSeminorm k K') (w : LocalSeminorm k K)
    (hX₀ : IsNormalVariety X₀) (hJ : IsCoherentIdeal X₀ J) (hlies : ∀ R' ∈ X', IsLocalSubalgebra R' ∧ ∃ R ∈ X₀, Dominates (comapBase R') R)
    (hex : ∃ R' ∈ X', w'.IsCentredAt R') (hres : w'.RestrictsTo w) : idealNorm X' (pullToExtension X₀ J) w' = idealNorm X₀ J w := by
  obtain ⟨R', hR', c'⟩ := hex
  obtain ⟨-, R, hR, hd⟩ := hlies R' hR'
  have c := ToricExtensionTube.isCentredAt_of_dominates hd hres c'
  obtain ⟨g, hg, S, -, hb, e⟩ := ValuativePointProperties.exists_max_toFun_eq_idealNorm hX₀ hJ hR c
  rw [e]
  unfold idealNorm
  refine IsGreatest.csSup_eq ⟨⟨R', hR', c', algebraMap K K' g,
    Submodule.subset_span ⟨g, ⟨R, hR, hd, hg⟩, rfl⟩, hres.2 g⟩, ?_⟩
  rintro _ ⟨R₂', hR₂', c₂', h, hh, rfl⟩
  have hset : ∀ y ∈ algebraMap K K' '' {f | ∃ R ∈ X₀, Dominates (comapBase R₂') R ∧ f ∈ J R},
      y ∈ R₂' ∧ w'.v y ≤ w.v g := by
    rintro _ ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩
    have c₃ := ToricExtensionTube.isCentredAt_of_dominates hd₃ hres c₂'
    obtain rfl := eq_of_isCentredAt hX₀ hR₃ hR c₃ c
    refine ⟨hd₃.1 (hb f hf).1, ?_⟩
    rw [← hres.2 f]
    exact (hb f hf).2
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toFun_le_of_mem_span c₂' (fun y hy => (hset y hy).1) (w.nonneg g) (fun y hy => (hset y hy).2) h hh).2

theorem idealNorm_eq_of_boundaryIdeal_eq_pullToExtension (hI : IdealSheafProperties k) {j j' : ℕ} (F : EquivariantBoundaryVariety k K j) (F' : EquivariantBoundaryVariety k K' j')
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X (pullback F.X F.π) R') (hpt : ∀ R' ∈ F'.X, IsLocalSubalgebra R' ∧ comapBase R' ∈ F.X)
    {w' : LocalSeminorm k K'} {w : LocalSeminorm k K} (hc : ∃ R' ∈ F'.X, w'.IsCentredAt R') (hres : w'.RestrictsTo w) :
    idealNorm F'.X F'.π w' = idealNorm F.X F.π w := by
  rw [idealNorm_congr hπ]
  rw [idealNorm_congr (W := F'.X) (fun R' _ => pullToExtension_congr
    (fun R hR => hI.pull_self F.var F.idl hR) R')]
  exact idealNorm_pullToExtension F.X F'.X F.π w' w F.var F.idl
    (fun R' hR' => ⟨(hpt R' hR').1, comapBase R', (hpt R' hR').2, le_rfl, subset_rfl⟩) hc hres

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension
