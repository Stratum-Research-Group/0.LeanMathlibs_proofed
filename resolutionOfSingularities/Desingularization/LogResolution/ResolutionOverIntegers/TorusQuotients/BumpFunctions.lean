import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormRatio
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Real
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_piece_zero_of_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have hsup : (⨆ l, G.pc l) = G.pc 0 := by
    rw [iSup_unique]; congr 1; exact Subsingleton.elim _ _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have := G.mul _ _ _ _ ha (G.inv _ _ hb)
  simpa [div_eq_mul_inv] using this

theorem isHomogeneousIdeal_of_zero (F : EquivariantBoundaryVariety k K 0) {V : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) : F.G.IsHomogeneousIdeal V J := by
  intro A hA _ hAV
  obtain ⟨S, -, hSA, -, hS⟩ := h A hA hAV
  exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero_of_zero _ f⟩, hS⟩

theorem isAdmissibleIdeal_iff_of_zero (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (F : EquivariantBoundaryVariety k K 0) {J : IdealSheaf k K} :
    F.IsAdmissibleIdeal F.X J ↔ IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π := by
  have e : ∀ R ∈ F.X, pullback F.X F.π R = F.π R := fun R hR => CoherentIdeal.pullback_self_eq hB hG hV F.var F.idl hR
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, fun R hR => by rw [← e R hR]; exact h3 R hR⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, isHomogeneousIdeal_of_zero F h1, fun R hR => by rw [e R hR]; exact h3 R hR⟩

theorem inseparable_of_idealNorm_eq {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w w' : LocalSeminorm k K}
    (h : ∀ J, IsCoherentIdeal F.X J → IsCosupportedIn F.X J F.π → idealNorm F.X J w = idealNorm F.X J w') : @Inseparable _ F.topology w w' := by
  let _ := F.topology
  rw [inseparable_def]
  simp only [nhds_iInf, nhds_induced]
  congr 1; funext J; rw [h J.1 J.2.1 J.2.2]

theorem exists_isAdmissibleIdeal_idealNorm_ne_of_zero (hTubeCont : TubeTopologyContinuity k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (F : EquivariantBoundaryVariety k K 0) {w w' : LocalSeminorm k K}
    (hw : w ∈ F.normSphere) (hw' : w' ∈ F.normSphere) (hne : w ≠ w') : ∃ J, F.IsAdmissibleIdeal F.X J ∧ idealNorm F.X J w ≠ idealNorm F.X J w' := by
  by_contra hc
  push Not at hc
  exact hne ((hTubeCont.lcompact K 0 F).2.1 w hw w' hw'
    (inseparable_of_idealNorm_eq F fun J h1 h2 => hc J ((isAdmissibleIdeal_iff_of_zero hB hG hV F).2 ⟨h1, h2⟩)))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
