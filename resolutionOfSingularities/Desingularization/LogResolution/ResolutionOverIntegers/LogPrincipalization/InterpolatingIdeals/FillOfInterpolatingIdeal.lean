import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CoordinateGeneratedFunctions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CoordinateGeneration

theorem fill_of_glue_slice (G : Desingularization.Patching.UniformizationData) (hG : G.CanGlue) (hS : G.SliceExtension) (i : ℕ) (hP : HasFamilyExtension G (i+1))
    (hC : ∀ w : G.L 0, ∃ Ψ, IsInterpolatingIdeal G i w Ψ) (k : ℕ) : G.FillsCube i k := by
  intro K _ _ w _
  obtain ⟨Ψ, sTh, hTh, hcore⟩ := hC w
  refine ⟨Ψ, fun B Ξ J hB => ?_⟩
  have hCs : Desingularization.Patching.UniformizationData.IsSaturated (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) := Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_cube (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_levelClass w) B (i+1)
  obtain ⟨ψ, f, hf, hψ, hU, hbd⟩ := exists_qFunction_sublevel_cube_subset (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_levelClass w).1 B i
    ((G.see_open Ξ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J)).inter (G.see_open Ξ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ))) hB
  have hψU : Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAllFunction ψ := SeenByAllFunction.isSeenByAllFunction hψ
  have hK₀c : IsCompact (Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f) := Desingularization.Patching.UniformizationData.SeenByAllFunctions.isCompact_sublevel hCs.1 ψ f
  obtain ⟨α, β, XX, hα, hαβ, hβ, hX⟩ := hcore Ξ _ hK₀c (fun u hu => Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase_mem_of_mem_cube hu.1)
    (fun u hu => (hU hu).2)
  obtain ⟨m, hm, hm1, hm2, hm3⟩ := exists_slicing_qFunction ψ hψ hα hαβ hβ hf
  have hmU : Desingularization.Patching.UniformizationData.SeenByAllFunctions.IsSeenByAllFunction m := SeenByAllFunction.isSeenByAllFunction hm
  have hThd : ∀ u, u ∈ G.See sTh (G.one (i+1)) := fun u => G.see_sub _ _ (hTh u)
  obtain ⟨r₁, g0, g1, g2⟩ := hS (i+1) (Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f)
    (Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f) ψ (f/3)) (Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f) ψ (2*f/3))
    m (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) XX Ξ sTh hK₀c (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isCompact_sublevel hK₀c ψ _) (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isCompact_superlevel hK₀c ψ _)
    (fun u hu => hu.1) (fun u hu => hu.1) (fun u _ => hm1 u)
    (fun u hu _ => by
      have h0 : u ∈ G.See XX (G.pull (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ)) := (hX u hu).1
      have h1 := G.see_sub _ _ h0
      exact ⟨hm.1.mem_seenLocus_pullback h1, hm.2.mem_seenLocus_pullback h1, h0⟩)
    (fun u hu => hmU.seenLocus_one_subset_seenLocusFun Ξ (G.see_sub _ _ (hU hu.1).2))
    (fun u _ => hmU.seenLocus_one_subset_seenLocusFun sTh (hThd u))
    (fun u hu e => (hX u hu.1).2.1 (by rw [e]; exact hm2 _ hu.2))
    (fun u hu e => (hX u hu.1).2.2 (by rw [e]; exact hm3 _ hu.2))
  obtain ⟨r, k1, k2⟩ := hG (i+1) (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ (2*f/3) f r₁ sTh hCs.1 (by linarith)
    (fun u hu => hψU.seenLocus_one_subset_seenLocusFun r₁ (G.see_sub _ _ (g0 hu)))
    (fun u _ => hψU.seenLocus_one_subset_seenLocusFun sTh (hThd u))
    (fun u hu => g2 hu)
  have rΨ : Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ G.See r (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) := fun u hu => by
    rcases le_total (ψ.logAbs u) f with h | h
    · exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_seenLocus_of_mem_equivLocus (k1 ⟨hu, h⟩) (g0 ⟨hu, h⟩)
    · exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_seenLocus_of_mem_equivLocus (k2 ⟨hu, by linarith⟩) (hTh u)
  have rΞ : ∀ u ∈ Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B (i+1), u ∈ Desingularization.Patching.UniformizationData.equivLocus r Ξ := fun u hu => by
    have hc := Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu
    have h0 := hbd u hu
    have hK : u ∈ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f := ⟨hc, by linarith⟩
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (k1 hK) (g1 ⟨hK, by linarith⟩)
  obtain ⟨t₀, -, ⟨p1, p2, p3⟩, -⟩ := hP 0 (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) Fin.elim0 (Desingularization.Patching.UniformizationData.QFunction.one G (i+1)) 0 1
    (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J) r Fin.elim0 hCs (fun l => l.elim0) one_pos
    (fun u hu => Desingularization.Patching.UniformizationData.mem_seenLocusFun_one (G.see_sub _ _ (rΨ hu))) (fun l => l.elim0) (fun l => l.elim0)
  refine ⟨t₀, p1, fun u hu => ?_⟩
  have hc := Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu
  have hrJ : u ∈ G.See r (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J) := Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_seenLocus_of_mem_equivLocus (rΞ u hu) (hB hu).1
  exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans ⟨p2 hc, p3 ⟨hc, hrJ⟩⟩ (rΞ u hu)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
