import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
import Desingularization.CubePatching.BumpFunctions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

theorem mem_interior_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : Topology.IsInducing ι) {U : Set Y} (hU : IsOpen U) (hUr : U ⊆ range ι) {SB : Set X} {SX : Set Y}
    (h : ∀ u ∈ SB, ι u ∈ U → ι u ∈ SX) {u : X} (hu : u ∈ interior SB) (hu' : ι u ∈ U) : ι u ∈ interior SX := by
  obtain ⟨O, hO, hOe⟩ := hι.isOpen_iff.1 (isOpen_interior (s := SB))
  refine mem_interior.2 ⟨O ∩ U, ?_, hO.inter hU, ⟨?_, hu'⟩⟩
  · rintro y ⟨hyO, hyU⟩
    obtain ⟨u', rfl⟩ := hUr hyU
    have : u' ∈ interior SB := by rw [← hOe]; exact hyO
    exact h u' (interior_subset this) hyU
  · have : u ∈ ι ⁻¹' O := by rw [hOe]; exact hu
    exact this

theorem exists_finite_cover_logAbs_neg {G : Desingularization.Patching.UniformizationData.{u}} {KB W : Set (G.L 0)} (hK : Desingularization.Patching.UniformizationData.IsSaturated KB) (hW : IsOpen W) (hKW : KB ⊆ W) :
    ∃ (S : Finset KB) (β : KB → G.QFunction 0), KB ⊆ (⋃ i ∈ S, {w | (β i).logAbs w < 0}) ∧
      ∀ i ∈ S, ∀ w, (β i).logAbs w ≤ 0 → w ∈ W := by
  have key : ∀ w : KB, ∃ β : G.QFunction 0, β.logAbs w.1 < 0 ∧ ∀ w', β.logAbs w' ≤ 0 → w' ∈ W := by
    rintro ⟨w, hw⟩
    obtain ⟨β, h1, h2⟩ := Desingularization.Patching.UniformizationData.hasBumpFunctions G w W hW (fun w' hw' => hKW (hK.2 w hw hw'))
    exact ⟨β, h1 w (fun J => rfl), h2⟩
  choose β h1 h2 using key
  obtain ⟨S, hS⟩ := hK.1.elim_finite_subcover (fun i : KB => {w | (β i).logAbs w < 0})
    (fun i => isOpen_lt (Desingularization.Patching.UniformizationData.SeenByAllFunctions.continuous_logAbs _) continuous_const) (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, h1 _⟩)
  exact ⟨S, β, hS, fun i _ w hw => h2 i w hw⟩

theorem hasWalls_zero {G : Desingularization.Patching.UniformizationData.{u}} (K : Set (G.L 0)) : Desingularization.Patching.UniformizationData.HasWalls K 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
  letI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  rw [linearIndependent_unique_iff]
  exact one_ne_zero

noncomputable def negUnitIntervalBox : Desingularization.Patching.UniformizationData.LogBox := ⟨fun _ => -2/3, fun _ => -1/3, fun _ => by norm_num⟩

theorem hasJoinAtBase_of_germTransfersToBase {GX : Desingularization.Patching.UniformizationData.{u}} {P : Desingularization.Patching.UniformizationData.{u} → Prop} (hJ : ∀ GB, P GB → GB.CanJoin 0 0)
    (hG : GX.CanGlue) (hT : GermTransfersToBase GX P) : HasJoinAtBase GX := by
  intro K hK ψ x y J s t hxy hs ht
  have h0 : x < (x + y) / 2 := by linarith
  have h1 : (x + y) / 2 < y := by linarith
  set y₀ := (x + y) / 2 with hy₀
  obtain ⟨GB, hPB, ι, K', ψB, JB, sB, tB, hK', hcov, hlg, hsB, htB, hback⟩ := hT K hK ψ x y₀ y J s t h0 h1 hs ht
  obtain ⟨x', y₀', rB, a1, a2, a3, rJ, rs, rt, -⟩ := hJ GB hPB K' hK' (hasWalls_zero K') negUnitIntervalBox ψB x y₀ JB sB tB h0
    hsB htB (fun u hu => (show u ∈ (∅ : Set (GB.L 0)) from hu).elim)
  obtain ⟨r1, hr1⟩ := hback rB
  have lift : ∀ w ∈ K, x ≤ ψ.logAbs w → ψ.logAbs w ≤ y₀ → ∃ u ∈ K', ι u = w ∧ ψB.logAbs u = ψ.logAbs w ∧
      ι u ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ y₀) ψ x := by
    intro w hw hx hy
    obtain ⟨u, hu, rfl⟩ := hcov ⟨⟨hw, hy⟩, hx⟩
    exact ⟨u, hu, rfl, hlg u hu, ⟨⟨hw, hy⟩, hx⟩⟩
  have r1J : ∀ w ∈ K, x ≤ ψ.logAbs w → ψ.logAbs w ≤ y₀ → w ∈ GX.See r1 (GX.mul J (GX.mul ψ.num ψ.den)) := by
    intro w hw hx hy
    obtain ⟨u, hu, rfl, hl, hB⟩ := lift w hw hx hy
    exact ((hr1 u hu hB).1 (rJ ⟨hu, by rw [hl]; exact hx⟩))
  have hJF : ∀ (s0 : GX.Str 0) w, w ∈ GX.See s0 (GX.mul J (GX.mul ψ.num ψ.den)) → w ∈ Desingularization.Patching.UniformizationData.principalLocusQFunction s0 ψ :=
    fun s0 w h => Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 h).2
  obtain ⟨r, g1, g2⟩ := hG 0 (Desingularization.Patching.UniformizationData.superlevel K ψ x) ψ y₀' y₀ r1 t (hK.superlevel ψ x).1 a3
    (fun w hw => hJF r1 w (r1J w hw.1.1 hw.1.2 hw.2))
    (fun w hw => hJF t w (ht hw.1).1)
    (fun w hw => by
      obtain ⟨u, hu, rfl, hl, hB⟩ := lift w hw.1.1.1 hw.1.1.2 hw.1.2
      exact (hr1 u hu hB).2.2 (rt ⟨hu, by rw [hl]; exact hw.2⟩))
  refine ⟨x', y₀', r, a1, a2, by linarith, ?_, ?_, ?_⟩
  · intro w hw
    rcases le_total (ψ.logAbs w) y₀ with h' | h'
    · exact Desingularization.Patching.UniformizationData.equivLocus.mem_seenLocus (g1 ⟨hw, h'⟩) (r1J w hw.1 hw.2 h')
    · exact Desingularization.Patching.UniformizationData.equivLocus.mem_seenLocus (g2 ⟨hw, a3.le.trans h'⟩) (ht hw).1
  · intro w hw
    have hy : ψ.logAbs w ≤ y₀ := hw.1.2.trans (by linarith)
    obtain ⟨u, hu, hwu, hl, hB⟩ := lift w hw.1.1 hw.2 hy
    have e : w ∈ Desingularization.Patching.UniformizationData.equivLocus r1 s := by
      rw [← hwu]
      exact (hr1 u hu hB).2.1 (rs ⟨⟨hu, by rw [hl]; exact hw.1.2⟩, by rw [hl]; exact hw.2⟩)
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (g1 ⟨⟨hw.1.1, hw.2⟩, hy⟩) e
  · intro w hw
    exact g2 ⟨⟨hw.1, by linarith [hw.2]⟩, hw.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase
