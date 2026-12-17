import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.LevelSetGluing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.BumpFunctions
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
open Set
variable {G : ValuationSpaceTower}

theorem exists_outputs_of_finite_family {i} (hP : G.HasCompatibleDominations i) {ι : Type*} [Finite ι] (K₀ : Set (G.L i)) (K : ι → Set (G.L i))
    (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : ι → G.Str i) (h0 : IsSaturatedCompact K₀) (h1 : ∀ l, IsSaturatedCompact (K l))
    (h2 : a' < a) (h3 : K₀ ⊆ seeingLocusOfQFunction s₀ ψ) (h4 : ∀ l, K l ⊆ seeingLocusOfQFunction (s l) ψ)
    (h5 : ∀ l, sublevelSet (K l) ψ a ⊆ K₀ ∩ equivalenceLocus (s l) s₀) :
    ∃ (t₀ : G.Str i) (t : ι → G.Str i), IsDominatingSeeingOn s₀ K₀ I t₀ ∧
      ∀ l, IsDominatingSeeingOn (s l) (K l) I (t l) ∧ sublevelSet (K l) ψ a' ⊆ equivalenceLocus (t l) t₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨t₀, t, h6, h7⟩ := hP n K₀ (K ∘ e.symm) ψ a' a I s₀ (s ∘ e.symm) h0 (fun l => h1 _) h2 h3
    (fun l => h4 _) (fun l => h5 _)
  exact ⟨t₀, t ∘ e, h6, fun l => by simpa using h7 (e l)⟩

theorem exists_model_cube_class_of_fill (hg : G.GluingProperty) {i} (hP : G.HasCompatibleDominations (i+1)) (w : G.L 0) (Ψ : G.LogFunctionIndex 0)
    (hF : ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
      cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (pullbackToLevel (i+1) J) ∩ G.See Ξ (pullbackToLevel (i+1) Ψ) →
      ∃ Ξ' : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See Ξ' (pullbackToLevel (i+1) J) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivalenceLocus Ξ' Ξ)
    (B : LogBox) (Ξ : G.Str (i+1)) (h : cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (G.one _)) :
    ∃ s : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivalenceLocus s Ξ := by
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_qFunction_superlevelSet_cube_eq (isSaturatedCompact_levelClass w).1 B i (G.see_open _ _) h
  obtain ⟨I, hI⟩ := exists_qIdeal_cutoff hψ (pullbackToLevel (i+1) Ψ) (show f/4 < f/3 by linarith)
  have hC := isSaturatedCompact_cube (isSaturatedCompact_levelClass w) B (i+1)
  obtain ⟨t₀, -, ⟨p1, p2, p3⟩, -⟩ := exists_outputs_of_finite_family hP (ι := PEmpty.{1}) _ (fun _ => ∅) ψ 0 1 I Ξ (fun _ => Ξ)
    (isSaturatedCompact_sublevelSet hC ψ f) (fun l => l.elim) one_pos (fun u hu => hψ.seeingLocus_one_subset Ξ (h1 hu)) (fun l => l.elim) (fun l => l.elim)
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := hB' (levelClass w)
  have : cubeBoundary (levelClass w) B' (i+1) ⊆ G.See t₀ (pullbackToLevel (i+1) Ψ) := by
    rw [e2]; rintro u ⟨hu, e⟩
    exact (hI t₀).2 u (p1 ⟨hu, by linarith⟩) (by linarith)
  obtain ⟨t, q1, q2⟩ := hF B' t₀ Ψ (subset_inter this this)
  rw [e1] at q1; rw [e2] at q2
  obtain ⟨r, r1, r2⟩ := exists_model_glue_along_levelSet hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (q1 hu)) q2
  refine ⟨r, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · exact G.see_sub _ _ (r1 ⟨hu, h'⟩).1
    · exact G.see_sub _ _ (r2 ⟨hu, h'⟩).1
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevelSet (cube (levelClass w) B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivalenceLocus_trans (r1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (h hu) (by linarith)⟩⟩

theorem exists_qFunction_cube_sublevelSet_subset {K : Set (G.L 0)} (hK : IsCompact K) (w : G.L 0) (B : LogBox) {i} {U V : Set (G.L i)}
    (hU : IsOpen U) (hV : IsOpen V) (h1 : cube (levelClass w) B i ⊆ U) (h2 : cubeBoundary (levelClass w) B i ⊆ V) :
    ∃ β : G.QFunction 0, β.logAbs w < 0 ∧ cube (sublevelSet K β 0) B i ⊆ U ∧ cubeBoundary (sublevelSet K β 0) B i ⊆ V := by
  have c1 := (((isCompact_cube hK B i).diff hU).image (continuous_projToBase i)).isClosed
  have c2 := (((isCompact_cubeBoundary hK B i).diff hV).image (continuous_projToBase i)).isClosed
  obtain ⟨β, b1, b2⟩ := bumpFunctionsExist G w _ (c1.union c2).isOpen_compl (by
    rintro w' hw' (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact hu.2 (h1 (mem_cube_of_projToBase_mem hu.1 hw'))
    · exact hu.2 (h2 (mem_cubeBoundary_of_projToBase_mem hu.1 hw')))
  refine ⟨β, b1 w fun _ => rfl, fun u hu => ?_, fun u hu => ?_⟩
  · by_contra h
    exact b2 _ (projToBase_mem_of_mem_cube hu).2 (Or.inl ⟨u, ⟨mem_cube_of_projToBase_mem hu (projToBase_mem_of_mem_cube hu).1, h⟩, rfl⟩)
  · by_contra h
    have := projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
    exact b2 _ this.2 (Or.inr ⟨u, ⟨mem_cubeBoundary_of_projToBase_mem hu this.1, h⟩, rfl⟩)

theorem exists_qIdeal_seeingLocus_subset {ι : Type*} (i) (J : G.LogFunctionIndex 0) (β : ι → G.QFunction 0) (S : Finset ι) :
    ∃ J' : G.LogFunctionIndex 0, ∀ s : G.Str i, G.See s (pullbackToLevel i J') ⊆ G.See s (pullbackToLevel i J) ∧
      ∀ l ∈ S, G.See s (pullbackToLevel i J') ⊆ seeingLocusOfQFunction s (quotientPullbackToLevel i (β l)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨J, fun s => ⟨Subset.rfl, by simp⟩⟩
  | insert a S _ ih =>
    obtain ⟨J', h⟩ := ih
    refine ⟨G.mul J' (G.mul (β a).num (β a).den), fun s => ?_⟩
    rw [seeingLocus_pullbackToLevel_mul, seeingLocus_pullbackToLevel_mul]
    refine ⟨fun u hu => (h s).1 hu.1, fun l hl u hu => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hu.2
    · exact (h s).2 l hl hu.1

theorem exists_model_cube_of_union_pieces (hg : G.GluingProperty) {i k} (hJ : G.JoinsAcrossWall i k) {K : Set (G.L 0)} (hW : HasWalls K k) (B : LogBox)
    (J : G.LogFunctionIndex 0) (t₀ : G.Str i) {ι : Type*} (β : ι → G.QFunction 0) (b : ι → ℝ) (hb : ∀ l, b l < 0)
    (t : ι → G.Str i) (S : Finset ι)
    (h0 : ∀ l ∈ S, ∀ s : G.Str i, G.See s (pullbackToLevel i J) ⊆ seeingLocusOfQFunction s (quotientPullbackToLevel i (β l)))
    (h1 : ∀ l ∈ S, cube (sublevelSet K (β l) 0) B i ⊆ G.See (t l) (pullbackToLevel i J))
    (h2 : ∀ l ∈ S, cubeBoundary (sublevelSet K (β l) 0) B i ⊆ equivalenceLocus (t l) t₀) :
    ∀ K', IsSaturatedCompact K' → K' ⊆ K → (∀ w ∈ K', ∃ l ∈ S, (β l).logAbs w < b l) →
      ∃ r : G.Str i, cube K' B i ⊆ G.See r (pullbackToLevel i J) ∧ cubeBoundary K' B i ⊆ equivalenceLocus r t₀ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K' _ _ h
    exact ⟨t₀, fun u hu => by simpa using h _ (projToBase_mem_of_mem_cube hu),
      fun u hu => by simpa using h _ (projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu))⟩
  | insert a S _ ih =>
    intro K' hs hK h
    have ha := Finset.mem_insert_self a S
    obtain ⟨r, r1, r2⟩ := ih (fun l hl => h0 l (Finset.mem_insert_of_mem hl))
      (fun l hl => h1 l (Finset.mem_insert_of_mem hl)) (fun l hl => h2 l (Finset.mem_insert_of_mem hl))
      (superlevelSet K' (β a) (b a)) (isSaturatedCompact_superlevelSet hs _ _) (fun w hw => hK hw.1) (by
        intro w hw
        obtain ⟨l, hl, e⟩ := h w hw.1
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact absurd hw.2 (not_le.2 e)
        · exact ⟨l, hl, e⟩)
    have up : ∀ s : G.Str i, G.See s (pullbackToLevel i (G.mul J (G.mul (β a).num (β a).den))) = G.See s (pullbackToLevel i J) := by
      intro s
      rw [seeingLocus_pullbackToLevel_mul, seeingLocus_pullbackToLevel_mul]
      exact inter_eq_left.2 (h0 a ha s)
    have c1 : ∀ u ∈ cube K' B i, (β a).logAbs (projToBase i u) ≤ 0 → u ∈ G.See (t a) (pullbackToLevel i J) :=
      fun u hu e => h1 a ha (mem_cube_of_projToBase_mem hu ⟨hK (projToBase_mem_of_mem_cube hu), e⟩)
    have c2 : ∀ u ∈ cubeBoundary K' B i, (β a).logAbs (projToBase i u) ≤ 0 → u ∈ equivalenceLocus (t a) t₀ :=
      fun u hu e => h2 a ha (mem_cubeBoundary_of_projToBase_mem hu ⟨hK (projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)), e⟩)
    obtain ⟨x', y', p, p1, p2, p3, p4, p5, -, p6⟩ := hJ K' hs (hasWalls_mono hW hK) B (β a) (b a) 0 J (t a) r (hb a)
      (by rw [up]; exact fun u hu => c1 u (mem_cube_of_projToBase_mem hu (projToBase_mem_of_mem_cube hu).1) (projToBase_mem_of_mem_cube hu).2)
      (by rw [up]; exact r1)
      (fun u hu => by
        have := projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
        exact mem_equivalenceLocus_trans (c2 u (mem_cubeBoundary_of_projToBase_mem hu this.1.1) this.1.2)
          (mem_equivalenceLocus_symm (r2 (mem_cubeBoundary_of_projToBase_mem hu ⟨this.1.1, this.2⟩))))
    rw [up] at p4
    have d1 : sublevelSet (cube K' B i) (quotientPullbackToLevel i (β a)) x' ⊆ G.See (t a) (pullbackToLevel i J) := fun u hu =>
      c1 u hu.1 (by have := hu.2; rw [logAbs_quotientPullbackToLevel] at this; linarith)
    have d2 : superlevelSet (cube K' B i) (quotientPullbackToLevel i (β a)) (b a) ⊆ G.See p (pullbackToLevel i J) := fun u hu =>
      p4 (mem_cube_of_projToBase_mem hu.1 ⟨projToBase_mem_of_mem_cube hu.1, by have := hu.2; rwa [logAbs_quotientPullbackToLevel] at this⟩)
    obtain ⟨q, q1, q2⟩ := hg i (cube K' B i) (quotientPullbackToLevel i (β a)) (b a) x' (t a) p (isCompact_cube hs.1 B i) p1
      (fun u hu => h0 a ha _ (d1 hu)) (fun u hu => h0 a ha _ (d2 hu))
      (fun u hu => mem_equivalenceLocus_symm (p5 (mem_cube_of_projToBase_mem hu.1.1 ⟨⟨projToBase_mem_of_mem_cube hu.1.1, by
        have := hu.1.2; rwa [logAbs_quotientPullbackToLevel] at this⟩, by have := hu.2; rwa [logAbs_quotientPullbackToLevel] at this⟩)))
    refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
    · rcases le_total ((quotientPullbackToLevel i (β a)).logAbs u) (b a) with h' | h'
      · exact mem_seeingLocus_of_mem_equivalenceLocus (q1 ⟨hu, by linarith⟩) (d1 ⟨hu, by linarith⟩)
      · exact mem_seeingLocus_of_mem_equivalenceLocus (q2 ⟨hu, h'⟩) (d2 ⟨hu, h'⟩)
    · have hu' := mem_cube_of_mem_cubeBoundary hu
      rcases le_total ((quotientPullbackToLevel i (β a)).logAbs u) (b a) with h' | h'
      · refine mem_equivalenceLocus_trans (q1 ⟨hu', by linarith⟩) (c2 u hu ?_)
        rw [logAbs_quotientPullbackToLevel] at h'; linarith [hb a]
      · have : u ∈ cubeBoundary (superlevelSet K' (β a) (b a)) B i :=
          mem_cubeBoundary_of_projToBase_mem hu ⟨projToBase_mem_of_mem_cube hu', by rwa [logAbs_quotientPullbackToLevel] at h'⟩
        exact mem_equivalenceLocus_trans (q2 ⟨hu', h'⟩) (mem_equivalenceLocus_trans (p6 this) (r2 this))
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
open Set Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
theorem exists_model_cube_fill (G : ValuationSpaceTower) : G.CubeExtensionFollows := by
  intro hg i k hP hF hJ K hK hW B Ξ J h
  have loc : ∀ w : K, ∃ (s : G.Str (i+1)) (β : G.QFunction 0), β.logAbs w.1 < 0 ∧
      cube (sublevelSet K β 0) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (sublevelSet K β 0) B (i+1) ⊆ equivalenceLocus s Ξ := by
    rintro ⟨w, hw⟩
    obtain ⟨Ψ, hΨ⟩ := hF K hK hW w hw
    obtain ⟨s, s1, s2⟩ := exists_model_cube_class_of_fill hg hP w Ψ hΨ B Ξ (fun u hu =>
      G.see_sub _ _ (h (mem_cubeBoundary_of_projToBase_mem hu (hK.2 w hw (projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu))))))
    obtain ⟨β, hβ⟩ := exists_qFunction_cube_sublevelSet_subset hK.1 w B (G.see_open _ _) (isOpen_equivalenceLocus _ _) s1 s2
    exact ⟨s, β, hβ⟩
  choose s β l1 l2 l3 using loc
  obtain ⟨S, hS⟩ := hK.1.elim_finite_subcover (fun w : K => {x | (β w).logAbs x < (β w).logAbs w.1 / 2})
    (fun w => isOpen_lt (continuous_logAbs _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by have := l1 ⟨x, hx⟩; show (β ⟨x, hx⟩).logAbs x < (β ⟨x, hx⟩).logAbs x / 2; linarith⟩)
  have hU : IsOpen (G.See Ξ (pullbackToLevel (i+1) J) ∩
      ⋂ l : S, (equivalenceLocus (s l) Ξ ∪ (projToBase (i+1) ⁻¹' sublevelSet K (β l) 0)ᶜ)) :=
    (G.see_open _ _).inter (isOpen_iInter_of_finite fun l => (isOpen_equivalenceLocus _ _).union
      ((isCompact_sublevelSet hK.1 _ _).isClosed.preimage (continuous_projToBase _)).isOpen_compl)
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_qFunction_superlevelSet_cube_eq hK.1 B i hU (fun u hu => ⟨h hu, mem_iInter.2 fun l => by
    by_cases e : projToBase (i+1) u ∈ sublevelSet K (β l) 0
    · exact Or.inl (l3 l (mem_cubeBoundary_of_projToBase_mem hu e))
    · exact Or.inr e⟩)
  obtain ⟨J', hJ'⟩ := exists_qIdeal_seeingLocus_subset (i+1) J (fun l : S => β l) Finset.univ
  obtain ⟨I, hI⟩ := exists_qIdeal_cutoff hψ (pullbackToLevel (i+1) J') (show f/4 < f/3 by linarith)
  have hC := isSaturatedCompact_cube hK B (i+1)
  obtain ⟨t₀, t, ⟨p1, p2, p3⟩, ht⟩ := exists_outputs_of_finite_family hP (ι := S) _ (fun l => cube (sublevelSet K (β l) 0) B (i+1)) ψ (f/2) f I
    Ξ (fun l => s l) (isSaturatedCompact_sublevelSet hC ψ f) (fun l => isSaturatedCompact_cube (isSaturatedCompact_sublevelSet hK _ _) B _) (by linarith)
    (fun u hu => hψ.seeingLocus_one_subset Ξ (G.see_sub _ _ (h1 hu).1)) (fun l u hu => hψ.seeingLocus_one_subset _ (l2 l hu))
    (fun l u hu => by
      have e : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨mem_cube_of_projToBase_mem hu.1 (projToBase_mem_of_mem_cube hu.1).1, hu.2⟩
      refine ⟨e, ?_⟩
      rcases mem_iInter.1 (h1 e).2 l with e' | e'
      · exact e'
      · exact absurd (projToBase_mem_of_mem_cube hu.1) e')
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨r, r1, r2⟩ := exists_model_cube_of_union_pieces hg hJ hW B' J' t₀ (fun l : S => β l) (fun l => (β l).logAbs l.1.1 / 2)
    (fun l => by have := l1 l; linarith) t Finset.univ (fun l hl s => (hJ' s).2 l hl)
    (fun l _ => by
      rw [(hB' _).1]
      exact fun u hu => (hI _).2 u ((ht l).1.1 hu.1) (by linarith [hu.2]))
    (fun l _ => by
      rw [(hB' _).2]
      exact fun u hu => (ht l).2 ⟨hu.1, hu.2.le⟩)
    K hK Subset.rfl (fun w hw => by
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS hw)
      exact ⟨⟨l, hl⟩, Finset.mem_univ _, e⟩)
  rw [(hB' _).1] at r1; rw [(hB' _).2] at r2
  obtain ⟨q, q1, q2⟩ := exists_model_glue_along_levelSet hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (r1 hu)) r2
  refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · have e : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨hu, by linarith⟩
      exact mem_seeingLocus_of_mem_equivalenceLocus (q1 ⟨hu, h'⟩) (G.see_trans _ _ _ ⟨p2 e, (h1 e).1⟩)
    · exact mem_seeingLocus_of_mem_equivalenceLocus (q2 ⟨hu, h'⟩) ((hJ' r).1 (r1 ⟨hu, h'⟩))
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivalenceLocus_trans (q1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (G.see_sub _ _ (h hu)) (by linarith)⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
