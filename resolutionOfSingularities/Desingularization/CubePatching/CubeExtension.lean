import Desingularization.CubePatching.CollarCutoff
import Desingularization.CubePatching.BumpFunctions
namespace Desingularization.Patching.UniformizationData.SeenByAllFunctions
open Set
variable {G : UniformizationData}

theorem exists_isPrincipalizationOf_finite_family {i} (hP : G.PrincipalizesFamily i) {ι : Type*} [Finite ι] (K₀ : Set (G.L i)) (K : ι → Set (G.L i))
    (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : ι → G.Str i) (h0 : IsSaturated K₀) (h1 : ∀ l, IsSaturated (K l))
    (h2 : a' < a) (h3 : K₀ ⊆ principalLocusQFunction s₀ ψ) (h4 : ∀ l, K l ⊆ principalLocusQFunction (s l) ψ)
    (h5 : ∀ l, sublevel (K l) ψ a ⊆ K₀ ∩ equivLocus (s l) s₀) :
    ∃ (t₀ : G.Str i) (t : ι → G.Str i), IsPrincipalizationOf s₀ K₀ I t₀ ∧
      ∀ l, IsPrincipalizationOf (s l) (K l) I (t l) ∧ sublevel (K l) ψ a' ⊆ equivLocus (t l) t₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨t₀, t, h6, h7⟩ := hP n K₀ (K ∘ e.symm) ψ a' a I s₀ (s ∘ e.symm) h0 (fun l => h1 _) h2 h3
    (fun l => h4 _) (fun l => h5 _)
  exact ⟨t₀, t ∘ e, h6, fun l => by simpa using h7 (e l)⟩

theorem exists_model_fill_cube_levelClass (hg : G.CanGlue) {i} (hP : G.PrincipalizesFamily (i+1)) (w : G.L 0) (Ψ : G.LogFunctionIndex 0)
    (hF : ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
      cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (pullbackFromZero (i+1) J) ∩ G.See Ξ (pullbackFromZero (i+1) Ψ) →
      ∃ Ξ' : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See Ξ' (pullbackFromZero (i+1) J) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivLocus Ξ' Ξ)
    (B : LogBox) (Ξ : G.Str (i+1)) (h : cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (G.one _)) :
    ∃ s : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivLocus s Ξ := by
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_collar_superlevel_eq_cube (isSaturated_levelClass w).1 B i (G.see_open _ _) h
  obtain ⟨I, hI⟩ := exists_qIdeal_cutoff hψ (pullbackFromZero (i+1) Ψ) (show f/4 < f/3 by linarith)
  have hC := isSaturated_cube (isSaturated_levelClass w) B (i+1)
  obtain ⟨t₀, -, ⟨p1, p2, p3⟩, -⟩ := exists_isPrincipalizationOf_finite_family hP (ι := PEmpty.{1}) _ (fun _ => ∅) ψ 0 1 I Ξ (fun _ => Ξ)
    (isSaturated_sublevel hC ψ f) (fun l => l.elim) one_pos (fun u hu => hψ.seenLocus_one_subset_seenLocusFun Ξ (h1 hu)) (fun l => l.elim) (fun l => l.elim)
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := hB' (levelClass w)
  have : cubeBoundary (levelClass w) B' (i+1) ⊆ G.See t₀ (pullbackFromZero (i+1) Ψ) := by
    rw [e2]; rintro u ⟨hu, e⟩
    exact (hI t₀).2 u (p1 ⟨hu, by linarith⟩) (by linarith)
  obtain ⟨t, q1, q2⟩ := hF B' t₀ Ψ (subset_inter this this)
  rw [e1] at q1; rw [e2] at q2
  obtain ⟨r, r1, r2⟩ := exists_model_equivLocus_sublevel_superlevel hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (q1 hu)) q2
  refine ⟨r, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · exact G.see_sub _ _ (r1 ⟨hu, h'⟩).1
    · exact G.see_sub _ _ (r2 ⟨hu, h'⟩).1
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevel (cube (levelClass w) B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivLocus_trans (r1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (h hu) (by linarith)⟩⟩

theorem exists_qFunction_sublevel_cube_subset {K : Set (G.L 0)} (hK : IsCompact K) (w : G.L 0) (B : LogBox) {i} {U V : Set (G.L i)}
    (hU : IsOpen U) (hV : IsOpen V) (h1 : cube (levelClass w) B i ⊆ U) (h2 : cubeBoundary (levelClass w) B i ⊆ V) :
    ∃ β : G.QFunction 0, β.logAbs w < 0 ∧ cube (sublevel K β 0) B i ⊆ U ∧ cubeBoundary (sublevel K β 0) B i ⊆ V := by
  have c1 := (((isCompact_cube hK B i).diff hU).image (continuous_projToBase i)).isClosed
  have c2 := (((isCompact_cubeBoundary hK B i).diff hV).image (continuous_projToBase i)).isClosed
  obtain ⟨β, b1, b2⟩ := hasBumpFunctions G w _ (c1.union c2).isOpen_compl (by
    rintro w' hw' (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact hu.2 (h1 (mem_cube_of_projToBase_mem hu.1 hw'))
    · exact hu.2 (h2 (mem_cubeBoundary_of_projToBase_mem hu.1 hw')))
  refine ⟨β, b1 w fun _ => rfl, fun u hu => ?_, fun u hu => ?_⟩
  · by_contra h
    exact b2 _ (projToBase_mem_of_mem_cube hu).2 (Or.inl ⟨u, ⟨mem_cube_of_projToBase_mem hu (projToBase_mem_of_mem_cube hu).1, h⟩, rfl⟩)
  · by_contra h
    have := projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
    exact b2 _ this.2 (Or.inr ⟨u, ⟨mem_cubeBoundary_of_projToBase_mem hu this.1, h⟩, rfl⟩)

theorem exists_qIdeal_seenLocus_subset_pullQFun {ι : Type*} (i) (J : G.LogFunctionIndex 0) (β : ι → G.QFunction 0) (S : Finset ι) :
    ∃ J' : G.LogFunctionIndex 0, ∀ s : G.Str i, G.See s (pullbackFromZero i J') ⊆ G.See s (pullbackFromZero i J) ∧
      ∀ l ∈ S, G.See s (pullbackFromZero i J') ⊆ principalLocusQFunction s (pullQFun i (β l)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨J, fun s => ⟨Subset.rfl, by simp⟩⟩
  | insert a S _ ih =>
    obtain ⟨J', h⟩ := ih
    refine ⟨G.mul J' (G.mul (β a).num (β a).den), fun s => ?_⟩
    rw [seenLocus_pullbackFromZero_mul, seenLocus_pullbackFromZero_mul]
    refine ⟨fun u hu => (h s).1 hu.1, fun l hl u hu => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hu.2
    · exact (h s).2 l hl hu.1

theorem exists_model_cube_of_sublevel_cover (hg : G.CanGlue) {i k} (hJ : G.CanJoin i k) {K : Set (G.L 0)} (hW : HasWalls K k) (B : LogBox)
    (J : G.LogFunctionIndex 0) (t₀ : G.Str i) {ι : Type*} (β : ι → G.QFunction 0) (b : ι → ℝ) (hb : ∀ l, b l < 0)
    (t : ι → G.Str i) (S : Finset ι)
    (h0 : ∀ l ∈ S, ∀ s : G.Str i, G.See s (pullbackFromZero i J) ⊆ principalLocusQFunction s (pullQFun i (β l)))
    (h1 : ∀ l ∈ S, cube (sublevel K (β l) 0) B i ⊆ G.See (t l) (pullbackFromZero i J))
    (h2 : ∀ l ∈ S, cubeBoundary (sublevel K (β l) 0) B i ⊆ equivLocus (t l) t₀) :
    ∀ K', IsSaturated K' → K' ⊆ K → (∀ w ∈ K', ∃ l ∈ S, (β l).logAbs w < b l) →
      ∃ r : G.Str i, cube K' B i ⊆ G.See r (pullbackFromZero i J) ∧ cubeBoundary K' B i ⊆ equivLocus r t₀ := by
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
      (superlevel K' (β a) (b a)) (isSaturated_superlevel hs _ _) (fun w hw => hK hw.1) (by
        intro w hw
        obtain ⟨l, hl, e⟩ := h w hw.1
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact absurd hw.2 (not_le.2 e)
        · exact ⟨l, hl, e⟩)
    have up : ∀ s : G.Str i, G.See s (pullbackFromZero i (G.mul J (G.mul (β a).num (β a).den))) = G.See s (pullbackFromZero i J) := by
      intro s
      rw [seenLocus_pullbackFromZero_mul, seenLocus_pullbackFromZero_mul]
      exact inter_eq_left.2 (h0 a ha s)
    have c1 : ∀ u ∈ cube K' B i, (β a).logAbs (projToBase i u) ≤ 0 → u ∈ G.See (t a) (pullbackFromZero i J) :=
      fun u hu e => h1 a ha (mem_cube_of_projToBase_mem hu ⟨hK (projToBase_mem_of_mem_cube hu), e⟩)
    have c2 : ∀ u ∈ cubeBoundary K' B i, (β a).logAbs (projToBase i u) ≤ 0 → u ∈ equivLocus (t a) t₀ :=
      fun u hu e => h2 a ha (mem_cubeBoundary_of_projToBase_mem hu ⟨hK (projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)), e⟩)
    obtain ⟨x', y', p, p1, p2, p3, p4, p5, -, p6⟩ := hJ K' hs (hasWalls_of_subset hW hK) B (β a) (b a) 0 J (t a) r (hb a)
      (by rw [up]; exact fun u hu => c1 u (mem_cube_of_projToBase_mem hu (projToBase_mem_of_mem_cube hu).1) (projToBase_mem_of_mem_cube hu).2)
      (by rw [up]; exact r1)
      (fun u hu => by
        have := projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
        exact mem_equivLocus_trans (c2 u (mem_cubeBoundary_of_projToBase_mem hu this.1.1) this.1.2)
          (mem_equivLocus_symm (r2 (mem_cubeBoundary_of_projToBase_mem hu ⟨this.1.1, this.2⟩))))
    rw [up] at p4
    have d1 : sublevel (cube K' B i) (pullQFun i (β a)) x' ⊆ G.See (t a) (pullbackFromZero i J) := fun u hu =>
      c1 u hu.1 (by have := hu.2; rw [logAbs_pullQFun] at this; linarith)
    have d2 : superlevel (cube K' B i) (pullQFun i (β a)) (b a) ⊆ G.See p (pullbackFromZero i J) := fun u hu =>
      p4 (mem_cube_of_projToBase_mem hu.1 ⟨projToBase_mem_of_mem_cube hu.1, by have := hu.2; rwa [logAbs_pullQFun] at this⟩)
    obtain ⟨q, q1, q2⟩ := hg i (cube K' B i) (pullQFun i (β a)) (b a) x' (t a) p (isCompact_cube hs.1 B i) p1
      (fun u hu => h0 a ha _ (d1 hu)) (fun u hu => h0 a ha _ (d2 hu))
      (fun u hu => mem_equivLocus_symm (p5 (mem_cube_of_projToBase_mem hu.1.1 ⟨⟨projToBase_mem_of_mem_cube hu.1.1, by
        have := hu.1.2; rwa [logAbs_pullQFun] at this⟩, by have := hu.2; rwa [logAbs_pullQFun] at this⟩)))
    refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
    · rcases le_total ((pullQFun i (β a)).logAbs u) (b a) with h' | h'
      · exact mem_seenLocus_of_mem_equivLocus (q1 ⟨hu, by linarith⟩) (d1 ⟨hu, by linarith⟩)
      · exact mem_seenLocus_of_mem_equivLocus (q2 ⟨hu, h'⟩) (d2 ⟨hu, h'⟩)
    · have hu' := mem_cube_of_mem_cubeBoundary hu
      rcases le_total ((pullQFun i (β a)).logAbs u) (b a) with h' | h'
      · refine mem_equivLocus_trans (q1 ⟨hu', by linarith⟩) (c2 u hu ?_)
        rw [logAbs_pullQFun] at h'; linarith [hb a]
      · have : u ∈ cubeBoundary (superlevel K' (β a) (b a)) B i :=
          mem_cubeBoundary_of_projToBase_mem hu ⟨projToBase_mem_of_mem_cube hu', by rwa [logAbs_pullQFun] at h'⟩
        exact mem_equivLocus_trans (q2 ⟨hu', h'⟩) (mem_equivLocus_trans (p6 this) (r2 this))
end Desingularization.Patching.UniformizationData.SeenByAllFunctions

namespace Desingularization.Patching.UniformizationData
open Set Desingularization.Patching.UniformizationData.SeenByAllFunctions
theorem extendsOverCubeOfFillJoin (G : UniformizationData) : G.ExtendsOverCubeOfFillJoin := by
  intro hg i k hP hF hJ K hK hW B Ξ J h
  have loc : ∀ w : K, ∃ (s : G.Str (i+1)) (β : G.QFunction 0), β.logAbs w.1 < 0 ∧
      cube (sublevel K β 0) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (sublevel K β 0) B (i+1) ⊆ equivLocus s Ξ := by
    rintro ⟨w, hw⟩
    obtain ⟨Ψ, hΨ⟩ := hF K hK hW w hw
    obtain ⟨s, s1, s2⟩ := exists_model_fill_cube_levelClass hg hP w Ψ hΨ B Ξ (fun u hu =>
      G.see_sub _ _ (h (mem_cubeBoundary_of_projToBase_mem hu (hK.2 w hw (projToBase_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu))))))
    obtain ⟨β, hβ⟩ := exists_qFunction_sublevel_cube_subset hK.1 w B (G.see_open _ _) (isOpen_equivLocus _ _) s1 s2
    exact ⟨s, β, hβ⟩
  choose s β l1 l2 l3 using loc
  obtain ⟨S, hS⟩ := hK.1.elim_finite_subcover (fun w : K => {x | (β w).logAbs x < (β w).logAbs w.1 / 2})
    (fun w => isOpen_lt (continuous_logAbs _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by have := l1 ⟨x, hx⟩; show (β ⟨x, hx⟩).logAbs x < (β ⟨x, hx⟩).logAbs x / 2; linarith⟩)
  have hU : IsOpen (G.See Ξ (pullbackFromZero (i+1) J) ∩
      ⋂ l : S, (equivLocus (s l) Ξ ∪ (projToBase (i+1) ⁻¹' sublevel K (β l) 0)ᶜ)) :=
    (G.see_open _ _).inter (isOpen_iInter_of_finite fun l => (isOpen_equivLocus _ _).union
      ((isCompact_sublevel hK.1 _ _).isClosed.preimage (continuous_projToBase _)).isOpen_compl)
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_collar_superlevel_eq_cube hK.1 B i hU (fun u hu => ⟨h hu, mem_iInter.2 fun l => by
    by_cases e : projToBase (i+1) u ∈ sublevel K (β l) 0
    · exact Or.inl (l3 l (mem_cubeBoundary_of_projToBase_mem hu e))
    · exact Or.inr e⟩)
  obtain ⟨J', hJ'⟩ := exists_qIdeal_seenLocus_subset_pullQFun (i+1) J (fun l : S => β l) Finset.univ
  obtain ⟨I, hI⟩ := exists_qIdeal_cutoff hψ (pullbackFromZero (i+1) J') (show f/4 < f/3 by linarith)
  have hC := isSaturated_cube hK B (i+1)
  obtain ⟨t₀, t, ⟨p1, p2, p3⟩, ht⟩ := exists_isPrincipalizationOf_finite_family hP (ι := S) _ (fun l => cube (sublevel K (β l) 0) B (i+1)) ψ (f/2) f I
    Ξ (fun l => s l) (isSaturated_sublevel hC ψ f) (fun l => isSaturated_cube (isSaturated_sublevel hK _ _) B _) (by linarith)
    (fun u hu => hψ.seenLocus_one_subset_seenLocusFun Ξ (G.see_sub _ _ (h1 hu).1)) (fun l u hu => hψ.seenLocus_one_subset_seenLocusFun _ (l2 l hu))
    (fun l u hu => by
      have e : u ∈ sublevel (cube K B (i+1)) ψ f := ⟨mem_cube_of_projToBase_mem hu.1 (projToBase_mem_of_mem_cube hu.1).1, hu.2⟩
      refine ⟨e, ?_⟩
      rcases mem_iInter.1 (h1 e).2 l with e' | e'
      · exact e'
      · exact absurd (projToBase_mem_of_mem_cube hu.1) e')
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨r, r1, r2⟩ := exists_model_cube_of_sublevel_cover hg hJ hW B' J' t₀ (fun l : S => β l) (fun l => (β l).logAbs l.1.1 / 2)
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
  obtain ⟨q, q1, q2⟩ := exists_model_equivLocus_sublevel_superlevel hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (r1 hu)) r2
  refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · have e : u ∈ sublevel (cube K B (i+1)) ψ f := ⟨hu, by linarith⟩
      exact mem_seenLocus_of_mem_equivLocus (q1 ⟨hu, h'⟩) (G.see_trans _ _ _ ⟨p2 e, (h1 e).1⟩)
    · exact mem_seenLocus_of_mem_equivLocus (q2 ⟨hu, h'⟩) ((hJ' r).1 (r1 ⟨hu, h'⟩))
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevel (cube K B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivLocus_trans (q1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (G.see_sub _ _ (h hu)) (by linarith)⟩⟩
end Desingularization.Patching.UniformizationData
