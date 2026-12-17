import Desingularization.CubePatching.CubeJoin
import Desingularization.CubePatching.SeeingModelExistence
import Desingularization.CubePatching.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions Desingularization.Patching.UniformizationData.SeeingModels
variable {G : Desingularization.Patching.UniformizationData}

def HasFamilyExtension (G : Desingularization.Patching.UniformizationData) (i : ℕ) : Prop := ∀ (n : ℕ) (K₀ : Set (G.L i)) (K : Fin n → Set (G.L i)) (ψ : G.QFunction i)
  (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : Fin n → G.Str i), Desingularization.Patching.UniformizationData.IsSaturated K₀ → (∀ l, Desingularization.Patching.UniformizationData.IsSaturated (K l)) → a' < a →
  K₀ ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s₀ ψ → (∀ l, K l ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction (s l) ψ) → (∀ l, Desingularization.Patching.UniformizationData.sublevel (K l) ψ a ⊆ K₀ ∩ Desingularization.Patching.UniformizationData.equivLocus (s l) s₀) →
  ∃ (t₀ : G.Str i) (t : Fin n → G.Str i), Desingularization.Patching.UniformizationData.IsPrincipalizationOf s₀ K₀ I t₀ ∧
    ∀ l, K l ⊆ G.See (t l) I ∧ Desingularization.Patching.UniformizationData.sublevel (K l) ψ a' ⊆ Desingularization.Patching.UniformizationData.equivLocus (t l) t₀

theorem exists_principalization_of_finite_family {i} (hP : HasFamilyExtension G i) {ι : Type*} [Finite ι] (K₀ : Set (G.L i)) (K : ι → Set (G.L i))
    (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : ι → G.Str i) (h0 : Desingularization.Patching.UniformizationData.IsSaturated K₀) (h1 : ∀ l, Desingularization.Patching.UniformizationData.IsSaturated (K l))
    (h2 : a' < a) (h3 : K₀ ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s₀ ψ) (h4 : ∀ l, K l ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction (s l) ψ)
    (h5 : ∀ l, Desingularization.Patching.UniformizationData.sublevel (K l) ψ a ⊆ K₀ ∩ Desingularization.Patching.UniformizationData.equivLocus (s l) s₀) :
    ∃ (t₀ : G.Str i) (t : ι → G.Str i), Desingularization.Patching.UniformizationData.IsPrincipalizationOf s₀ K₀ I t₀ ∧
      ∀ l, K l ⊆ G.See (t l) I ∧ Desingularization.Patching.UniformizationData.sublevel (K l) ψ a' ⊆ Desingularization.Patching.UniformizationData.equivLocus (t l) t₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨t₀, t, h6, h7⟩ := hP n K₀ (K ∘ e.symm) ψ a' a I s₀ (s ∘ e.symm) h0 (fun l => h1 _) h2 h3
    (fun l => h4 _) (fun l => h5 _)
  exact ⟨t₀, t ∘ e, h6, fun l => by simpa using h7 (e l)⟩

theorem exists_model_cube_levelClass_subset_seenLocus_one (hg : G.CanGlue) {i} (hP : HasFamilyExtension G (i+1)) (w : G.L 0) (Ψ : G.LogFunctionIndex 0)
    (hF : ∀ (B : Desingularization.Patching.UniformizationData.LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
      Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ G.See Ξ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J) ∩ G.See Ξ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) →
      ∃ Ξ' : G.Str (i+1), Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ G.See Ξ' (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J) ∧ Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ Desingularization.Patching.UniformizationData.equivLocus Ξ' Ξ)
    (B : Desingularization.Patching.UniformizationData.LogBox) (Ξ : G.Str (i+1)) (h : Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ G.See Ξ (G.one _)) :
    ∃ s : G.Str (i+1), Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ G.See s (G.one _) ∧ Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B (i+1) ⊆ Desingularization.Patching.UniformizationData.equivLocus s Ξ := by
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_collar_superlevel_eq_cube (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_levelClass w).1 B i (G.see_open _ _) h
  obtain ⟨I, hI⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_qIdeal_cutoff hψ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) (show f/4 < f/3 by linarith)
  have hC := Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_cube (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_levelClass w) B (i+1)
  obtain ⟨t₀, -, ⟨p1, p2, p3⟩, -⟩ := exists_principalization_of_finite_family hP (ι := PEmpty.{1}) _ (fun _ => ∅) ψ 0 1 I Ξ (fun _ => Ξ)
    (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_sublevel hC ψ f) (fun l => l.elim) one_pos (fun u hu => hψ.seenLocus_one_subset_seenLocusFun Ξ (h1 hu)) (fun l => l.elim) (fun l => l.elim)
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := hB' (Desingularization.Patching.UniformizationData.levelClass w)
  have : Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.levelClass w) B' (i+1) ⊆ G.See t₀ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) := by
    rw [e2]; rintro u ⟨hu, e⟩
    exact (hI t₀).2 u (p1 ⟨hu, by linarith⟩) (by linarith)
  obtain ⟨t, q1, q2⟩ := hF B' t₀ Ψ (subset_inter this this)
  rw [e1] at q1; rw [e2] at q2
  obtain ⟨r, r1, r2⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_model_equivLocus_sublevel_superlevel hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (q1 hu)) q2
  refine ⟨r, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · exact G.see_sub _ _ (r1 ⟨hu, h'⟩).1
    · exact G.see_sub _ _ (r2 ⟨hu, h'⟩).1
  · have h4 := h2 _ u hu
    have h5 : u ∈ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.levelClass w) B (i+1)) ψ f := ⟨Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (r1 ⟨Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (h hu) (by linarith)⟩⟩

theorem extendsOverCube_of_fillsCube_of_canJoin (G : Desingularization.Patching.UniformizationData) : G.CanGlue → ∀ i k, HasFamilyExtension G (i+1) → G.FillsCube i k → G.CanJoin (i+1) k → G.ExtendsOverCube i k := by
  intro hg i k hP hF hJ K hK hW B Ξ J h
  have loc : ∀ w : K, ∃ (s : G.Str (i+1)) (β : G.QFunction 0), β.logAbs w.1 < 0 ∧
      Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.sublevel K β 0) B (i+1) ⊆ G.See s (G.one _) ∧ Desingularization.Patching.UniformizationData.cubeBoundary (Desingularization.Patching.UniformizationData.sublevel K β 0) B (i+1) ⊆ Desingularization.Patching.UniformizationData.equivLocus s Ξ := by
    rintro ⟨w, hw⟩
    obtain ⟨Ψ, hΨ⟩ := hF K hK hW w hw
    obtain ⟨s, s1, s2⟩ := exists_model_cube_levelClass_subset_seenLocus_one hg hP w Ψ hΨ B Ξ (fun u hu =>
      G.see_sub _ _ (h (Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cubeBoundary_of_projToBase_mem hu (hK.2 w hw (Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase_mem_of_mem_cube (Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu))))))
    obtain ⟨β, hβ⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_qFunction_sublevel_cube_subset hK.1 w B (G.see_open _ _) (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isOpen_equivLocus _ _) s1 s2
    exact ⟨s, β, hβ⟩
  choose s β l1 l2 l3 using loc
  obtain ⟨S, hS⟩ := hK.1.elim_finite_subcover (fun w : K => {x | (β w).logAbs x < (β w).logAbs w.1 / 2})
    (fun w => isOpen_lt (Desingularization.Patching.UniformizationData.SeenByAllFunctions.continuous_logAbs _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by have := l1 ⟨x, hx⟩; show (β ⟨x, hx⟩).logAbs x < (β ⟨x, hx⟩).logAbs x / 2; linarith⟩)
  have hU : IsOpen (G.See Ξ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J) ∩
      ⋂ l : S, (Desingularization.Patching.UniformizationData.equivLocus (s l) Ξ ∪ (Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase (i+1) ⁻¹' Desingularization.Patching.UniformizationData.sublevel K (β l) 0)ᶜ)) :=
    (G.see_open _ _).inter (isOpen_iInter_of_finite fun l => (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isOpen_equivLocus _ _).union
      ((Desingularization.Patching.UniformizationData.SeenByAllFunctions.isCompact_sublevel hK.1 _ _).isClosed.preimage (Desingularization.Patching.UniformizationData.SeenByAllFunctions.continuous_projToBase _)).isOpen_compl)
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_collar_superlevel_eq_cube hK.1 B i hU (fun u hu => ⟨h hu, mem_iInter.2 fun l => by
    by_cases e : Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase (i+1) u ∈ Desingularization.Patching.UniformizationData.sublevel K (β l) 0
    · exact Or.inl (l3 l (Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cubeBoundary_of_projToBase_mem hu e))
    · exact Or.inr e⟩)
  obtain ⟨J', hJ'⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_qIdeal_seenLocus_subset_pullQFun (i+1) J (fun l : S => β l) Finset.univ
  obtain ⟨I, hI⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_qIdeal_cutoff hψ (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) J') (show f/4 < f/3 by linarith)
  have hC := Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_cube hK B (i+1)
  obtain ⟨t₀, t, ⟨p1, p2, p3⟩, ht⟩ := exists_principalization_of_finite_family hP (ι := S) _ (fun l => Desingularization.Patching.UniformizationData.cube (Desingularization.Patching.UniformizationData.sublevel K (β l) 0) B (i+1)) ψ (f/2) f I
    Ξ (fun l => s l) (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_sublevel hC ψ f) (fun l => Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_cube (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_sublevel hK _ _) B _) (by linarith)
    (fun u hu => hψ.seenLocus_one_subset_seenLocusFun Ξ (G.see_sub _ _ (h1 hu).1)) (fun l u hu => hψ.seenLocus_one_subset_seenLocusFun _ (l2 l hu))
    (fun l u hu => by
      have e : u ∈ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube K B (i+1)) ψ f := ⟨Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_projToBase_mem hu.1 (Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase_mem_of_mem_cube hu.1).1, hu.2⟩
      refine ⟨e, ?_⟩
      rcases mem_iInter.1 (h1 e).2 l with e' | e'
      · exact e'
      · exact absurd (Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase_mem_of_mem_cube hu.1) e')
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨r, r1, r2⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_model_cube_of_sublevel_cover hg hJ hW B' J' t₀ (fun l : S => β l) (fun l => (β l).logAbs l.1.1 / 2)
    (fun l => by have := l1 l; linarith) t Finset.univ (fun l hl s => (hJ' s).2 l hl)
    (fun l _ => by
      rw [(hB' _).1]
      exact fun u hu => (hI _).2 u ((ht l).1 hu.1) (by linarith [hu.2]))
    (fun l _ => by
      rw [(hB' _).2]
      exact fun u hu => (ht l).2 ⟨hu.1, hu.2.le⟩)
    K hK Subset.rfl (fun w hw => by
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS hw)
      exact ⟨⟨l, hl⟩, Finset.mem_univ _, e⟩)
  rw [(hB' _).1] at r1; rw [(hB' _).2] at r2
  obtain ⟨q, q1, q2⟩ := Desingularization.Patching.UniformizationData.SeenByAllFunctions.exists_model_equivLocus_sublevel_superlevel hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (r1 hu)) r2
  refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.logAbs u) (f/2) with h' | h'
    · have e : u ∈ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube K B (i+1)) ψ f := ⟨hu, by linarith⟩
      exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_seenLocus_of_mem_equivLocus (q1 ⟨hu, h'⟩) (G.see_trans _ _ _ ⟨p2 e, (h1 e).1⟩)
    · exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_seenLocus_of_mem_equivLocus (q2 ⟨hu, h'⟩) ((hJ' r).1 (r1 ⟨hu, h'⟩))
  · have h4 := h2 _ u hu
    have h5 : u ∈ Desingularization.Patching.UniformizationData.sublevel (Desingularization.Patching.UniformizationData.cube K B (i+1)) ψ f := ⟨Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans (q1 ⟨Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (G.see_sub _ _ (h hu)) (by linarith)⟩⟩

theorem extendsOverCube_of_wallsEmptyAboveDim (hG : G.CanGlue) (hS : G.SliceExtension) {D} (hD : G.WallsEmptyAboveDim D) (hP : ∀ i, HasFamilyExtension G i)
    (hF : ∀ i k, i + 1 ≤ k → G.FillsCube i k) : ∀ n k, D ≤ k + n → ∀ i, i + 1 ≤ k → G.ExtendsOverCube i k := by
  intro n
  induction n with
  | zero =>
    intro k hk i _ K _ hW B Ξ J _
    obtain rfl := hD K k hk hW
    exact ⟨Ξ, by rw [Desingularization.Patching.UniformizationData.cube_empty]; exact empty_subset _, by rw [Desingularization.Patching.UniformizationData.cubeBoundary_empty]; exact empty_subset _⟩
  | succ n ih =>
    intro k hk i hi
    exact extendsOverCube_of_fillsCube_of_canJoin G hG i k (hP _) (hF i k hi) (Desingularization.Patching.UniformizationData.joinOfExtendsOverCube G hG hS _ _ (ih (k+1) (by omega) (i+1) (by omega)))

end Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
