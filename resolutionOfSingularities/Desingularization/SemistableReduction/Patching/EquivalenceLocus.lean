import Desingularization.CubePatching.PointwiseToGerm
namespace Desingularization.Patching.PointwiseModelSystem
open Set
variable {G : Desingularization.Patching.PointwiseModelSystem}

theorem equivLocus_comm {S : Finset Desingularization.Patching.Variable} (s t : G.Mod S) : Desingularization.Patching.PointwiseModelSystem.equivLocus s t = Desingularization.Patching.PointwiseModelSystem.equivLocus t s := inter_comm _ _

theorem equivLocus_trans {S : Finset Desingularization.Patching.Variable} (r s t : G.Mod S) : Desingularization.Patching.PointwiseModelSystem.equivLocus r s ∩ Desingularization.Patching.PointwiseModelSystem.equivLocus s t ⊆ Desingularization.Patching.PointwiseModelSystem.equivLocus r t :=
  fun _ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨G.ps_trans r s _ ⟨h1, h3⟩, G.ps_trans t s _ ⟨h4, h2⟩⟩

theorem mem_interior_equivLocus_trans {S : Finset Desingularization.Patching.Variable} {r s t : G.Mod S} {w} (h : w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r s))
    (h' : w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus s t)) : w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r t) :=
  interior_mono (Desingularization.Patching.PointwiseModelSystem.equivLocus_trans r s t) (by rw [interior_inter]; exact ⟨h, h'⟩)

theorem exists_interior_equivLocus_of_gluing {S : Finset Desingularization.Patching.Variable} (K : Set (G.L S)) (a b : G.LogFunctionIndex S) (x y : ℝ) (s t : G.Mod S) (hxy : x < y)
    (P : G.Mod S → Prop)
    (hs : ∀ w ∈ K, G.lg a w - G.lg b w ≤ y → w ∈ interior (G.PS s a) ∩ interior (G.PS s b))
    (ht : ∀ w ∈ K, x ≤ G.lg a w - G.lg b w → w ∈ interior (G.PS t a) ∩ interior (G.PS t b))
    (he : ∀ w ∈ K, x ≤ G.lg a w - G.lg b w → G.lg a w - G.lg b w ≤ y → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus s t))
    (H : ∀ (C : Set (G.L S)) (x' y' : ℝ), x < x' → x' < y' →
      (∀ w ∈ C, G.lg a w - G.lg b w ≤ y' → w ∈ G.PS s a ∩ G.PS s b) →
      (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → w ∈ G.PS t a ∩ G.PS t b) →
      (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → G.lg a w - G.lg b w ≤ y' → w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus s t) →
      ∃ r : G.Mod S, (∀ w ∈ C, G.lg a w - G.lg b w ≤ y' → w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus r s) ∧
        (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus r t) ∧ P r) :
    ∃ r : G.Mod S, (∀ w ∈ K, G.lg a w - G.lg b w ≤ y → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r s)) ∧
      (∀ w ∈ K, x ≤ G.lg a w - G.lg b w → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r t)) ∧ P r := by
  set φ : G.L S → ℝ := fun w => G.lg a w - G.lg b w with hφ
  have hc : Continuous φ := (G.lg_cont a).sub (G.lg_cont b)
  obtain ⟨x', h1, h2'⟩ := exists_between hxy
  obtain ⟨y', h2, h3⟩ := exists_between h2'
  let C : Set (G.L S) := ((φ ⁻¹' Ioi y' ∪ interior (G.PS s a) ∩ interior (G.PS s b)) ∩
    (φ ⁻¹' Iio x' ∪ interior (G.PS t a) ∩ interior (G.PS t b))) ∩
    (φ ⁻¹' Iio x' ∪ φ ⁻¹' Ioi y' ∪ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus s t))
  have hC : IsOpen C :=
    (((isOpen_Ioi.preimage hc).union (isOpen_interior.inter isOpen_interior)).inter
      ((isOpen_Iio.preimage hc).union (isOpen_interior.inter isOpen_interior))).inter
      (((isOpen_Iio.preimage hc).union (isOpen_Ioi.preimage hc)).union isOpen_interior)
  have hKC : ∀ w ∈ K, w ∈ C := by
    intro w hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : y' < φ w
      · exact Or.inl h
      · exact Or.inr (hs w hw (by push Not at h; exact h.trans h3.le))
    · by_cases h : φ w < x'
      · exact Or.inl h
      · exact Or.inr (ht w hw (by push Not at h; exact h1.le.trans h))
    · by_cases h : φ w < x'
      · exact Or.inl (Or.inl h)
      by_cases h' : y' < φ w
      · exact Or.inl (Or.inr h')
      push Not at h h'
      exact Or.inr (he w hw (h1.le.trans h) (h'.trans h3.le))
  obtain ⟨r, hr1, hr2, hP⟩ := H C x' y' h1 h2
    (fun w hw h => by
      rcases hw.1.1 with h' | h'
      · exact absurd h (not_le.2 h')
      · exact ⟨interior_subset h'.1, interior_subset h'.2⟩)
    (fun w hw h => by
      rcases hw.1.2 with h' | h'
      · exact absurd h (not_le.2 h')
      · exact ⟨interior_subset h'.1, interior_subset h'.2⟩)
    (fun w hw h h0 => by
      rcases hw.2 with (h' | h') | h'
      · exact absurd h (not_le.2 h')
      · exact absurd h0 (not_le.2 h')
      · exact interior_subset h')
  have A : ∀ w ∈ K, φ w < y' → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r s) := fun w hw h =>
    mem_interior.2 ⟨C ∩ φ ⁻¹' Iio y', fun u hu => hr1 u hu.1 (le_of_lt hu.2),
      hC.inter (isOpen_Iio.preimage hc), hKC w hw, h⟩
  have B : ∀ w ∈ K, x' < φ w → w ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r t) := fun w hw h =>
    mem_interior.2 ⟨C ∩ φ ⁻¹' Ioi x', fun u hu => hr2 u hu.1 (le_of_lt hu.2),
      hC.inter (isOpen_Ioi.preimage hc), hKC w hw, h⟩
  refine ⟨r, fun w hw h => ?_, fun w hw h => ?_, hP⟩
  · by_cases h' : φ w < y'
    · exact A w hw h'
    · push Not at h'
      exact Desingularization.Patching.PointwiseModelSystem.mem_interior_equivLocus_trans (B w hw (h2.trans_le h'))
        (Desingularization.Patching.PointwiseModelSystem.equivLocus_comm s t ▸ he w hw (h1.le.trans (h2.le.trans h')) h)
  · by_cases h' : x' < φ w
    · exact B w hw h'
    · push Not at h'
      exact Desingularization.Patching.PointwiseModelSystem.mem_interior_equivLocus_trans (A w hw (h'.trans_lt h2)) (he w hw h (h'.trans h2'.le))

theorem canGlue_of_gluingProperty (H : G.GluingProperty) : G.toGerm.CanGlue := by
  intro i K φ b c s t _ hbc hs ht he
  obtain ⟨r, h1, h2, -⟩ := Desingularization.Patching.PointwiseModelSystem.exists_interior_equivLocus_of_gluing (G := G) (S := Desingularization.Patching.cubeVariables i) K φ.num φ.den b c s t hbc (fun _ => True)
    (fun w hw h => hs ⟨hw, h⟩) (fun w hw h => ht ⟨hw, h⟩)
    (fun w hw h h' => G.toGerm_equivLocus s t ▸ he ⟨⟨hw, h'⟩, h⟩)
    (fun C x' y' _ h a1 a2 a3 => by
      obtain ⟨r, b1, b2⟩ := H _ C φ.num φ.den x' y' s t h a1 a2 a3
      exact ⟨r, b1, b2, trivial⟩)
  exact ⟨r, fun w hw => G.toGerm_equivLocus r s ▸ h1 w hw.1 hw.2, fun w hw => G.toGerm_equivLocus r t ▸ h2 w hw.1 hw.2⟩

theorem isOpen_setOf_forall_proj_eq_mem {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (f : G.L T → ℝ) (g : G.L S → ℝ) (hf : Continuous f)
    (hg : Continuous g) {O : Set (G.L T)} (hO : IsOpen O) :
    IsOpen {w | ∀ u, G.pr h u = w → f u = g w → u ∈ O} := by
  have hp : Continuous (G.pr h) := G.pr_cont h
  have : IsClosed (G.pr h '' ({u | f u = g (G.pr h u)} ∩ Oᶜ)) :=
    hp.isClosedMap _ ((isClosed_eq hf (hg.comp hp)).inter hO.isClosed_compl)
  convert this.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_inter_iff]
  constructor
  · rintro H ⟨u, ⟨h1, h2⟩, rfl⟩
    exact h2 (H u rfl h1)
  · rintro H u rfl h1
    by_contra h2
    exact H ⟨u, ⟨h1, h2⟩, rfl⟩

theorem sliceExtension_of_sliceGluingProperty (H : G.SliceGluingProperty) : G.toGerm.SliceExtension := by
  intro i K C₁ C₂ m J Ξ s₁ s₂ _ _ _ h1 h2 hm hK hs1 hs2 he1 he2
  obtain ⟨r, hr⟩ := H (Desingularization.Patching.cubeVariables i) (Desingularization.Patching.cubeVariables (i+1)) (Desingularization.Patching.cubeVariables_subset_succ i) (Sum.inl i) (Desingularization.Patching.inl_mem_cubeVariables_succ i) (Desingularization.Patching.inl_not_mem_cubeVariables i)
    (fun x hx => (Finset.mem_insert.1 hx).symm) m.num m.den J Ξ s₁ s₂
  set φ : G.L (Desingularization.Patching.cubeVariables i) → ℝ := fun w => G.lg m.num w - G.lg m.den w with hφ
  have hc : Continuous φ := (G.lg_cont _).sub (G.lg_cont _)
  have hmu : Continuous (G.lg (G.mu (Sum.inl i) (Desingularization.Patching.inl_mem_cubeVariables_succ i))) := G.lg_cont _
  let U : Set (G.L (Desingularization.Patching.cubeVariables i)) := φ ⁻¹' Ioo (-1) 0 ∩ {w | ∀ u, G.pr (Desingularization.Patching.cubeVariables_subset_succ i) u = w →
    G.lg (G.mu (Sum.inl i) (Desingularization.Patching.inl_mem_cubeVariables_succ i)) u = φ w → u ∈ interior (G.PS Ξ (G.pull (Desingularization.Patching.cubeVariables_subset_succ i) m.num)) ∩
      (interior (G.PS Ξ (G.pull (Desingularization.Patching.cubeVariables_subset_succ i) m.den)) ∩ interior (G.PS Ξ (G.pull (Desingularization.Patching.cubeVariables_subset_succ i) J)))}
  have hU : IsOpen U := (isOpen_Ioo.preimage hc).inter
    (Desingularization.Patching.PointwiseModelSystem.isOpen_setOf_forall_proj_eq_mem _ _ _ hmu hc (isOpen_interior.inter (isOpen_interior.inter isOpen_interior)))
  have hCompactSubsetOpen : K ⊆ U := fun w hw => ⟨hm w hw, by rintro u rfl hu; exact hK u hw hu⟩
  have hr' := fun w (hw : w ∈ U) => hr w hw.1.1 hw.1.2 fun u e e' =>
    ⟨interior_subset (hw.2 u e e').1, interior_subset (hw.2 u e e').2.1, interior_subset (hw.2 u e e').2.2⟩
  have key : ∀ (s : G.Mod (Desingularization.Patching.cubeVariables i)) (C : Set (G.L (Desingularization.Patching.cubeVariables i))), (s = s₁ ∨ s = s₂) → C ⊆ K →
      C ⊆ interior (G.PS s m.num) ∩ interior (G.PS s m.den) →
      (∀ u, G.pr (Desingularization.Patching.cubeVariables_subset_succ i) u ∈ C → G.lg (G.mu (Sum.inl i) (Desingularization.Patching.inl_mem_cubeVariables_succ i)) u = φ (G.pr (Desingularization.Patching.cubeVariables_subset_succ i) u) →
        u ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus Ξ (G.up (Desingularization.Patching.cubeVariables_subset_succ i) s))) → C ⊆ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus r s) := by
    intro s C hs hCK hC he w hw
    refine mem_interior.2 ⟨(U ∩ (interior (G.PS s m.num) ∩ interior (G.PS s m.den))) ∩
      {w | ∀ u, G.pr (Desingularization.Patching.cubeVariables_subset_succ i) u = w → G.lg (G.mu (Sum.inl i) (Desingularization.Patching.inl_mem_cubeVariables_succ i)) u = φ w →
        u ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus Ξ (G.up (Desingularization.Patching.cubeVariables_subset_succ i) s))}, ?_,
      (hU.inter (isOpen_interior.inter isOpen_interior)).inter (Desingularization.Patching.PointwiseModelSystem.isOpen_setOf_forall_proj_eq_mem _ _ _ hmu hc isOpen_interior),
      ⟨hCompactSubsetOpen (hCK hw), hC hw⟩, by rintro u rfl hu; exact he u hw hu⟩
    rintro w' ⟨⟨a1, a2, a3⟩, a4⟩
    exact (hr' w' a1).2 s hs (interior_subset a2) (interior_subset a3) fun u e e' => interior_subset (a4 u e e')
  refine ⟨r, fun w hw => mem_interior.2 ⟨U, fun w' hw' => (hr' w' hw').1, hU, hCompactSubsetOpen hw⟩, ?_, ?_⟩
  · refine Subset.trans ?_ (G.toGerm_equivLocus (i := i) r s₁).symm.subset
    exact key s₁ C₁ (Or.inl rfl) h1 hs1 fun u a b => G.toGerm_equivLocus (i := i+1) Ξ (G.toGerm.up s₁) ▸ he1 u a b
  · refine Subset.trans ?_ (G.toGerm_equivLocus (i := i) r s₂).symm.subset
    exact key s₂ C₂ (Or.inr rfl) h2 hs2 fun u a b => G.toGerm_equivLocus (i := i+1) Ξ (G.toGerm.up s₂) ▸ he2 u a b

theorem wallsEmptyAboveDim_of_rationalRankLE {D : ℕ} (H : G.RationalRankLE D) : G.toGerm.WallsEmptyAboveDim D := by
  rintro K k hk ⟨φ, c, h1, h2⟩
  by_contra hne
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
  have := H w (k+1) (Fin.cons (G.one ∅, G.pi ∅) fun l => ((φ l).num, (φ l).den)) (by
    convert h2 using 1
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · exact (congrArg₂ (· - ·) (G.lg_one ∅ w) (G.lg_pi ∅ w)).trans (by norm_num)
    · exact h1 l w hw)
  omega
end Desingularization.Patching.PointwiseModelSystem
