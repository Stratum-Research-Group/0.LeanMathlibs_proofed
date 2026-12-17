import Desingularization.SemistableReduction.Patching.LogQFunction
namespace Desingularization.Patching.PointwiseModelSystem.BoxBoundary
open Set
variable {G : Desingularization.Patching.PointwiseModelSystem}

theorem exists_linearIndependent_subset_spanning_over_rat {m} {e : Fin m → ℝ} (he : LinearIndependent ℚ e) (U : Finset Desingularization.Patching.Variable) (c : Desingularization.Patching.Variable → ℝ) :
    ∃ U₁ ⊆ U, LinearIndependent ℚ (Sum.elim e fun u : U₁ => c u) ∧
      ∀ u ∈ U, ∃ (α : Fin m → ℚ) (β : U₁ → ℚ), c u = ∑ l, α l * e l + ∑ x, β x * c x := by
  classical
  have h0 : LinearIndepOn ℚ (Sum.elim e c) (range Sum.inl) := by
    rw [← image_univ]
    exact LinearIndepOn.image_of_comp Sum.inl (Sum.elim e c) (linearIndepOn_univ_iff.2 he)
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_linearIndepOn_extension h0
    (subset_union_left (t := Sum.inr '' (U : Set Desingularization.Patching.Variable)))
  refine ⟨U.filter fun u => Sum.inr u ∈ b, Finset.filter_subset _ _, ?_, fun u hu => ?_⟩
  · let ι : Fin m ⊕ (U.filter fun u => Sum.inr u ∈ b) → b := Sum.elim (fun l => ⟨.inl l, hb2 ⟨l, rfl⟩⟩)
      fun u => ⟨.inr u.1, (Finset.mem_filter.1 u.2).2⟩
    have hι : Function.Injective ι := by
      rintro (x | x) (y | y) hxy <;> simp [ι] at hxy ⊢ <;> exact hxy
    have e1 : (Sum.elim e fun u : (U.filter fun u => Sum.inr u ∈ b) => c u) =
        (fun x : b => Sum.elim e c x) ∘ ι := by ext (x | x) <;> rfl
    rw [e1]; exact LinearIndependent.comp hb4 ι hι
  · have h1 : c u ∈ Submodule.span ℚ (range (Sum.elim e fun x : (U.filter fun u => Sum.inr u ∈ b) => c x)) := by
      refine Submodule.span_mono ?_ (hb3 ⟨.inr u, Or.inr ⟨u, hu, rfl⟩, rfl⟩)
      rintro _ ⟨x | x, hx, rfl⟩
      · exact ⟨.inl x, rfl⟩
      · refine ⟨.inr ⟨x, Finset.mem_filter.2 ⟨?_, hx⟩⟩, rfl⟩
        simpa using hb1 hx
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h1
    refine ⟨fun l => f (.inl l), fun x => f (.inr x), ?_⟩
    rw [← hf, Fintype.sum_sum_type]; simp [Rat.smul_def]

theorem exists_model_of_interior_on_constant_slice (hS : G.SliceGluingProperty) {R U : Finset Desingularization.Patching.Variable} (hd : ∀ u ∈ U, u ∉ R) (c : Desingularization.Patching.Variable → ℝ)
    (hc : ∀ u ∈ U, -Desingularization.Patching.logRadiusBound u < c u ∧ c u < 0) (J : G.LogFunctionIndex R) (Ξ : G.Mod R) (Z : G.Mod (R ∪ U))
    {A Bd O : Set (G.L R)} (hA : IsClosed A) (hB : IsClosed Bd) (hO : IsOpen O) (hBO : Bd ⊆ O)
    (hBA : Bd ⊆ A) (hOΞ : O ⊆ G.PS Ξ J)
    (h1 : ∀ z, G.pr Finset.subset_union_left z ∈ A → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ interior (G.PS Z (G.pull Finset.subset_union_left J)))
    (h2 : ∀ z, G.pr Finset.subset_union_left z ∈ Bd → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus Z (G.up Finset.subset_union_left Ξ))) :
    ∃ Z' : G.Mod R, A ⊆ interior (G.PS Z' J) ∧ Bd ⊆ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus Z' Ξ) := by
  have hp : Continuous (G.pr (Finset.subset_union_left : R ⊆ R ∪ U)) := G.pr_cont _
  let f : G.L (R ∪ U) → ℝ := fun z => ‖fun u : U => G.lg (G.mu u.1 (Finset.mem_union_right R u.2)) z - c u‖
  have hf : Continuous f := (continuous_pi fun u => (G.lg_cont _).sub continuous_const).norm
  have f0 : ∀ z, f z ≤ 0 → ∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u := fun z hz u hu _ =>
    sub_eq_zero.1 (congrFun (norm_le_zero_iff.1 hz) ⟨u, hu⟩)
  obtain ⟨d₁, hd₁, H₁⟩ := Desingularization.Patching.UniformizationData.exists_pos_le_mem_of_isCompact (hA.preimage hp).isCompact isOpen_interior hf
    fun z hz h0 => h1 z hz (f0 z h0)
  obtain ⟨d₂, hd₂, H₂⟩ := Desingularization.Patching.UniformizationData.exists_pos_le_mem_of_isCompact (hB.preimage hp).isCompact isOpen_interior hf
    fun z hz h0 => h2 z hz (f0 z h0)
  have hq : ∀ u, ∃ q : ℚ, u ∈ U → c u < q ∧ (q:ℝ) < min 0 (c u + min d₁ d₂) := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨q, hq⟩ := exists_rat_btwn (lt_min (hc u hu).2 (lt_add_of_pos_right (c u) (lt_min hd₁ hd₂)))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose q hq using hq
  have hl : ∀ w z, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii Finset.subset_union_left U (fun u _ => (q u : ℝ)) w z → f z ≤ min d₁ d₂ := fun w z hz => by
    refine (pi_norm_le_iff_of_nonneg (lt_min hd₁ hd₂).le).2 fun u => ?_
    have := hq u u.2
    have h3 := lt_min_iff.1 this.2
    rw [hz.2 u u.2, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, h3.2, lt_min hd₁ hd₂]
  obtain ⟨Z', hZ⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_principalLocus_of_lifts hS (J := J) Ξ (fun u _ => (q u : ℝ)) U (R ∪ U) Finset.subset_union_left hd
    Finset.subset_union_right (fun x hx => Finset.mem_union.1 hx) (fun u _ => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _) Z
  have hb : ∀ u ∈ U, -Desingularization.Patching.logRadiusBound u < q u ∧ (q u : ℝ) < 0 := fun u hu =>
    ⟨(hc u hu).1.trans (hq u hu).1, (lt_min_iff.1 (hq u hu).2).1⟩
  have o1 := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isOpen_setOf_forall_isLiftWithRadii_mem (Finset.subset_union_left : R ⊆ R ∪ U) U (fun u => (q u : ℝ))
    (isOpen_interior (s := G.PS Z (G.pull Finset.subset_union_left J)))
  have o2 := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isOpen_setOf_forall_isLiftWithRadii_mem (Finset.subset_union_left : R ⊆ R ∪ U) U (fun u => (q u : ℝ))
    (isOpen_interior (s := Desingularization.Patching.PointwiseModelSystem.equivLocus Z (G.up Finset.subset_union_left Ξ)))
  refine ⟨Z', fun w hw => mem_interior.2 ⟨_, fun w' hw' => ?_, o1, fun z hz => H₁ z (by rw [mem_preimage, hz.1]; exact hw) ((hl w z hz).trans (min_le_left _ _))⟩,
    fun w hw => mem_interior.2 ⟨_, fun w' hw' => ?_, (o1.inter o2).inter hO, ⟨fun z hz => ?_, fun z hz => ?_⟩,
      hBO hw⟩⟩
  · exact (hZ w' hb fun z hz => interior_subset (hw' z hz)).1
  · exact (hZ w' hb fun z hz => interior_subset (hw'.1.1 z hz)).2 (hOΞ hw'.2)
      fun z hz => interior_subset (hw'.1.2 z hz)
  · exact H₁ z (by rw [mem_preimage, hz.1]; exact hBA hw) ((hl w z hz).trans (min_le_left _ _))
  · exact H₂ z (by rw [mem_preimage, hz.1]; exact hw) ((hl w z hz).trans (min_le_right _ _))

theorem exists_model_of_slice_of_linearIndependent_logAbs (hS : G.SliceGluingProperty) (hSt : G.IndependentValuesInterior) {R U : Finset Desingularization.Patching.Variable} (hd : ∀ u ∈ U, u ∉ R) (c : Desingularization.Patching.Variable → ℝ)
    (hc : ∀ u ∈ U, -Desingularization.Patching.logRadiusBound u < c u ∧ c u < 0) (J₀ : G.LogFunctionIndex ∅) (w : G.L ∅) (n : ℕ) (hR : R.card ≤ n)
    (ψ : Fin (n+1) → G.LogFunctionIndex ∅) (hψ : ∀ l, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J₀ (ψ l)) (hind : LinearIndependent ℚ fun l => G.lg (ψ l) w)
    (Ξ : G.Mod R) (Z₀ : G.Mod (R ∪ U)) {A Bd O : Set (G.L R)} (hA : IsClosed A) (hB : IsClosed Bd)
    (hO : IsOpen O) (hBO : Bd ⊆ O) (hBA : Bd ⊆ A) (hAw : ∀ z ∈ A, Desingularization.Patching.PointwiseModelSystem.base z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass w)
    (hOΞ : O ⊆ G.PS Ξ (G.pull (Finset.empty_subset R) J₀))
    (h1 : ∀ z, G.pr Finset.subset_union_left z ∈ A → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ G.PS Z₀ (G.pull (Finset.empty_subset _) J₀))
    (h2 : ∀ z, G.pr Finset.subset_union_left z ∈ O → z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Z₀ (G.up Finset.subset_union_left Ξ)) :
    ∃ Z' : G.Mod R, A ⊆ interior (G.PS Z' (G.pull (Finset.empty_subset R) J₀)) ∧ Bd ⊆ interior (Desingularization.Patching.PointwiseModelSystem.equivLocus Z' Ξ) := by
  obtain ⟨U₁, hU₁, hli, hsp⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_linearIndependent_subset_spanning_over_rat hind U c
  have hsp' : ∀ u, ∃ (α : Fin (n+1) → ℚ) (β : U₁ → ℚ),
      u ∈ U → c u = ∑ l, α l * G.lg (ψ l) w + ∑ x, β x * c x := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨α, β, h⟩ := hsp u hu; exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hu h).elim⟩
  choose α β hαβ using hsp'
  have hR₁ : R ⊆ R ∪ U₁ := Finset.subset_union_left
  have hST : R ∪ U₁ ⊆ R ∪ U := Finset.union_subset_union_right hU₁
  have h0 : ∅ ⊆ R ∪ U₁ := Finset.empty_subset _
  let a : Fin (n+1) ⊕ U₁ → G.LogFunctionIndex (R ∪ U₁) := Sum.elim (fun l => G.pull h0 (ψ l))
    fun x => G.mu x.1 (Finset.mem_union_right R x.2)
  have ha : ∀ x, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates (G.pull h0 J₀) (a x) := by
    rintro (l | x)
    exacts [(hψ l).pullback h0, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_coordinate _]
  let m : Desingularization.Patching.Variable → G.L (R ∪ U₁) → ℝ := fun u z =>
    ∑ l, α u l * G.lg (a (.inl l)) z + ∑ x, β u x * G.lg (a (.inr x)) z
  have hm : ∀ u, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.pull h0 J₀) (m u) := fun u =>
    (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.sum _ fun l => (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.logAbs (ha _)).const_mul _).add (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.sum _ fun l => (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.logAbs (ha _)).const_mul _)
  let C : Set (G.L (R ∪ U₁)) := {z | G.pr hR₁ z ∈ A ∧ ∀ u ∈ U₁, ∀ hu, G.lg (G.mu u hu) z = c u}
  have haC : ∀ z ∈ C, ∀ x, G.lg (a x) z = Sum.elim (fun l => G.lg (ψ l) w) (fun u : U₁ => c u) x := by
    rintro z hz (l | x)
    · have := hAw _ hz.1 (ψ l)
      simp only [Desingularization.Patching.PointwiseModelSystem.base, G.pr_pr] at this
      simp only [a, Sum.elim_inl, G.lg_pull]; exact this
    · exact hz.2 x x.2 _
  have hmC : ∀ z ∈ C, ∀ u ∈ U, m u z = c u := fun z hz u hu => by
    simp only [m, haC z hz, Sum.elim_inl, Sum.elim_inr]; exact (hαβ u hu).symm
  obtain ⟨Z₁, hZ₁⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_principalLocus_of_lifts hS (J := G.pull h0 J₀) (G.up hR₁ Ξ) m (U \ U₁) (R ∪ U) hST
    (fun u hu h => by
      have := Finset.mem_sdiff.1 hu
      exact (Finset.mem_union.1 h).elim (hd u this.1) this.2)
    (Finset.sdiff_subset.trans Finset.subset_union_right)
    (fun x hx => by simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto) (fun u _ => hm u) Z₀
  have hC : C ⊆ G.PS Z₁ (G.pull h0 J₀) := fun z hz => by
    refine (hZ₁ z (fun u hu => ?_) fun y hy => ?_).1
    · have := (Finset.mem_sdiff.1 hu).1
      rw [hmC z hz u this]; exact hc u this
    · refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) (h1 y ?_ fun u hu hu' => ?_)
      · have := hz.1; rwa [← hy.1, G.pr_pr] at this
      · by_cases hu1 : u ∈ U₁
        · rw [← hz.2 u hu1 (Finset.mem_union_right _ hu1), ← hy.1, ← G.lg_mu hST]
        · rw [hy.2 u (Finset.mem_sdiff.2 ⟨hu, hu1⟩), hmC z hz u hu]
  let O' : Set (G.L (R ∪ U₁)) := G.pr hR₁ ⁻¹' O ∩ ⋂ u ∈ U, m u ⁻¹' Ioo (-Desingularization.Patching.logRadiusBound u) 0
  have hp : Continuous (G.pr hR₁) := G.pr_cont _
  have hO' : IsOpen O' := (hO.preimage hp).inter
    (isOpen_biInter_finset fun u _ => isOpen_Ioo.preimage (hm u).continuous)
  have hO'' : ∀ z ∈ O', z ∈ G.PS Z₁ (G.pull h0 J₀) ∧ z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Z₁ (G.up hR₁ Ξ) := fun z hz => by
    have hl : ∀ y, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii hST (U \ U₁) m z y → G.pr Finset.subset_union_left y ∈ O := fun y hy => by
      have := hz.1; rwa [← hy.1, mem_preimage, G.pr_pr] at this
    have := hZ₁ z (fun u hu => mem_iInter₂.1 hz.2 u (Finset.mem_sdiff.1 hu).1) fun y hy =>
      Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_mem_equivLocus (h2 y (hl y hy)) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr])
        (G.ps_up Finset.subset_union_left Ξ _ (hOΞ (hl y hy))))
    refine ⟨this.1, this.2 (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr])
      (G.ps_up hR₁ Ξ _ (hOΞ hz.1))) fun y hy => ?_⟩
    exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_trans (h2 y (hl y hy)) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_equivLocus_up_trans hR₁ hST (G.ps_sub _ _ (hOΞ (hl y hy))))
  obtain ⟨e⟩ : Nonempty (Fin ((R ∪ U₁).card + 1) ↪ Fin (n+1) ⊕ U₁) := by
    apply Function.Embedding.nonempty_of_card_le
    have := Finset.card_union_le R U₁
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]; omega
  obtain ⟨Z₂, hZ₂, hZ₂'⟩ := hSt _ Z₁ (G.pull h0 J₀) C hC fun z hz =>
    ⟨fun l => a (e l), fun l => (ha _).mem_principalLocus (hC hz), by
      simp only [haC z hz]; exact hli.comp e e.injective⟩
  refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_of_interior_on_constant_slice hS (fun u hu => hd u (hU₁ hu)) c (fun u hu => hc u (hU₁ hu)) _ Ξ Z₂ hA hB hO hBO hBA hOΞ
    (fun z hz hu => ?_) fun z hz hu => ?_
  · exact interior_mono (fun y hy => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) hy) (hZ₂ ⟨hz, hu⟩)
  · refine mem_interior.2 ⟨O', fun y hy => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_trans (hZ₂' (hO'' y hy).1) (hO'' y hy).2, hO', hBO hz,
      mem_iInter₂.2 fun u hu' => ?_⟩
    rw [mem_preimage, hmC z ⟨hBA hz, hu⟩ u hu']; exact hc u hu'
end Desingularization.Patching.PointwiseModelSystem.BoxBoundary
