import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeenByAllStructures
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
open Set
variable {G : ValuationSpaceTower}

theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] (p : ι → ℝ → Prop) (h : ∀ l, ∃ d > 0, ∀ e, 0 < e → e ≤ d → p l e) :
    ∃ d > 0, ∀ l, p l d := by
  choose d h1 h2 using h
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun l => isEmptyElim l⟩
  · obtain ⟨m, hm⟩ := Finite.exists_min d
    exact ⟨d m, h1 m, fun l => h2 l _ (h1 m) (hm l)⟩

theorem exists_pos_mem_of_lt_of_isCompact {X : Type*} [TopologicalSpace X] {C U : Set X} (hC : IsCompact C) (hU : IsOpen U)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ u ∈ C, f u ≤ 0 → u ∈ U) :
    ∃ d > 0, ∀ u ∈ C, f u < d → u ∈ U := by
  obtain ⟨d, h1, h2⟩ := (hC.diff hU).exists_forall_le' hf.continuousOn (a := 0)
    (fun u hu => by by_contra h'; exact hu.2 (h u hu.1 (not_lt.1 h')))
  exact ⟨d, h1, fun u hu h' => by by_contra h''; exact absurd (h2 u ⟨hu, h''⟩) (not_le.2 h')⟩

theorem exists_qFunction_superlevelSet_cube_eq {K₀ : Set (G.L 0)} (hK : IsCompact K₀) (B : LogBox) (i) {U : Set (G.L (i+1))} (hU : IsOpen U)
    (h : cubeBoundary K₀ B (i+1) ⊆ U) :
    ∃ (ψ : G.QFunction (i+1)) (f₀ : ℝ), 0 < f₀ ∧ IsQuotientSeenByAllStructures ψ ∧ sublevelSet (cube K₀ B (i+1)) ψ f₀ ⊆ U ∧
      (∀ K, ∀ u ∈ cubeBoundary K B (i+1), ψ.logAbs u ≤ 0) ∧
      ∀ f, 0 < f → f ≤ f₀ → ∃ B' : LogBox, ∀ K, cube K B' (i+1) = superlevelSet (cube K B (i+1)) ψ f ∧
        cubeBoundary K B' (i+1) = {u ∈ cube K B (i+1) | ψ.logAbs u = f} := by
  set x : Fin (i+1) → G.L (i+1) → ℝ := fun l => G.lg (G.crd (i+1) l) with hx
  obtain ⟨d, hd, hd'⟩ := exists_pos_forall_of_finite (fun (l : Fin (i+1)) e => 2 * e ≤ B.hi l - B.lo l ∧
      ∀ u ∈ cube K₀ B (i+1), min (x l u - B.lo l) (B.hi l - x l u) < e → u ∈ U) (by
    intro l
    obtain ⟨d, h1, h2⟩ := exists_pos_mem_of_lt_of_isCompact (isCompact_cube hK B (i+1)) hU
      (f := fun u => min (x l u - B.lo l) (B.hi l - x l u))
      (((G.lg_cont _).sub continuous_const).min (continuous_const.sub (G.lg_cont _))) (by
        intro u hu h'
        refine h ((mem_cubeBoundary_iff _ _ _ _).2 ⟨hu, l, ?_⟩)
        have := ((mem_cube_iff _ _ _ _).1 hu).2 l
        rcases min_le_iff.1 h' with h' | h'
        · left; simp only [hx] at h'; linarith [this.1]
        · right; simp only [hx] at h'; linarith [this.2])
    have := (B.h l).2.1
    refine ⟨min d ((B.hi l - B.lo l) / 2), lt_min h1 (by linarith), fun e _ he => ⟨?_, fun u hu h' => ?_⟩⟩
    · linarith [he.trans (min_le_right _ _)]
    · exact h2 u hu (h'.trans_le (he.trans (min_le_left _ _))))
  have ha : ∀ l : ℕ, ∃ a : ℚ, B.lo l < a ∧ (a:ℝ) < B.lo l + d / 2 := fun l => exists_rat_btwn (by linarith)
  have hb : ∀ l : ℕ, ∃ a : ℚ, B.hi l - d / 2 < a ∧ (a:ℝ) < B.hi l := fun l => exists_rat_btwn (by linarith)
  choose a ha1 ha2 using ha
  choose b hb1 hb2 using hb
  have hφ : ∀ l : Fin (i+1), ∃ φ : G.QFunction (i+1), IsQuotientSeenByAllStructures φ ∧ ∀ u, φ.logAbs u = min (x l u - a l) (b l - x l u) := by
    intro l
    obtain ⟨ca, h1, h2⟩ := exists_logAbs_eq_const (G := G) (i+1) (a l)
    obtain ⟨cb, h3, h4⟩ := exists_logAbs_eq_const (G := G) (i+1) (b l)
    have h5 : IsQuotientSeenByAllStructures (quotientOfIdeal (G.crd (i+1) l)) := ⟨IsSeenByAllStructures.coord _ _, IsSeenByAllStructures.one _⟩
    exact ⟨quotientMin (quotientDiv (quotientOfIdeal (G.crd _ l)) ca) (quotientDiv cb (quotientOfIdeal (G.crd _ l))), (h5.quotientDiv h1).quotientMin (h3.quotientDiv h5),
      fun u => by simp only [logAbs_quotientMin, logAbs_quotientDiv, logAbs_quotientOfIdeal, h2, h4, hx]⟩
  choose φ hφ1 hφ2 using hφ
  obtain ⟨ψ, h1, h2⟩ := exists_logAbs_eq_finset_min φ Finset.univ Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_true_left, hφ2, le_min_iff] at h2
  refine ⟨ψ, d / 2, by linarith, h1 fun l _ => hφ1 l, ?_, ?_, ?_⟩
  · rintro u ⟨hu, h'⟩
    obtain ⟨l, e⟩ := (h2 u).2
    refine (hd' l).2 u hu ?_
    rw [e] at h'
    rcases min_le_iff.1 h' with h' | h'
    · exact (min_le_left _ _).trans_lt (by linarith [ha2 l])
    · exact (min_le_right _ _).trans_lt (by linarith [hb1 l])
  · intro K u hu
    obtain ⟨-, l, h' | h'⟩ := (mem_cubeBoundary_iff _ _ _ _).1 hu
    · have := ((h2 u).1 l).1; simp only [hx] at this; linarith [ha1 l]
    · have := ((h2 u).1 l).2; simp only [hx] at this; linarith [hb2 l]
  · intro f hf hf'
    let B' : LogBox := ⟨fun l => if l < i+1 then a l + f else B.lo l, fun l => if l < i+1 then b l - f else B.hi l, by
      intro l
      have := B.h l
      split_ifs with hl
      · have := (hd' ⟨l, hl⟩).1
        simp only at this
        refine ⟨?_, ?_, ?_⟩ <;> linarith [ha1 l, ha2 l, hb1 l, hb2 l]
      · exact this⟩
    have e1 : ∀ l : Fin (i+1), B'.lo l = a l + f := fun l => if_pos l.2
    have e2 : ∀ l : Fin (i+1), B'.hi l = b l - f := fun l => if_pos l.2
    have hc : ∀ K, cube K B' (i+1) = superlevelSet (cube K B (i+1)) ψ f := by
      intro K; ext u
      simp only [superlevelSet, mem_setOf_eq, mem_cube_iff, e1, e2]
      constructor
      · rintro ⟨hK, h3⟩
        refine ⟨⟨hK, fun l => ⟨?_, ?_⟩⟩, ?_⟩
        · linarith [ha1 l, (h3 l).1]
        · linarith [hb2 l, (h3 l).2]
        · obtain ⟨l, e⟩ := (h2 u).2
          rw [e]; simp only [hx]
          exact le_min (by linarith [(h3 l).1]) (by linarith [(h3 l).2])
      · rintro ⟨⟨hK, -⟩, h3⟩
        refine ⟨hK, fun l => ?_⟩
        have := (h2 u).1 l
        simp only [hx] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨B', fun K => ⟨hc K, ?_⟩⟩
    ext u
    rw [mem_cubeBoundary_iff, hc]
    simp only [superlevelSet, mem_setOf_eq, e1, e2]
    constructor
    · rintro ⟨⟨h3, h4⟩, l, h5⟩
      refine ⟨h3, le_antisymm ?_ h4⟩
      have := (h2 u).1 l
      simp only [hx] at this
      rcases h5 with h5 | h5 <;> linarith [this.1, this.2]
    · rintro ⟨h3, h4⟩
      refine ⟨⟨h3, h4.ge⟩, ?_⟩
      obtain ⟨l, e⟩ := (h2 u).2
      refine ⟨l, ?_⟩
      simp only [hx] at e
      rcases min_choice (G.lg (G.crd (i+1) l) u - a l) (b l - G.lg (G.crd (i+1) l) u) with h5 | h5
      · left; linarith
      · right; linarith

theorem exists_bound_logAbs {i} (φ : G.QFunction i) : ∃ M : ℝ, ∀ u, -M < φ.logAbs u ∧ φ.logAbs u < M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_logAbs φ).continuousOn
  refine ⟨M + 1, fun u => ?_⟩
  have := abs_le.1 (hM u trivial)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem exists_qIdeal_cutoff {i} {ψ : G.QFunction i} (hψ : IsQuotientSeenByAllStructures ψ) (J : G.LogFunctionIndex i) {f₁ f₂ : ℝ} (h : f₁ < f₂) :
    ∃ I : G.LogFunctionIndex i, ∀ (s : G.Str i), (∀ u ∈ G.See s (G.one i), ψ.logAbs u < f₁ → u ∈ G.See s I) ∧
      ∀ u ∈ G.See s I, f₂ < ψ.logAbs u → u ∈ G.See s J := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  obtain ⟨M, hM⟩ := exists_bound_logAbs (quotientOfIdeal J)
  obtain ⟨M', hM'⟩ := exists_bound_logAbs ψ
  simp only [logAbs_quotientOfIdeal] at hM
  obtain ⟨c, hc⟩ := exists_rat_gt (max (M / (f₂ - r)) 0)
  have c0 : (0:ℝ) < c := (le_max_right _ _).trans_lt hc
  have c1 : M < c * (f₂ - r) := by
    rw [← div_lt_iff₀ (by linarith)]; exact (le_max_left _ _).trans_lt hc
  obtain ⟨k, hk1, hk2⟩ := exists_logAbs_eq_const (G := G) i r
  let φ := quotientPowPos (quotientDiv ψ k) ⟨c, by exact_mod_cast c0⟩
  have hφ : IsQuotientSeenByAllStructures φ := ⟨(hψ.quotientDiv hk1).1.pow _, (hψ.quotientDiv hk1).2.pow _⟩
  have e : ∀ u, G.lg φ.num u - G.lg φ.den u = c * (ψ.logAbs u - r) := fun u => by
    have := logAbs_quotientPowPos (quotientDiv ψ k) ⟨c, by exact_mod_cast c0⟩ u
    rw [logAbs_quotientDiv, hk2] at this; exact this
  refine ⟨G.sup (G.mul J φ.num) φ.den, fun s => ⟨fun u hu h' => ?_, fun u hu h' => ?_⟩⟩
  · refine G.see_loc s ψ.num ψ.den φ.den _ (-M') f₁ u (hψ.1 s hu) (hψ.2 s hu) (hM' u).1 h' ?_ (hφ.2 s hu)
    intro u' _ h3
    have h3' : ψ.logAbs u' < f₁ := h3
    rw [G.lg_sup, G.lg_mul, max_eq_right]
    have := e u'
    have := G.lg_nonpos J u'
    nlinarith
  · have hu1 := G.see_sub s _ hu
    have : u ∈ G.See s (G.mul J φ.num) := by
      refine G.see_loc s ψ.num ψ.den _ _ f₂ M' u (hψ.1 s hu1) (hψ.2 s hu1) h' (hM' u).2 ?_ hu
      intro u' h3 _
      have h3' : f₂ < ψ.logAbs u' := h3
      rw [G.lg_sup, max_eq_left]
      rw [G.lg_mul]
      have := e u'
      have := (hM u').1
      nlinarith
    rw [G.see_mul] at this
    exact this.1

theorem exists_model_glue_along_levelSet (hg : G.GluingProperty) {i} {C : Set (G.L i)} (hC : IsCompact C) {ψ : G.QFunction i} (hψ : IsQuotientSeenByAllStructures ψ)
    {f f₀ : ℝ} (hf : f < f₀) {s t : G.Str i} (hs : sublevelSet C ψ f₀ ⊆ G.See s (G.one i))
    (ht : superlevelSet C ψ f ⊆ G.See t (G.one i)) (hst : {u ∈ C | ψ.logAbs u = f} ⊆ equivalenceLocus t s) :
    ∃ r : G.Str i, sublevelSet C ψ f ⊆ equivalenceLocus r s ∧ superlevelSet C ψ f ⊆ equivalenceLocus r t := by
  obtain ⟨d, hd, h⟩ := exists_pos_mem_of_lt_of_isCompact (isCompact_superlevelSet hC ψ f) (isOpen_equivalenceLocus t s) (f := fun u => ψ.logAbs u - f)
    ((continuous_logAbs ψ).sub continuous_const) (fun u hu h' => hst ⟨hu.1, by linarith [hu.2]⟩)
  obtain ⟨r, h1, h2⟩ := hg i C ψ f (min (f + d/2) f₀) s t hC (lt_min (by linarith) hf)
    (fun u hu => hψ.seeingLocus_one_subset s (hs ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)) (fun u hu => hψ.seeingLocus_one_subset t (ht hu))
    (fun u hu => mem_equivalenceLocus_symm (h u ⟨hu.1.1, hu.2⟩ (by linarith [hu.1.2.trans (min_le_left _ _)])))
  exact ⟨r, fun u hu => h1 ⟨hu.1, hu.2.trans (le_min (by linarith) hf.le)⟩, h2⟩
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
