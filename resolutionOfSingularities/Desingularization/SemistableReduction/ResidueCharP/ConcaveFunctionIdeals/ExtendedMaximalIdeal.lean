import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SmallConstantCombination
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)

theorem isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion_formField {f : L.FormField} : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) f ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).2 h2, by rw [← map_inv₀]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).1 h2, by show L.incl f⁻¹ ∈ R; rw [map_inv₀]; exact h3⟩

theorem mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn {f : L.FormField} : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ↔ L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  show (f ∈ L.restrictSubalgebra R ∧ ¬ _) ↔ (L.incl f ∈ R ∧ ¬ _)
  rw [isUnitIn_restrictSubalgebra_iff_isUnitIn_inclusion_formField]; rfl

theorem mem_of_mem_baseChangeSubalgebra_restrictSubalgebra {x : K} (hx : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R)) : x ∈ R :=
  (Algebra.adjoin_le (by rintro _ ⟨s, hs, rfl⟩; exact hs) : L.baseChangeSubalgebra (L.restrictSubalgebra R) ≤ R) hx

variable {R}

theorem isUnitIn_of_not_mem_nonunitsIn {x : K} (hx : x ∈ R) (h : x ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x := by
  by_contra h'
  exact h ⟨hx, h'⟩

theorem mul_isUnitIn {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R y) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

variable (hM : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
include hM

theorem add_mem_nonunitsIn {x y : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : x + y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hMe⟩ := hM
  rw [← hMe] at hx hy ⊢
  exact M.add_mem hx hy

theorem sub_mem_nonunitsIn {x y : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : x - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hMe⟩ := hM
  rw [← hMe] at hx hy ⊢
  exact M.sub_mem hx hy

theorem zero_mem_nonunitsIn : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hMe⟩ := hM
  rw [← hMe]
  exact M.zero_mem

theorem mul_mem_nonunitsIn {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : r * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hMe⟩ := hM
  rw [← hMe] at hx ⊢
  have := M.smul_mem (⟨r, hr⟩ : R) hx
  rwa [Subalgebra.smul_def] at this

theorem sum_mem_nonunitsIn {N : ℕ} (f : Fin N → K) (hf : ∀ i, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : ∑ i, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  Finset.sum_induction f (· ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (fun _ _ ha hb => add_mem_nonunitsIn hM ha hb) (zero_mem_nonunitsIn hM) fun i _ => hf i

variable (hmo : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
include hmo

theorem mem_nonunitsIn_of_isSmallConstantCombination {w : K} (hw : IsSmallConstantCombination L (L.restrictSubalgebra R) w) : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨n, d, u, hd, hu, rfl⟩ := hw
  refine sum_mem_nonunitsIn hM _ fun l => ?_
  rw [mul_comm]
  exact mul_mem_nonunitsIn hM (hu l) (hmo _ (hd l))

theorem mem_extendedMaxIdeal_iff (x : L.baseChangeSubalgebra (L.restrictSubalgebra R)) : x ∈ L.extendedMaxIdeal (L.restrictSubalgebra R) ↔ (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  constructor
  · intro hx
    unfold FunctionFieldFormOver.extendedMaxIdeal at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, he⟩ | ⟨c, hc, he⟩
      · rw [← he]; exact (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 hs
      · rw [he]; exact hmo c hc
    | zero => exact zero_mem_nonunitsIn hM
    | add x y _ _ hx hy => exact add_mem_nonunitsIn hM hx hy
    | smul a x _ hx => exact mul_mem_nonunitsIn hM (mem_of_mem_baseChangeSubalgebra_restrictSubalgebra L R a.2) hx
  · intro hx
    obtain ⟨s, hs, n, c, t, hc, ht, he⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra_of_residueField_eq L _ x.2
    have hw : IsSmallConstantCombination L (L.restrictSubalgebra R) (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) := ⟨n, c, t, hc, ht, rfl⟩
    have hsN : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
      rw [mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn]
      have : L.incl s = (x : K) - ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) := by rw [he]; ring
      rw [this]
      exact sub_mem_nonunitsIn hM hx (mem_nonunitsIn_of_isSmallConstantCombination L hM hmo hw)
    have hxe : x = (⟨L.incl s, inclusion_mem_extendSubalgebra L _ hs⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R)) +
        ∑ i, (⟨algebraMap g.Eb K (c i), algebraMap_mem_extendSubalgebra L _ (hc i).le⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R)) * ⟨L.incl (t i), inclusion_mem_extendSubalgebra L _ (ht i)⟩ :=
      Subtype.ext (by rw [he]; simp)
    rw [hxe]
    exact Ideal.add_mem _ (Ideal.subset_span (Or.inl ⟨s, hsN, rfl⟩))
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨c i, hc i, rfl⟩)))

theorem extendedMaxIdeal_isPrime : (L.extendedMaxIdeal (L.restrictSubalgebra R)).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : L.baseChangeSubalgebra (L.restrictSubalgebra R)) ∈ L.extendedMaxIdeal (L.restrictSubalgebra R) := by rw [h]; exact Submodule.mem_top
    rw [mem_extendedMaxIdeal_iff L hM hmo] at h1
    exact h1.2 ⟨R.one_mem, by simp, by simpa using R.one_mem⟩
  · rw [mem_extendedMaxIdeal_iff L hM hmo] at hxy ⊢
    rw [mem_extendedMaxIdeal_iff L hM hmo]
    by_contra hcon
    push_neg at hcon
    exact hxy.2 (mul_isUnitIn (isUnitIn_of_not_mem_nonunitsIn (mem_of_mem_baseChangeSubalgebra_restrictSubalgebra L R x.2) hcon.1) (isUnitIn_of_not_mem_nonunitsIn (mem_of_mem_baseChangeSubalgebra_restrictSubalgebra L R y.2) hcon.2))

theorem exists_not_mem_extendedMaxIdeal_mul_mem_span (hP : IsPointDefinedOverForm L R) (G : Set K) {z : K} (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) :
    ∃ b : L.baseChangeSubalgebra (L.restrictSubalgebra R), b ∉ L.extendedMaxIdeal (L.restrictSubalgebra R) ∧ (b : K) * z ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) G := by
  have hp := extendedMaxIdeal_isPrime L hM hmo
  have h1 : (1 : L.baseChangeSubalgebra (L.restrictSubalgebra R)) ∉ L.extendedMaxIdeal (L.restrictSubalgebra R) := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hz' : z ∈ Submodule.span R G := hz
  induction hz' using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1, by simpa using Submodule.subset_span hx⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨b, hb, e1⟩ := hx hx'
    obtain ⟨b', hb', e2⟩ := hy hy'
    refine ⟨b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    have := Submodule.add_mem _ (Submodule.smul_mem _ b' e1) (Submodule.smul_mem _ b e2)
    rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
    rw [show ((b * b' : L.baseChangeSubalgebra (L.restrictSubalgebra R)) : K) * (x + y) = (b' : K) * ((b : K) * x) + (b : K) * ((b' : K) * y) by push_cast; ring]
    exact this
  | smul r x hx' hx =>
    obtain ⟨b, hb, e1⟩ := hx hx'
    obtain ⟨a, b₁, hb₁, hr⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.mem_localizationAt_iff hp).1 ((le_of_eq hP) r.2)
    have hb0 : (b₁ : K) ≠ 0 := fun h => hb₁ (by
      have : b₁ = 0 := Subtype.ext h
      rw [this]; exact Ideal.zero_mem _)
    refine ⟨b₁ * b, fun h => (hp.mem_or_mem h).elim hb₁ hb, ?_⟩
    have := Submodule.smul_mem _ a e1
    rw [Subalgebra.smul_def] at this
    rw [Subalgebra.smul_def, hr, smul_eq_mul, show ((b₁ * b : L.baseChangeSubalgebra (L.restrictSubalgebra R)) : K) * ((a : K) / (b₁ : K) * x) = (a : K) * ((b : K) * x) by
      push_cast; field_simp]
    exact this

theorem mem_of_inclusion_mem_span_union_smallConstants (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (hP : IsPointDefinedOverForm L R) (I' : Set L.FormField)
    (hIS : I' ⊆ L.restrictSubalgebra R) (hI0 : (0 : L.FormField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ L.restrictSubalgebra R, ∀ i ∈ I', s * i ∈ I') (hpi : L.uniformizerForm ∈ I') {x : L.FormField} (hx : x ∈ L.restrictSubalgebra R)
    (h : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    x ∈ I' := by
  obtain ⟨b, hb, hbz⟩ := exists_not_mem_extendedMaxIdeal_mul_mem_span L hM hmo hP _ h
  obtain ⟨i, hi, w, hw, hiw⟩ := isIdealCombination_of_mem_span L hIS hI0 hIadd hImul hbz
  obtain ⟨s, hs, n, c, t, hc, ht, he⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra_of_residueField_eq L _ b.2
  have hw' : IsSmallConstantCombination L (L.restrictSubalgebra R) (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) := ⟨n, c, t, hc, ht, rfl⟩
  have hsU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) s := by
    by_contra hcon
    refine hb ((mem_extendedMaxIdeal_iff L hM hmo b).2 ?_)
    rw [he]
    exact add_mem_nonunitsIn hM ((mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 ⟨hs, hcon⟩) (mem_nonunitsIn_of_isSmallConstantCombination L hM hmo hw')
  have hsx : s * x ∈ I' := by
    refine mem_of_isIdealCombination_inclusion L hS hD hI0 hIadd hImul hpi ⟨i, hi, _,
      isSmallCoeffSum_add L _ hw (isSmallCoeffSum_neg L _ (isSmallCoeffSum_mul L _ hw' (inclusion_mem_extendSubalgebra L _ hx))), ?_⟩
    rw [he] at hiw
    rw [map_mul]
    linear_combination hiw
  have : x = s⁻¹ * (s * x) := by rw [← mul_assoc, inv_mul_cancel₀ hsU.2.1, one_mul]
  rw [this]
  exact hImul _ hsU.2.2 _ hsx

theorem mem_span_of_inclusion_mem_span_union_smallConstants (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (hP : IsPointDefinedOverForm L R) (J : Set L.FormField)
    (hJ : J ⊆ L.restrictSubalgebra R) (hpi : L.uniformizerForm ∈ J) {x : L.FormField} (hx : x ∈ L.restrictSubalgebra R)
    (h : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' J ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) J := by
  have hIS : ∀ z ∈ Submodule.span (L.restrictSubalgebra R) J, z ∈ L.restrictSubalgebra R := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact hJ hx
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx
  refine mem_of_inclusion_mem_span_union_smallConstants L hM hmo hS hD hP (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) J) hIS (Submodule.zero_mem _)
    (fun i hi j hj => Submodule.add_mem _ hi hj) (fun s hs i hi => ?_) (Submodule.subset_span hpi) hx ?_
  · have := Submodule.smul_mem (Submodule.span (L.restrictSubalgebra R) J) (⟨s, hs⟩ : L.restrictSubalgebra R) hi
    rwa [Subalgebra.smul_def] at this
  · exact Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono Submodule.subset_span)) h

end
end Desingularization.SemistableReduction.LevelIdeals
