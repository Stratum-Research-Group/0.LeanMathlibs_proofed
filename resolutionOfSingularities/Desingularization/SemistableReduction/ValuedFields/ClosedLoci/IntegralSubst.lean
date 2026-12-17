import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Displacement
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_add {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_smul {c : P} (hc : ‖c‖ ≤ 1) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c • f) := fun I => by
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) (hf I)

lemma isIntegral_sum {ι : Type} (s : Finset ι) (f : ι → series j P) (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isIntegral_subst {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (subst w g) := by
  have hA : IsAdmissible 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  rw [← comp_eq_subst h0]
  exact isIntegral_of_supNorm_le (hasBoundedCoeffs_comp hA le_rfl zero_le_one ⟨1, hg⟩)
    ((supNorm_comp_le hA le_rfl zero_le_one ⟨1, hg⟩).trans (supNorm_le zero_le_one hg))

lemma coeff_linearForm (v : Fin j → P) (b : Fin j) :
    coeff (Finsupp.single b 1) (∑ c, C (v c) * (X c : series j P)) = v b := by
  classical
  rw [map_sum]
  simp_rw [coeff_C_mul, coeff_X]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; rw [if_neg, mul_zero]
    intro h; exact hc (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

variable [CompleteSpace P]

theorem exists_limit (hLI : LatticeInfimum.{u}) (hLC : IsLinearlyCompact.{u}) (hN : NewtonPolygon.{u}) (hmaxi : IsMaximallyComplete P)
    (W : ℕ → Fin j → series j P) (hint : ∀ n m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (W n m) ∧ constantCoeff (W n m) = 0)
    (hstep : ∀ n, ∃ W' : Fin j → series j P, (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (W' m) ∧ constantCoeff (W' m) = 0) ∧
      ∀ m, W (n + 1) m = subst (W n) (W' m))
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ n, c ≤ ‖linearPart (W n)‖) :
    ∃ (Uinf : Fin j → series j P) (Un : ℕ → Fin j → series j P), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Uinf i)) ∧
      (∀ n i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Un n i) ∧ constantCoeff (Un n i) = 0 ∧ Uinf i = subst (W n) (Un n i)) ∧
      (∀ n, linearPart (Un n) ≠ 0) ∧ ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖linearPart (Un n)‖ := by
  classical
  choose W' hW'int hW'eq using hstep
  have h0 : ∀ n m, constantCoeff (W n m) = 0 := fun n m => (hint n m).2
  have hdet : ∀ n, (linearMap (W n)).det ≠ 0 := fun n h => by
    have := hc n; rw [linearPart_eq, h, norm_zero] at this; linarith
  have hunit : ∀ n, IsUnit (linearMap (W n)).det := fun n => isUnit_iff_ne_zero.2 (hdet n)
  have hent : ∀ (w : Fin j → series j P), (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) →
      ∀ a b, ‖linearMap w a b‖ ≤ 1 := fun w hw a b => (hw a).1 _
  obtain ⟨Ω, hΩ1, hΩ⟩ := hLI j P hmaxi (fun n => linearMap (W n)) (fun n => linearMap (W' n)) c hc0
    (fun n a b => ⟨hent _ (hint n) a b, hent _ (hW'int n) a b⟩)
    (fun n => by
      show linearMap (W (n + 1)) = linearMap (W' n) * linearMap (W n)
      rw [show W (n + 1) = fun m => subst (W n) (W' n m) from funext (hW'eq n), linearMatrix_subst (h0 n)])
    (fun n => by rw [← linearPart_eq]; exact hc n)
  let S : Fin j → ℕ → Set (series j P) := fun i n => {f | ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ constantCoeff g = 0 ∧
    f = subst (W n) g ∧ ∀ b, coeff (Finsupp.single b 1) f = Ω i b}
  have hSint : ∀ i n, ∀ f ∈ S i n, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f := by
    rintro i n f ⟨g, hg, -, rfl, -⟩; exact isIntegral_subst (hint n) hg
  have hne : ∀ i n, (S i n).Nonempty := by
    intro i n
    set M := Ω * (linearMap (W n))⁻¹
    refine ⟨_, ∑ c, C (M i c) * X c, isIntegral_sum _ _ fun c _ => ?_, by simp, rfl, fun b => ?_⟩
    · intro I; rw [coeff_C_mul, norm_mul]
      exact mul_le_one₀ (hΩ1 n i c) (norm_nonneg _) (isIntegral_X c I)
    · rw [linearPart_subst (h0 n), show Ω i b = (M * linearMap (W n)) i b by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hunit n), Matrix.mul_one]]
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [coeff_linearForm]; rfl
  have hdec : ∀ i n, S i (n + 1) ⊆ S i n := by
    rintro i n f ⟨g, hg, hg0, rfl, hlin⟩
    refine ⟨subst (W' n) g, isIntegral_subst (hW'int n) hg, ?_, ?_, ?_⟩
    · rw [constantCoeff_subst (fun m => (hW'int n m).2), hg0]
    · rw [subst_subst (fun m => (hW'int n m).2) (h0 n), show W (n + 1) = fun m => subst (W n) (W' n m)
        from funext (hW'eq n)]
    · exact hlin
  have hcos : ∀ i n, ∀ f ∈ S i n, ∀ g ∈ S i n, ∀ h ∈ S i n, ∀ c : P, ‖c‖ ≤ 1 →
      f + c • (g - h) ∈ S i n := by
    rintro i n f ⟨a, ha, ha0, rfl, hfl⟩ g ⟨b, hb, hb0, rfl, hgl⟩ h ⟨d, hd, hd0, rfl, hhl⟩ c hcn
    have hs := constantCoeff_eq_zero (h0 n)
    refine ⟨a + c • (b - d), isIntegral_add ha (isIntegral_smul hcn (isIntegral_sub hb hd)), ?_, ?_, fun e => ?_⟩
    · simp [ha0, hb0, hd0]
    · rw [subst_add hs, subst_smul hs, subst_sub hs]
    · rw [map_add, map_smul, map_sub, hfl, hgl, hhl]; simp
  have hcl : ∀ i n (f : series j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S i n, ∀ I ∈ T, coeff I g = coeff I f) →
      f ∈ S i n := by
    intro i n f hT
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j P (W n) (hint n) (by rw [linearPart_eq]; exact hdet n)
    have hs0 : ∀ m, constantCoeff (s m) = 0 := fun m => (hs m).1
    refine ⟨subst s f, fun J => ?_, ?_, ?_, fun b => ?_⟩
    · obtain ⟨g, ⟨gT, hgT, -, rfl, -⟩, hag⟩ := hT (finite_setOf_degree_le J.degree).toFinset
      rw [coeff_subst_congr hs0 (f' := subst (W n) gT) fun I hI =>
          (hag I ((finite_setOf_degree_le J.degree).mem_toFinset.2 hI)).symm,
        subst_subst (h0 n) hs0, show (fun m => subst s (W n m)) = fun m => X m from
          funext fun m => (hs m).2.1, subst_X_self]
      exact hgT J
    · obtain ⟨g, ⟨gT, -, hgT0, rfl, -⟩, hag⟩ := hT {0}
      rw [constantCoeff_subst hs0, ← coeff_zero_eq_constantCoeff_apply,
        ← hag 0 (Finset.mem_singleton_self 0), coeff_zero_eq_constantCoeff_apply,
        constantCoeff_subst (h0 n), hgT0]
    · rw [subst_subst hs0 (h0 n), show (fun m => subst (W n) (s m)) = fun m => X m from
        funext fun m => (hs m).2.2, subst_X_self]
    · obtain ⟨g, ⟨gT, -, -, rfl, hl⟩, hag⟩ := hT {Finsupp.single b 1}
      rw [← hag _ (Finset.mem_singleton_self _), hl]
  have hU : ∀ i, (⋂ n, S i n).Nonempty := fun i =>
    hLC j P hmaxi.sph (S i) (fun n => ⟨hne i n, hdec i n⟩) (hSint i) (hcos i) (hcl i)
  choose Uinf hUinf using hU
  have hmem : ∀ i n, Uinf i ∈ S i n := fun i n => Set.mem_iInter.1 (hUinf i) n
  choose Un hUn hUn0 hUneq hUnl using hmem
  let Un' : ℕ → Fin j → series j P := fun n i => Un i n
  have hlinM : ∀ n, linearMap (Un' n) * linearMap (W n) = Ω := fun n => by
    ext i b
    rw [Matrix.mul_apply, ← hUnl i n b, hUneq i n, linearPart_subst (h0 n)]
    rfl
  have hlinM' : ∀ n, linearMap (Un' n) = Ω * (linearMap (W n))⁻¹ := fun n => by
    rw [← hlinM n, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hunit n), Matrix.mul_one]
  have hbig : ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖linearPart (Un' n)‖ := fun γ hγ => by
    obtain ⟨n, hn⟩ := hΩ γ hγ
    exact ⟨n, by rw [linearPart_eq, hlinM']; exact hn⟩
  refine ⟨Uinf, Un', fun i => hSint i 0 _ (Set.mem_iInter.1 (hUinf i) 0), fun n i => ⟨hUn i n, hUn0 i n, hUneq i n⟩,
    fun n hz => ?_, hbig⟩
  obtain ⟨n', hn'⟩ := hbig (1 / 2) (by norm_num)
  have hΩ0 : Ω.det = 0 := by rw [← hlinM n, Matrix.det_mul, ← linearPart_eq, hz, zero_mul]
  rw [linearPart_eq, hlinM', Matrix.det_mul, hΩ0, zero_mul, norm_zero] at hn'
  norm_num at hn'

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect
