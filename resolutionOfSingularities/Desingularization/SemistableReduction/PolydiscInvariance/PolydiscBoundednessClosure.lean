import Desingularization.SemistableReduction.PolydiscInvariance.HenselConstantSlope
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.PolydiscBoundedness
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
universe u

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {σ : Type}

def IsBoundedOnPolydisc (w : Desingularization.LogRegularModels.SeminormPoint k Ω) (F : MvPowerSeries σ Ω) : Prop := ∃ r M : ℝ, 0 < r ∧ Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r) F M

variable (hWeightedBoundProperties : WeightedBoundProperties k) (w : Desingularization.LogRegularModels.SeminormPoint k Ω) (hR : w.R = ⊤)
include hWeightedBoundProperties

theorem isBoundedOnPolydisc_mono {F : MvPowerSeries σ Ω} {r r' M M' : ℝ} (h : Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r) F M) (h0 : 0 ≤ r')
    (hr : r' ≤ r) (hM : M ≤ M') : Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r') F M' :=
  hWeightedBoundProperties.mono h (fun _ => ⟨h0, hr⟩) hM

theorem isBoundedOnPolydisc_add_and_sub {F G : MvPowerSeries σ Ω} (hF : IsBoundedOnPolydisc w F) (hG : IsBoundedOnPolydisc w G) : IsBoundedOnPolydisc w (F + G) ∧ IsBoundedOnPolydisc w (F - G) := by
  obtain ⟨r, M, hr, h1⟩ := hF
  obtain ⟨r', M', hr', h2⟩ := hG
  have a := isBoundedOnPolydisc_mono hWeightedBoundProperties w h1 (le_min hr.le hr'.le) (min_le_left _ _) (le_max_left M M')
  have b := isBoundedOnPolydisc_mono hWeightedBoundProperties w h2 (le_min hr.le hr'.le) (min_le_right _ _) (le_max_right M M')
  have hab := hWeightedBoundProperties.add (fun _ => le_min hr.le hr'.le) a b
  exact ⟨⟨_, _, lt_min hr hr', hab.1⟩, ⟨_, _, lt_min hr hr', hab.2⟩⟩

theorem isBoundedOnPolydisc_mul {F G : MvPowerSeries σ Ω} (hF : IsBoundedOnPolydisc w F) (hG : IsBoundedOnPolydisc w G) : IsBoundedOnPolydisc w (F * G) := by
  obtain ⟨r, M, hr, h1⟩ := hF
  obtain ⟨r', M', hr', h2⟩ := hG
  have a := isBoundedOnPolydisc_mono hWeightedBoundProperties w h1 (le_min hr.le hr'.le) (min_le_left _ _) le_rfl
  have b := isBoundedOnPolydisc_mono hWeightedBoundProperties w h2 (le_min hr.le hr'.le) (min_le_right _ _) le_rfl
  exact ⟨_, _, lt_min hr hr', hWeightedBoundProperties.mul (fun _ => le_min hr.le hr'.le) a b⟩

include hR in
theorem isBoundedOnPolydisc_C (c : Ω) : IsBoundedOnPolydisc w (C c : MvPowerSeries σ Ω) :=
  ⟨1, _, one_pos, (hWeightedBoundProperties.const (fun _ => zero_le_one)).1 c (by simp [hR])⟩

theorem isBoundedOnPolydisc_X (i : σ) : IsBoundedOnPolydisc w (X i : MvPowerSeries σ Ω) :=
  ⟨1, _, one_pos, (hWeightedBoundProperties.const (fun _ => zero_le_one)).2 i⟩

include hR in
theorem isBoundedOnPolydisc_zero : IsBoundedOnPolydisc w (0 : MvPowerSeries σ Ω) := by
  have h := isBoundedOnPolydisc_C hWeightedBoundProperties w hR (σ := σ) 0
  rwa [map_zero] at h

include hR in
theorem isBoundedOnPolydisc_one : IsBoundedOnPolydisc w (1 : MvPowerSeries σ Ω) := by
  have h := isBoundedOnPolydisc_C hWeightedBoundProperties w hR (σ := σ) 1
  rwa [map_one] at h

include hR in
theorem isBoundedOnPolydisc_natCast (n : ℕ) : IsBoundedOnPolydisc w (n : MvPowerSeries σ Ω) := by
  have h := isBoundedOnPolydisc_C hWeightedBoundProperties w hR (σ := σ) (n : Ω)
  rwa [map_natCast] at h

include hR in
theorem isBoundedOnPolydisc_pow {F : MvPowerSeries σ Ω} (hF : IsBoundedOnPolydisc w F) (n : ℕ) : IsBoundedOnPolydisc w (F ^ n) := by
  induction n with
  | zero => simpa using isBoundedOnPolydisc_one hWeightedBoundProperties w hR
  | succ n ih => rw [pow_succ]; exact isBoundedOnPolydisc_mul hWeightedBoundProperties w ih hF

include hR in
theorem isBoundedOnPolydisc_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ Ω) (h : ∀ i ∈ s, IsBoundedOnPolydisc w (F i)) :
    IsBoundedOnPolydisc w (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_zero hWeightedBoundProperties w hR
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isBoundedOnPolydisc_add_and_sub hWeightedBoundProperties w (h a (by simp)) (ih fun i hi => h i (by simp [hi]))).1

include hR in
theorem isBoundedOnPolydisc_inv {F : MvPowerSeries σ Ω} (hF : IsBoundedOnPolydisc w F) (h0 : constantCoeff F ≠ 0) : IsBoundedOnPolydisc w F⁻¹ := by
  obtain ⟨r, M, hr, h1⟩ := hF
  set c := constantCoeff F with hcdef
  have hc : 0 < w.v c := PointNorm.toFun_pos w hR h0
  have hcM : w.v c ≤ M := (hWeightedBoundProperties.nonneg h1).1
  have hM : 0 < M := lt_of_lt_of_le hc hcM
  have hr' : ∀ _i : σ, (0:ℝ) ≤ r := fun _ => hr.le
  have hC : Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r) (C c : MvPowerSeries σ Ω) M :=
    hWeightedBoundProperties.mono ((hWeightedBoundProperties.const hr').1 c (by simp [hR])) (fun _ => ⟨hr.le, le_rfl⟩) hcM
  have hF0 := (hWeightedBoundProperties.add hr' h1 hC).2
  set δ := w.v c / M with hδdef
  have hδ0 : 0 < δ := div_pos hc hM
  have hδ1 : δ ≤ 1 := (div_le_one hM).2 hcM
  have hs : Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => δ * r) (F - C c) (δ * M) :=
    isBoundedOnPolydisc_smul_radius_of_constantCoeff_eq_zero w hr' hF0 (by simp [hcdef]) hδ0.le hδ1
  have hδM : δ * M = w.v c := by rw [hδdef]; field_simp
  rw [hδM] at hs
  have hδr : ∀ _i : σ, (0:ℝ) ≤ δ * r := fun _ => (mul_pos hδ0 hr).le
  have hC' : Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => δ * r) (C c : MvPowerSeries σ Ω) (w.v c) :=
    (hWeightedBoundProperties.const hδr).1 c (by simp [hR])
  have hsum := (hWeightedBoundProperties.add hδr hs hC').1
  rw [sub_add_cancel] at hsum
  have hU : Desingularization.LogRegularModels.IsUnitIn w.R c := ⟨by simp [hR], h0, by simp [hR]⟩
  exact ⟨_, _, mul_pos hδ0 hr, hWeightedBoundProperties.inv hδr hU hsum⟩

include hR in
theorem isBoundedOnPolydisc_of_adjoin_eq (E : IntermediateField k Ω) (φ : E →ₐ[k] MvPowerSeries σ Ω)
    (hφ : ∀ x, constantCoeff (φ x) = (x : Ω)) (T : Set Ω) (hT : IntermediateField.adjoin k T = E)
    (hgen : ∀ x (hx : x ∈ E), x ∈ T → IsBoundedOnPolydisc w (φ ⟨x, hx⟩)) : ∀ x, IsBoundedOnPolydisc w (φ x) := by
  let S : IntermediateField k Ω :=
    { carrier := {x | ∃ hx : x ∈ E, IsBoundedOnPolydisc w (φ ⟨x, hx⟩)}
      mul_mem' := by
        rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
        refine ⟨E.mul_mem ha hb, ?_⟩
        have e : φ ⟨a * b, E.mul_mem ha hb⟩ = φ ⟨a, ha⟩ * φ ⟨b, hb⟩ := by rw [← map_mul]; rfl
        rw [e]; exact isBoundedOnPolydisc_mul hWeightedBoundProperties w h1 h2
      one_mem' := ⟨E.one_mem, by
        change IsBoundedOnPolydisc w (φ 1)
        rw [map_one]; exact isBoundedOnPolydisc_one hWeightedBoundProperties w hR⟩
      add_mem' := by
        rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
        refine ⟨E.add_mem ha hb, ?_⟩
        have e : φ ⟨a + b, E.add_mem ha hb⟩ = φ ⟨a, ha⟩ + φ ⟨b, hb⟩ := by rw [← map_add]; rfl
        rw [e]; exact (isBoundedOnPolydisc_add_and_sub hWeightedBoundProperties w h1 h2).1
      zero_mem' := ⟨E.zero_mem, by
        change IsBoundedOnPolydisc w (φ 0)
        rw [map_zero]; exact isBoundedOnPolydisc_zero hWeightedBoundProperties w hR⟩
      algebraMap_mem' := fun a => ⟨E.algebraMap_mem a, by
        change IsBoundedOnPolydisc w (φ (algebraMap k E a))
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; exact isBoundedOnPolydisc_C hWeightedBoundProperties w hR _⟩
      inv_mem' := by
        rintro a ⟨ha, h1⟩
        by_cases h0 : a = 0
        · subst h0
          refine ⟨by simp [E.zero_mem], ?_⟩
          have e : φ ⟨(0 : Ω)⁻¹, by simp [E.zero_mem]⟩ = 0 := by
            rw [← map_zero φ]; congr 1; ext; simp
          rw [e]; exact isBoundedOnPolydisc_zero hWeightedBoundProperties w hR
        · refine ⟨E.inv_mem ha, ?_⟩
          have hc : constantCoeff (φ ⟨a, ha⟩) ≠ 0 := by rw [hφ]; exact h0
          have e : φ ⟨a⁻¹, E.inv_mem ha⟩ = (φ ⟨a, ha⟩)⁻¹ := by
            rw [MvPowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul, ← map_one φ]
            congr 1; ext; simp [h0]
          rw [e]; exact isBoundedOnPolydisc_inv hWeightedBoundProperties w hR h1 hc }
  have hES : E ≤ S := by
    rw [← hT, IntermediateField.adjoin_le_iff]
    intro x hx
    have hxE : x ∈ E := hT ▸ IntermediateField.subset_adjoin k T hx
    exact ⟨hxE, hgen x hxE hx⟩
  intro x
  obtain ⟨_, h⟩ := hES x.2
  exact h

theorem exists_common_radius_bound {ι : Type} [Fintype ι] (F : ι → MvPowerSeries σ Ω) (h : ∀ i, IsBoundedOnPolydisc w (F i)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ i, Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r) (F i) M := by
  classical
  choose r M hr hB using h
  have hm : ∀ j, 0 < min 1 (r j) := fun j => lt_min one_pos (hr j)
  refine ⟨∏ i, min 1 (r i), 1 + ∑ i, M i, Finset.prod_pos fun i _ => hm i, ?_, fun i => ?_⟩
  · have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hWeightedBoundProperties.nonneg (hB i)).2
    linarith
  · refine isBoundedOnPolydisc_mono hWeightedBoundProperties w (hB i) (Finset.prod_nonneg fun j _ => (hm j).le) ?_ ?_
    · calc ∏ j, min 1 (r j) ≤ min 1 (r i) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            exact mul_le_of_le_one_right (hm i).le
              (Finset.prod_le_one₀ (fun j _ => (hm j).le) fun j _ => min_le_left _ _)
        _ ≤ r i := min_le_right _ _
    · have hs := Finset.single_le_sum (f := M) (fun j _ => (hWeightedBoundProperties.nonneg (hB j)).2) (Finset.mem_univ i)
      linarith

theorem exists_common_radius_bound_one_of_constantCoeff_eq_zero {ι : Type} [Fintype ι] (F : ι → MvPowerSeries σ Ω) (h : ∀ i, IsBoundedOnPolydisc w (F i))
    (h0 : ∀ i, constantCoeff (F i) = 0) : ∃ r : ℝ, 0 < r ∧ ∀ i, Desingularization.SemistableReduction.CubeTranslations.IsBoundedOnPolydisc w (fun _ => r) (F i) 1 := by
  obtain ⟨r, M, hr, hM, hB⟩ := exists_common_radius_bound hWeightedBoundProperties w F h
  have hc0 : 0 < 1 / (1 + M) := by positivity
  have hc1 : 1 / (1 + M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨1 / (1 + M) * r, mul_pos hc0 hr, fun i => ?_⟩
  have hs := isBoundedOnPolydisc_smul_radius_of_constantCoeff_eq_zero w (fun _ => hr.le) (hB i) (h0 i) hc0.le hc1
  refine hWeightedBoundProperties.mono hs (fun _ => ⟨(mul_pos hc0 hr).le, le_rfl⟩) ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith

end
end Desingularization.SemistableReduction.CubeTranslations.PolydiscBoundedness
