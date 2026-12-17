import Foliation.Curves.GlobalStep.FrameTubeStatements
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

namespace Foliation.Curves.GlobalStep.Seeing
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem centre_of_dominates {w : SeminormPoint k K} {R' R : Subalgebra k K} (h : w.HasCenter R') (hd : Dominates R' R) :
    w.HasCenter R := by
  refine ⟨le_trans hd.1 h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact ((h.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    exact (h.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem over_trans {W₁ W₂ W₃ : Model k K} (h1 : LiesOver W₁ W₂) (h2 : LiesOver W₂ W₃) : LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R₂, hR₂, hd⟩ := h1 R hR
  obtain ⟨R₃, hR₃, hd'⟩ := h2 R₂ hR₂
  exact ⟨R₃, hR₃, Seeing.dominates_trans hd hd'⟩

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have : r • x = (⟨(r : K), h r.2⟩ : R') • x := rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (e : K) : e ∈ spanIn R {e} :=
  Submodule.subset_span (Set.mem_singleton e)

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {e : K} (he : e ∈ R) (h1 : (1 : K) ∈ spanIn R {e}) : IsUnitIn R e := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact zero_ne_one ha
  have : e⁻¹ = (a : K) := (eq_inv_of_mul_eq_one_left ha).symm
  exact ⟨he, he0, this ▸ a.2⟩

theorem mem_of_pow_mem_of_normal {R : Subalgebra k K} (hR : IsNormal R) {q : K} {n : ℕ} (hn : 0 < n) (h : q ^ n ∈ R) :
    q ∈ R := by
  apply hR
  refine ⟨Polynomial.X ^ n - Polynomial.C (⟨q ^ n, h⟩ : R), Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

theorem pt_v_mul (w : SeminormPoint k K) (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (hw ▸ trivial) y (hw ▸ trivial)

theorem pt_v_pos (w : SeminormPoint k K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  have h := w.supp x (hw ▸ trivial)
  rcases (w.nonneg x).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    apply h.1 h'.symm
    refine ⟨hw ▸ trivial, hx, hw ▸ trivial⟩

theorem pt_v_inv (w : SeminormPoint k K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have h := pt_v_mul w hw x x⁻¹
  rw [mul_inv_cancel₀ hx, w.one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem pt_v_div (w : SeminormPoint k K) (hw : w.R = ⊤) (x : K) {y : K} (hy : y ≠ 0) : w.v (x / y) = w.v x / w.v y := by
  rw [div_eq_mul_inv, pt_v_mul w hw, pt_v_inv w hw hy, div_eq_mul_inv]

theorem pt_v_pow (w : SeminormPoint k K) (hw : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, pt_v_mul w hw, ih, pow_succ]

theorem mem_or_inv_mem_of_forall_pt [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hR : IsPoint R) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → w.v b = max (w.v a) 1) : a ∈ R ∨ a⁻¹ ∈ R := by
  have hb1 : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenter R → 1 ≤ w.v b := fun w hw hc => (h w hw hc).symm ▸ le_max_right _ _
  have hbinv : b⁻¹ ∈ R := by
    refine ((ChartProperties.valuativeCriterion k).mem hR).2 fun w hw hc => ?_
    rw [pt_v_inv w hw hb]; exact inv_le_one_of_one_le₀ (hb1 w hw hc)
  have hab : a * b⁻¹ ∈ R := by
    refine ((ChartProperties.valuativeCriterion k).mem hR).2 fun w hw hc => ?_
    rw [pt_v_mul w hw, pt_v_inv w hw hb, ← div_eq_mul_inv, div_le_one (lt_of_lt_of_le one_pos (hb1 w hw hc)), h w hw hc]
    exact le_max_left _ _
  obtain ⟨w, hw, hc⟩ := (ChartProperties.valuativeCriterion k).ex hR
  have hvb := h w hw hc
  have hbpos : 0 < w.v b := lt_of_lt_of_le one_pos (hb1 w hw hc)
  rcases le_or_gt 1 (w.v a) with h1 | h1
  ·
    have hv : w.v (a * b⁻¹) = 1 := by
      rw [pt_v_mul w hw, pt_v_inv w hw hb, hvb, max_eq_left h1, mul_inv_cancel₀ (by linarith)]
    have hu : IsUnitIn R (a * b⁻¹) := by
      by_contra hn
      have := ((hc.2 _ hab).2.2 hn)
      rw [hv] at this; exact lt_irrefl _ this
    right
    have : a⁻¹ = (a * b⁻¹)⁻¹ * b⁻¹ := by rw [mul_inv, inv_inv]; field_simp
    rw [this]; exact R.mul_mem hu.2.2 hbinv
  ·
    have hv : w.v b⁻¹ = 1 := by rw [pt_v_inv w hw hb, hvb, max_eq_right h1.le, inv_one]
    have hu : IsUnitIn R b⁻¹ := by
      by_contra hn
      have := ((hc.2 _ hbinv).2.2 hn)
      rw [hv] at this; exact lt_irrefl _ this
    left
    have : a = (a * b⁻¹) * (b⁻¹)⁻¹ := by field_simp
    rw [this]; exact R.mul_mem hab hu.2.2

end

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isOpenIn_self {W : Model k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => (ChartProperties.normalVarietyProperties k).pt hW hR⟩

theorem isOpenIn_self_of_isOpenIn {V W : Model k K} (hV : IsOpenSubspace V W) : IsOpenSubspace V V :=
  ⟨subset_rfl, hV.2⟩

theorem isPoint_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_isPoint {R : Subalgebra k K} (hR : IsPoint R) : IsLocalSubalgebra R := ((ChartProperties.subalgebraSpectrumProperties k).pt hR).1

theorem isLocalSubalgebra_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R :=
  isLocalSubalgebra_of_isPoint (Seeing.isPoint_of_mem_isVariety hW hR)

theorem isCoherentIdeal_subset {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R :=
  ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hJ hR).1

theorem spanIn_isCoherentIdeal_eq {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : spanIn R (J R) = J R :=
  ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hJ hR).2.1

theorem isVariety_of_isPrincipalizingBlowupModel {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) :
    IsNormalVariety W := by
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  exact ((ChartProperties.normalizedBlowupChartDescription k).var hX.1 hJ).1

theorem isFrameBlowupModel_isVariety_modif {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} {W' : Model k K} (h : IsFrameBlowupModel W β W') :
    IsNormalVariety W' ∧ IsProperBirational W' W := by
  obtain ⟨J, hJ, rfl⟩ := h
  exact ⟨((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1, ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1⟩

theorem pull_eq_spanIn {W : Model k K} (hW : IsNormalVariety W) (J : IdealSheaf k K) {R₀ S : Subalgebra k K} (hR₀ : R₀ ∈ W)
    (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) : pullback W J S = spanIn S (J R₀) :=
  (ChartProperties.idealSheafAxioms k).pull_at hW hR₀ hS hd

theorem pull_eq_spanIn_of_dominates {W : Model k K} (hW : IsNormalVariety W) (J : IdealSheaf k K) {R₀ R R' : Subalgebra k K} (hR₀ : R₀ ∈ W)
    (hR : IsLocalSubalgebra R) (hR' : IsLocalSubalgebra R') (hd0 : Dominates R R₀) (hd : Dominates R' R) :
    pullback W J R' = spanIn R' (pullback W J R) := by
  rw [pull_eq_spanIn hW J hR₀ hR' (Seeing.dominates_trans hd hd0), pull_eq_spanIn hW J hR₀ hR hd0, Seeing.spanIn_spanIn_of_le hd.1]

theorem pull_principal_of_dominates {W : Model k K} (hW : IsNormalVariety W) (J : IdealSheaf k K) {R₀ R R' : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hR : IsLocalSubalgebra R) (hR' : IsLocalSubalgebra R') (hd0 : Dominates R R₀) (hd : Dominates R' R) {e : K}
    (he : pullback W J R = spanIn R {e}) : pullback W J R' = spanIn R' {e} := by
  rw [pull_eq_spanIn_of_dominates hW J hR₀ hR hR' hd0 hd, he, Seeing.spanIn_spanIn_of_le hd.1]

theorem pull_generator_ne_zero {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hd : Dominates R R₀) {e : K} (he : pullback W J R = spanIn R {e}) : e ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hJ hR₀
  have hf : f ∈ J R₀ := by rw [hT]; exact Submodule.subset_span hfT
  have : f ∈ pullback W J R := Submodule.subset_span ⟨R₀, hR₀, hd, hf⟩
  rintro rfl
  rw [he] at this
  unfold spanIn at this
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at this
  obtain ⟨a, ha⟩ := this
  exact hf0 (by rw [← ha, smul_zero])

theorem pull_generator_mem {W : Model k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) {e : K} (he : pullback W J R = spanIn R {e}) : e ∈ R := by
  have : e ∈ pullback W J R := he ▸ mem_spanIn_singleton_self R e
  rw [pull_eq_spanIn hW J hR₀ hRl hd] at this
  exact Seeing.spanIn_subset_of_subset (fun x hx => hd.1 (isCoherentIdeal_subset hW hJ hR₀ hx)) this

theorem one_mem_of_isCosupportedIn {W : Model k K} (hW : IsNormalVariety W) {J β : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hc : IsCosupportedIn W J β)
    {S : Subalgebra k K} (hS : S ∈ W) (h1 : (1 : K) ∈ β S) : (1 : K) ∈ J S := by
  obtain ⟨-, n, hn⟩ := hc S hS h1
  rw [one_pow, spanIn_isCoherentIdeal_eq hW hJ hS] at hn
  exact hn

theorem generator_isUnitIn_of_le_one_mem {W : Model k K} (hW : IsNormalVariety W) {J β : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hc : IsCosupportedIn W J β)
    {S R R₀ : Subalgebra k K} (hS : S ∈ W) (h1 : (1 : K) ∈ β S) (hRS : R ≤ S) (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R)
    (hd : Dominates R R₀) {e : K} (he : pullback W J R = spanIn R {e}) : IsUnitIn S e := by
  have hJS : J S = spanIn S (J R₀) := (ChartProperties.idealSheafAxioms k).gen hW hJ hR₀ hS (le_trans hd.1 hRS)
  have h1J := one_mem_of_isCosupportedIn hW hJ hc hS h1
  rw [hJS, ← Seeing.spanIn_spanIn_of_le hRS (J R₀), ← pull_eq_spanIn hW J hR₀ hRl hd, he, Seeing.spanIn_spanIn_of_le hRS] at h1J
  exact isUnitIn_of_one_mem_spanIn (hRS (pull_generator_mem hW hJ hR₀ hRl hd he)) h1J

theorem one_mem_of_one_mem_pull {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {R₀ R : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) (h1 : (1 : K) ∈ pullback W β R) : (1 : K) ∈ β R₀ := by
  by_contra hn
  have hsub : β R₀ ⊆ nonUnits R := by
    intro f hf
    refine hd.2 ⟨isCoherentIdeal_subset hW hβ hR₀ hf, fun hu => hn ?_⟩
    have : (1 : K) = f⁻¹ * f := (inv_mul_cancel₀ hu.2.1).symm
    rw [← spanIn_isCoherentIdeal_eq hW hβ hR₀, this]
    have : f⁻¹ * f = (⟨f⁻¹, hu.2.2⟩ : R₀) • f := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  rw [pull_eq_spanIn hW β hR₀ hRl hd] at h1
  have h2 : spanIn R (β R₀) ⊆ spanIn R (nonUnits R) := Submodule.span_mono hsub
  rw [(ChartProperties.subalgebraSpectrumProperties k).nonU_add hRl] at h2
  exact (h2 h1).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem pull_generator_isUnitIn_of_one_mem_pull {W : Model k K} (hW : IsNormalVariety W) {J β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hJ : IsCoherentIdeal W J)
    (hc : IsCosupportedIn W J β) {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀)
    (h1 : (1 : K) ∈ pullback W β R) {e : K} (he : pullback W J R = spanIn R {e}) : IsUnitIn R e := by
  have h0 := one_mem_of_isCosupportedIn hW hJ hc hR₀ (one_mem_of_one_mem_pull hW hβ hR₀ hRl hd h1)
  have : (1 : K) ∈ pullback W J R := Submodule.subset_span ⟨R₀, hR₀, hd, h0⟩
  rw [he] at this
  exact isUnitIn_of_one_mem_spanIn (pull_generator_mem hW hJ hR₀ hRl hd he) this

theorem inorm_eq_v_generator {W W' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W J) {w : SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W') (hc : w.HasCenter R) {e : K}
    (he : pullback W J R = spanIn R {e}) : idealNorm W J w = w.v e := by
  have hJ' : IsCoherentIdeal W' (pullback W J) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hW') hO hJ).1
  rw [← (ChartProperties.valuationPointAxioms k).norm_pull hW hW' hO hJ ⟨R, hR, hc⟩]
  have heR : e ∈ R := isCoherentIdeal_subset hW' hJ' hR (he ▸ mem_spanIn_singleton_self R e)
  obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := pullback W J) hW' hR hc (Set.finite_singleton e)
    (Set.singleton_nonempty e) (Set.singleton_subset_iff.2 heR) he
  rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv

theorem one_mem_top {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) :
    (1 : K) ∈ β ⊤ := by
  obtain ⟨⟨s, -, ⟨A, hAs⟩, hc, hWs⟩, -⟩ := hW
  have hAW : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hAs
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hβ A (hc A hAs) hAW
  rw [hS ⊤ ((ChartProperties.subalgebraSpectrumProperties k).top (hc A hAs).2.1)]
  have : (1 : K) = (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) • f := by
    rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hf0).symm
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hfS)

theorem exists_isRpow_mem_analyticFrameSet_centre {W W' : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hO : LiesOver W' W)
    {R : Subalgebra k K} (hR : R ∈ W') (hRB : (1 : K) ∉ pullback W β R) {w : SeminormPoint k K} (hwt : w.R = ⊤)
    (hc : w.HasCenter R) : ∃ w' ∈ analyticFrameSet W β, ∃ t : ℝ, 0 < t ∧ IsRpow w w' t ∧ w'.HasCenter R := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  have hc0 : w.HasCenter R₀ := centre_of_dominates hc hd
  obtain ⟨-, hspan, T, hTf, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hW) hβ hR₀
  have hTsub : T ⊆ β R₀ := by rw [hT]; exact Submodule.subset_span
  have hTR : T ⊆ R₀ := fun x hx => isCoherentIdeal_subset hW hβ hR₀ (hTsub hx)
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := (ChartProperties.valuationPointAxioms k).norm (J := β) hW hR₀ hc0 hTf ⟨f, hfT⟩ hTR hT
  have h1 : (1 : K) ∉ β R₀ := fun h => hRB (Submodule.subset_span ⟨R₀, hR₀, hd, h⟩)
  have hgnu : ¬ IsUnitIn R₀ g := by
    intro hu; apply h1
    have : (1 : K) = (⟨g⁻¹, hu.2.2⟩ : R₀) • g := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hu.2.1).symm
    rw [← hspan, this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hTsub hgT))
  have hlt : idealNorm W β w < 1 := by rw [hg]; exact (hc0.2 g (hTR hgT)).2.2 hgnu
  have hpos : 0 < idealNorm W β w := lt_of_lt_of_le (pt_v_pos w hwt hf0) (hle f (hTsub hfT))
  have hlog : Real.log (idealNorm W β w) < 0 := Real.log_neg hpos hlt
  have htpos : 0 < -1 / Real.log (idealNorm W β w) := div_pos_of_neg_of_neg (by norm_num) hlog
  obtain ⟨w', hpow, hcen, hnorm⟩ := (ChartProperties.valuationPointAxioms k).pow w _ htpos
  refine ⟨w', ⟨⟨?_, ?_, R₀, hR₀, (hcen R₀).2 hc0⟩, ?_⟩, _, htpos, hpow, (hcen R).2 hc⟩
  · rw [hpow.1, hwt]; exact (ChartProperties.normalVarietyProperties k).top hW
  · rw [hpow.1, hwt]; exact one_mem_top hW hβ
  · rw [hnorm W β hW hβ, Real.rpow_def_of_pos hpos]
    congr 1; have := hlog.ne; field_simp

theorem idealQuotientPresentation_fn_eq_log_generators {W W' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W) {β : IdealSheaf k K}
    {p : IdealQuotientPresentation k K} (hp : p.IsFrameSupported W β) (w : AnalyticFrameLocus W β) {R : Subalgebra k K} (hR : R ∈ W') (hc : w.pt.HasCenter R)
    {e₁ e₂ : K} (h1 : pullback W p.J₁ R = spanIn R {e₁}) (h2 : pullback W p.J₂ R = spanIn R {e₂}) :
    (p.N : ℝ) * p.toFun W β w = - Real.log (w.pt.v e₁) + Real.log (w.pt.v e₂) := by
  have hN : (p.N : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.ne'
  show (p.N : ℝ) * ((- Real.log (idealNorm W p.J₁ w.pt) - - Real.log (idealNorm W p.J₂ w.pt)) / p.N) = _
  rw [inorm_eq_v_generator hW hW' hO hp.1.1 hR hc h1, inorm_eq_v_generator hW hW' hO hp.2.1.1 hR hc h2]
  field_simp; ring

end res

end Foliation.Curves.GlobalStep.Seeing
