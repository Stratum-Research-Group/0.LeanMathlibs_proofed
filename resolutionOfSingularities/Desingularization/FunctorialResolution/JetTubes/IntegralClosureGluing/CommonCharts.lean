import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_finset_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (b : ι → K) (h : ∀ t ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (b t)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ t ∈ s, b t) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty]
    show (1 : K) ∈ R ∧ (1 : K) ≠ 0 ∧ (1 : K)⁻¹ ∈ R
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  · intro a s ha ih h
    rw [Finset.prod_insert ha]
    obtain ⟨h1, h2, h3⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨h4, h5, h6⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    show b a * ∏ t ∈ s, b t ∈ R ∧ b a * ∏ t ∈ s, b t ≠ 0 ∧ (b a * ∏ t ∈ s, b t)⁻¹ ∈ R
    exact ⟨R.mul_mem h1 h4, mul_ne_zero h2 h5, by rw [mul_inv]; exact R.mul_mem h3 h6⟩

theorem exists_common_chart (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C1 C2 R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.IsAffineChart C1) (h2 : Desingularization.LogRegularModels.IsAffineChart C2)
    (hR1 : R ∈ _root_.Desingularization.LogRegularModels.spec C1) (hR2 : R ∈ _root_.Desingularization.LogRegularModels.spec C2) :
    ∃ P : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart P ∧ C1 ≤ P ∧ C2 ≤ P ∧ P ≤ R := by
  obtain ⟨f, hf, g, hg, hfR, hgR, he⟩ := hB.refine h1 h2 hR1 hR2
  have hf0 : f ≠ 0 := by obtain ⟨_, h0, _⟩ := hfR; exact h0
  have hg0 : g ≠ 0 := by obtain ⟨_, h0, _⟩ := hgR; exact h0
  obtain ⟨hP, hspec⟩ := hB.away_chart h1 hf hf0
  refine ⟨away C1 f, hP, ?_, ?_, ?_⟩
  · intro x hx
    exact (hB.mem_away hf hf0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  · rw [he]
    intro x hx
    exact (hB.mem_away hg hg0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  · have hRP : R ∈ _root_.Desingularization.LogRegularModels.spec (away C1 f) := by
      rw [hspec]
      exact (⟨hR1, hfR⟩ : R ∈ _root_.Desingularization.LogRegularModels.spec C1 ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R f)
    obtain ⟨p, -, rfl⟩ := hRP
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)

theorem integralClosure_span_subset_of_common_chart (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C1 C2 R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.IsAffineChart C1) (h2 : Desingularization.LogRegularModels.IsAffineChart C2)
    (hR1 : R ∈ _root_.Desingularization.LogRegularModels.spec C1) (hR2 : R ∈ _root_.Desingularization.LogRegularModels.spec C2) {X1 X2 : Set K}
    (hicl : _root_.Desingularization.LogRegularModels.integralClosureIdeal C2 X2 ⊆ _root_.Desingularization.LogRegularModels.spanIn C2 X2)
    (hval : ∀ P : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart P → C1 ≤ P → C2 ≤ P → P ≤ R → X1 ⊆ _root_.Desingularization.LogRegularModels.integralClosureIdeal P X2) :
    _root_.Desingularization.LogRegularModels.spanIn R X1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R X2 := by
  obtain ⟨f, hf, g, hg, hfR, hgR, he⟩ := hB.refine h1 h2 hR1 hR2
  have hf0 : f ≠ 0 := by obtain ⟨_, h0, _⟩ := hfR; exact h0
  have hg0 : g ≠ 0 := by obtain ⟨_, h0, _⟩ := hgR; exact h0
  obtain ⟨hP, hspec⟩ := hB.away_chart h1 hf hf0
  have hC1 : C1 ≤ away C1 f := fun x hx => (hB.mem_away hf hf0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  have hC2 : C2 ≤ away C1 f := by
    rw [he]
    exact fun x hx => (hB.mem_away hg hg0).2 ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  have hPR : away C1 f ≤ R := by
    have hRP : R ∈ _root_.Desingularization.LogRegularModels.spec (away C1 f) := by
      rw [hspec]
      exact (⟨hR1, hfR⟩ : R ∈ _root_.Desingularization.LogRegularModels.spec C1 ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R f)
    obtain ⟨p, -, hp⟩ := hRP
    rw [hp]
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hX := hval _ hP hC1 hC2 hPR
  rw [he] at hX
  have hloc := (hB.spec_iff.mp hR2).2
  have mono : ∀ (j : ℕ) (y : K) (m m' : ℕ), m ≤ m' → g ^ m * y ∈ (Submodule.span C2 X2) ^ j →
      g ^ m' * y ∈ (Submodule.span C2 X2) ^ j := by
    intro j y m m' hmm hy
    have hgm : g ^ (m' - m) ∈ C2 := C2.pow_mem hg _
    have : g ^ m' * y = (⟨g ^ (m' - m), hgm⟩ : C2) • (g ^ m * y) := by
      rw [Subalgebra.smul_def]
      show g ^ m' * y = g ^ (m' - m) * (g ^ m * y)
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmm]
    rw [this]
    exact Submodule.smul_mem _ _ hy
  have key : ∀ (j : ℕ) (y : K), y ∈ (Submodule.span (away C2 g) X2) ^ j →
      ∃ m : ℕ, g ^ m * y ∈ (Submodule.span C2 X2) ^ j := by
    intro j
    induction j with
    | zero =>
      intro y hy
      rw [pow_zero, Submodule.mem_one] at hy
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨m, hm⟩ := (hB.mem_away hg hg0).1 a.2
      refine ⟨m, ?_⟩
      rw [pow_zero, Submodule.mem_one]
      exact ⟨⟨_, hm⟩, rfl⟩
    | succ j ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        obtain ⟨m1, hm1⟩ := ih a ha
        obtain ⟨m2, hm2⟩ := (hB.span_away hg hg0).1 hb
        refine ⟨m1 + m2, ?_⟩
        rw [pow_succ]
        have : g ^ (m1 + m2) * (a * b) = (g ^ m1 * a) * (g ^ m2 * b) := by ring
        rw [this]
        exact Submodule.mul_mem_mul hm1 hm2
      · rintro u v ⟨m1, hm1⟩ ⟨m2, hm2⟩
        refine ⟨m1 + m2, ?_⟩
        rw [mul_add]
        exact add_mem (mono _ u m1 (m1 + m2) (Nat.le_add_right m1 m2) hm1)
          (mono _ v m2 (m1 + m2) (Nat.le_add_left m2 m1) hm2)
  have hXR : X1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R X2 := by
    intro x hx
    obtain ⟨n, c, hn, hc, hxe⟩ := hX hx
    choose m hm using fun i => key i (c i) (hc i)
    have hmN : ∀ i ∈ Finset.range (n + 1), m i ≤ ∑ l ∈ Finset.range (n + 1), m l :=
      fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    set N := ∑ l ∈ Finset.range (n + 1), m l
    have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (g ^ N) := by
      obtain ⟨a1, a2, a3⟩ := hgR
      show g ^ N ∈ R ∧ g ^ N ≠ 0 ∧ (g ^ N)⁻¹ ∈ R
      exact ⟨R.pow_mem a1 N, pow_ne_zero N a2, by rw [← inv_pow]; exact R.pow_mem a3 N⟩
    have hint : g ^ N * x ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal C2 X2 := by
      show ∃ (n : ℕ) (c : ℕ → K), 0 < n ∧ (∀ i : ℕ, c i ∈ Submodule.span C2 X2 ^ i) ∧
        (g ^ N * x) ^ n + ∑ i ∈ Finset.range n, c (n - i) * (g ^ N * x) ^ i = 0
      refine ⟨n, fun i => if 0 < i ∧ i ≤ n then g ^ (N * i) * c i else 0, hn, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with hi
        · exact mono i (c i) (m i) (N * i)
            (le_trans (hmN i (Finset.mem_range.2 (Nat.lt_succ_of_le hi.2)))
              (Nat.le_mul_of_pos_right N hi.1)) (hm i)
        · exact zero_mem _
      · have hsum : ∀ i ∈ Finset.range n,
            (if 0 < n - i ∧ n - i ≤ n then g ^ (N * (n - i)) * c (n - i) else 0) * (g ^ N * x) ^ i =
              g ^ (N * n) * (c (n - i) * x ^ i) := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          rw [if_pos ⟨Nat.sub_pos_of_lt hi', Nat.sub_le n i⟩, mul_pow, ← pow_mul]
          have hgp : g ^ (N * n) = g ^ (N * (n - i)) * g ^ (N * i) := by
            rw [← pow_add, ← mul_add, Nat.sub_add_cancel hi'.le]
          rw [hgp]
          ring
        dsimp only
        rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, mul_pow, ← pow_mul, ← mul_add, hxe, mul_zero]
    exact (hB.span_loc hloc).2 ⟨g ^ N, C2.pow_mem hg N, hunit, hicl hint⟩
  intro y hy
  exact Submodule.span_le.mpr hXR hy

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (C : Subalgebra k K)

theorem span_image_eq_map (J : Ideal C) :
    Submodule.span C (Subtype.val '' (J : Set C)) = Submodule.map (Algebra.ofId C K).toLinearMap J := by
  conv_rhs => rw [← Submodule.span_eq J]
  rw [Submodule.map_span]
  rfl

theorem span_image_pow_eq_map (J : Ideal C) (i : ℕ) :
    (Submodule.span C (Subtype.val '' (J : Set C)) ^ i : Submodule C K) =
      Submodule.map (Algebra.ofId C K).toLinearMap ((J : Submodule C C) ^ i) := by
  rw [span_image_eq_map, ← Submodule.map_pow]

theorem mem_span_image_pow_iff {J : Ideal C} {i : ℕ} {c : K} :
    c ∈ (Submodule.span C (Subtype.val '' (J : Set C)) ^ i : Submodule C K) ↔ ∃ c' ∈ J ^ i, (c' : K) = c := by
  rw [span_image_pow_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', hc', rfl⟩
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', hc', rfl⟩

theorem mem_integralClosure_image_iff (J : Ideal C) (x : C) :
    (x : K) ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal C (Subtype.val '' (J : Set C)) ↔ x ∈ Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J := by
  constructor
  · rintro ⟨n, c, hn, hc, he⟩
    have hc' : ∀ i, ∃ c' ∈ J ^ i, (c' : K) = c i := fun i => (mem_span_image_pow_iff C).mp (hc i)
    choose c' hc'J hcc using hc'
    show ∃ (n : ℕ) (c : ℕ → C), 0 < n ∧ (∀ i : ℕ, c i ∈ J ^ i) ∧ x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i = 0
    refine ⟨n, c', hn, hc'J, ?_⟩
    apply Subtype.val_injective
    push_cast [hcc]
    exact he
  · rintro ⟨n, c, hn, hc, he⟩
    show ∃ (n : ℕ) (c' : ℕ → K), 0 < n ∧ (∀ i : ℕ, c' i ∈ Submodule.span C (Subtype.val '' (J : Set C)) ^ i) ∧
      (x : K) ^ n + ∑ i ∈ Finset.range n, c' (n - i) * (x : K) ^ i = 0
    refine ⟨n, fun i => (c i : K), hn, fun i => (mem_span_image_pow_iff C).mpr ⟨c i, hc i, rfl⟩, ?_⟩
    have h2 := congrArg Subtype.val he
    push_cast at h2
    exact h2

theorem image_map_eq_spanIn {A : Type*} [CommRing A] (ψ : A →+* C) (J : Ideal A) :
    Subtype.val '' ((J.map ψ : Ideal C) : Set C) = _root_.Desingularization.LogRegularModels.spanIn C ((fun a => (ψ a : K)) '' (J : Set A)) := by
  have hcoe : (Subtype.val '' ((J.map ψ : Ideal C) : Set C)) =
      ((Submodule.map (Algebra.ofId C K).toLinearMap (J.map ψ : Ideal C)) : Set K) := by
    rw [Submodule.map_coe]
    rfl
  rw [hcoe, Ideal.map, Ideal.span, Submodule.map_span, Set.image_image]
  rfl

end

theorem mem_integralClosureIdeal_symm {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (I : Ideal A) {x : B}
    (hx : x ∈ Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (I.map (e : A →+* B))) : e.symm x ∈ Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal I := by
  obtain ⟨n, c, hn, hc, he⟩ := hx
  show ∃ (n : ℕ) (c' : ℕ → A), 0 < n ∧ (∀ i : ℕ, c' i ∈ I ^ i) ∧ e.symm x ^ n + ∑ i ∈ Finset.range n, c' (n - i) * e.symm x ^ i = 0
  refine ⟨n, fun i => e.symm (c i), hn, fun i => ?_, ?_⟩
  · have h := hc i
    rw [← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap] at h
    exact h
  · have h2 := congrArg e.symm he
    simpa [map_add, map_sum, map_mul, map_pow] using h2

theorem mem_integralClosureIdeal_map {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (I : Ideal A) {x : A}
    (hx : x ∈ Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal I) : e x ∈ Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (I.map e) := by
  obtain ⟨n, c, hn, hc, he⟩ := hx
  show ∃ (n : ℕ) (c' : ℕ → B), 0 < n ∧ (∀ i : ℕ, c' i ∈ I.map e ^ i) ∧ e x ^ n + ∑ i ∈ Finset.range n, c' (n - i) * e x ^ i = 0
  refine ⟨n, fun i => e (c i), hn, fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem e (hc i)
  · have h2 := congrArg e he
    simpa [map_add, map_sum, map_mul, map_pow] using h2

end Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing
