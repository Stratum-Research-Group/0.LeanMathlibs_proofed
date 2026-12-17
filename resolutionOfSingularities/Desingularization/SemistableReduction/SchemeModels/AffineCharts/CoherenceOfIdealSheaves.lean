import Desingularization.SemistableReduction.SchemeModels.AffineCharts.LocalGeneratorsOnNormalVarieties
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace AffineCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {f g : K} (hf : f ∈ R) (hg : g ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (f * g)) : _root_.Desingularization.LogRegularModels.IsUnitIn R f := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨-, hfg0, hinv⟩ := h
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
  refine ⟨hf, hf0, ?_⟩
  have heq : f⁻¹ = g * (f * g)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm g f⁻¹, mul_assoc, mul_inv_cancel₀ hg0, mul_one]
  rw [heq]
  exact R.mul_mem hg hinv

theorem le_of_mem_spec (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec C) : C ≤ R := by
  exact ((hB.spec_iff.mp hR).2).1

private theorem exists_pow_mul_mem_of_local_cover (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C : Subalgebra k K} (hC : _root_.Desingularization.LogRegularModels.IsAffineChart C) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec C, ∃ f ∈ C, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec C, _root_.Desingularization.LogRegularModels.IsUnitIn R' f → J R' = _root_.Desingularization.LogRegularModels.spanIn R' T)
    {g t : K} (hg : g ∈ C) (hg0 : g ≠ 0)
    (hgt : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec C, _root_.Desingularization.LogRegularModels.IsUnitIn R g → t ∈ J R) :
    ∃ m : ℕ, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec C, g ^ m * t ∈ J R := by
  classical
  open _root_.Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra in
  obtain ⟨F', hF'F, hF'fin, hcov⟩ := hB.qc hC (T := {f | f ∈ C ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ spec C, IsUnitIn R' f → J R' = spanIn R' T}) (fun f hf => hf.1)
  have hev : ∀ f ∈ F', ∀ᶠ m in Filter.atTop, ∀ R ∈ spec C, IsUnitIn R f → g ^ m * t ∈ J R := by
    intro f hfF'
    obtain ⟨hfC, T, -, -, hT⟩ := hF'F hfF'
    by_cases hf0 : f = 0
    · exact Filter.Eventually.of_forall (fun m R _ hu => (hu.2.1 hf0).elim)
    have hh : g * f ∈ C := C.mul_mem hg hfC
    have hh0 : g * f ≠ 0 := mul_ne_zero hg0 hf0
    have hspec := (hB.away_chart hC hh hh0).2
    have hn : ∃ n, (g * f) ^ n * t ∈ spanIn C T := (hB.span_away (S := T) (x := t) hh hh0).mp (by
      rw [hB.span_local]
      intro R hR
      rw [hspec] at hR
      obtain ⟨hRC, hhu⟩ := hR
      have hCR : C ≤ R := le_of_mem_spec hB hRC
      have hgu : IsUnitIn R g := isUnitIn_left_of_mul (hCR hg) (hCR hfC) hhu
      have hfu : IsUnitIn R f := isUnitIn_left_of_mul (hCR hfC) (hCR hg) (by rwa [mul_comm] at hhu)
      rw [← hT R hRC hfu]
      exact hgt R hRC hgu)
    obtain ⟨n, hn⟩ := hn
    refine Filter.eventually_atTop.mpr ⟨n, fun m hm R hR hfu => ?_⟩
    have hCR : C ≤ R := le_of_mem_spec hB hR
    rw [hT R hR hfu]
    have h1 : (g * f) ^ m * t ∈ spanIn C T := by
      have hsplit : (g * f) ^ m * t = (g * f) ^ (m - n) * ((g * f) ^ n * t) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
      rw [hsplit]
      exact mul_mem_spanIn (C.pow_mem hh _) hn
    have h3 := mul_mem_spanIn (R.pow_mem hfu.2.2 m) (spanIn_mono_left hCR h1)
    have hfm : f ^ m ≠ 0 := pow_ne_zero m hf0
    have heq : (f⁻¹) ^ m * ((g * f) ^ m * t) = g ^ m * t := by
      rw [mul_pow, inv_pow, ← mul_assoc, ← mul_assoc, mul_comm (f ^ m)⁻¹ (g ^ m), mul_assoc (g ^ m),
        inv_mul_cancel₀ hfm, mul_one]
    rwa [heq] at h3
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finite hF'fin).mpr hev)
  refine ⟨m, fun R hR => ?_⟩
  obtain ⟨f, hfC, hfu, T, hTfin, hTC, hT⟩ := hloc R hR
  obtain ⟨f', hf'F', hf'u⟩ := hcov R hR ⟨f, ⟨hfC, T, hTfin, hTC, hT⟩, hfu⟩
  exact hm m le_rfl f' hf'F' R hR hf'u

theorem exists_finite_generators_of_local (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C : Subalgebra k K} (hC : Desingularization.LogRegularModels.IsAffineChart C) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec C, ∃ f ∈ C, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec C, _root_.Desingularization.LogRegularModels.IsUnitIn R' f → J R' = _root_.Desingularization.LogRegularModels.spanIn R' T) :
    ∃ T0 : Set K, T0.Finite ∧ T0 ⊆ C ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec C, J R = _root_.Desingularization.LogRegularModels.spanIn R T0 := by
  classical
  open _root_.Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra in
  obtain ⟨hCn, -⟩ := hB.chart hC
  obtain ⟨T0, hT0I, hT0fin, hspan⟩ := hB.fin_span (A := C)
    (S := {x | x ∈ C ∧ ∀ R ∈ spec C, x ∈ J R}) hCn (fun x hx => hx.1)
  refine ⟨T0, hT0fin, fun x hx => (hT0I hx).1, fun R hR => ?_⟩
  obtain ⟨f, hfC, hfu, T, -, hTC, hT⟩ := hloc R hR
  have hCR : C ≤ R := le_of_mem_spec hB hR
  rw [hT R hR hfu]
  apply Set.Subset.antisymm (spanIn_subset_spanIn ?_) (spanIn_subset_spanIn ?_)
  · intro t htT
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_local_cover hB hC J hloc hfC hfu.2.1
      (fun R' hR' hu => by rw [hT R' hR' hu]; exact mem_spanIn_of_mem htT)
    have h1 : f ^ m * t ∈ spanIn C T0 := by
      rw [hspan]
      exact mem_spanIn_of_mem ⟨C.mul_mem (C.pow_mem hfC m) (hTC htT), hm⟩
    have h2 := mul_mem_spanIn (R.pow_mem hfu.2.2 m) (spanIn_mono_left hCR h1)
    rwa [← eq_inv_pow_mul_pow_mul hfu.2.1] at h2
  · intro x hx
    rw [← hT R hR hfu]
    exact (hT0I hx).2 R hR
end AffineCharts

theorem idealOfIdealSheafCoherent (k : Type u) [Field k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k := by
  intro K _ _ S _ M I hI hW A hA hAW
  obtain ⟨T0, hfin, hsub, hJ⟩ := AffineCharts.exists_finite_generators_of_local hB hA (M.idealOfIdealSheaf I)
    (fun R hR => AffineCharts.exists_local_generators M hB hW I hA hAW R hR)
  refine ⟨T0, hfin, hsub, ?_, hJ⟩
  by_contra hne
  push Not at hne
  have htop : (⊤ : Subalgebra k K) ∈ _root_.Desingularization.LogRegularModels.spec A := hB.top hA.2.1
  obtain ⟨y, hy⟩ := hAW htop
  obtain ⟨V, hyV, -⟩ := AffineCharts.exists_affineOpen_mem_le (U := (⊤ : S.Opens)) (x := y) trivial
  have hη := AffineCharts.genericPoint_mem hyV
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (AffineCharts.ideal_ne_bot_of_genericPoint_mem I hI V hη)
  have hmem : AffineCharts.sectionsToField M V hη a ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra y) := by
    rw [AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image M I V y hyV]
    exact AffineCharts.mem_spanIn_of_mem ⟨a, haI, rfl⟩
  rw [hy, hJ ⊤ htop] at hmem
  have hbot : Submodule.span (↥(⊤ : Subalgebra k K)) T0 = ⊥ := Submodule.span_eq_bot.mpr hne
  have h0 : AffineCharts.sectionsToField M V hη a = 0 := by
    unfold _root_.Desingularization.LogRegularModels.spanIn at hmem
    rw [hbot] at hmem
    exact (Submodule.mem_bot _).mp hmem
  apply ha0
  have h0' : M.φ ((S.presheaf.germ (V : S.Opens) (genericPoint S) hη).hom a) = M.φ 0 := by
    rw [map_zero]; exact h0
  exact germ_injective_of_isIntegral S (genericPoint S) hη (by rw [map_zero]; exact M.bij.1 h0')
end Desingularization.SemistableReduction.SchemeModels
