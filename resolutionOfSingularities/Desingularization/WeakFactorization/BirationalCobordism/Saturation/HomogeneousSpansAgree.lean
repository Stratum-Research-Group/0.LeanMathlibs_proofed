import Desingularization.WeakFactorization.BirationalCobordism.Saturation.SectionsAway
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.BirationalCobordism.Saturation Desingularization.WeakFactorization.BirationalCobordism.Saturation
universe u

variable (k : Type u) [Field k]

theorem mem_span_homogeneous_of_mem_two_charts {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {d e : ℕ} (hd : 0 < d)
    {A A' : Subalgebra k L} (hA : A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    (hA' : A' ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    {R : Subalgebra k L} (hRA : R ∈ _root_.Desingularization.LogRegularModels.spec A) (hRA' : R ∈ _root_.Desingularization.LogRegularModels.spec A') {m : ℤ} {x : L} (hxA : x ∈ A)
    (hxm : x ∈ F.homogeneousPart m) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ A' ∧ f ∈ F.homogeneousPart m} := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R :=
    (hB.spec_iff.mp hRA).1
  have hA'R : A' ≤ R := (hB.spec_iff.mp hRA').2.1
  obtain ⟨V, hV, hVY, h, hP, rfl⟩ := hA
  obtain ⟨V', hV', hV'Y, h', hP', rfl⟩ := hA'
  obtain ⟨-, -, hAspec⟩ := hD hH V hV hVY d e hd h hP
  obtain ⟨hA'c, -, hA'spec⟩ := hD hH V' hV' hV'Y d e hd h' hP'
  rw [hAspec] at hRA
  rw [hA'spec] at hRA'
  obtain ⟨-, ⟨R0, hR0, hlo⟩, hgen⟩ := hRA
  obtain ⟨-, ⟨R0', hR0', hlo'⟩, hgen'⟩ := hRA'
  
  have hS := isLocal_comap hB F.embedding hRloc
  obtain ⟨O, hOval, hOdom⟩ := hB.val_ex hS
  have hdom : ∀ {R1 : Subalgebra k K}, LiesOver F.embedding R R1 →
      _root_.Desingularization.LogRegularModels.Dominates O R1 := by
    intro R1 hR1
    have h1 := (liesOver_iff_dominates_comap F.embedding).mp hR1
    exact ⟨h1.1.trans hOdom.1, h1.2.trans hOdom.2⟩
  have hR0eq : R0 = R0' :=
    hH.is_variety.2 R0 (hVY hR0) R0' (hV'Y hR0') O (fun y => hOval y) (hdom hlo) (hdom hlo')
  subst hR0eq
  obtain ⟨f, hfV, g, hgV', hfu, hgu, hfg⟩ := hB.refine hV hV' hR0 hR0'
  have hf0 : f ≠ 0 := hfu.2.1
  have hg0 : g ≠ 0 := hgu.2.1
  
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  obtain ⟨H, hH0, hHeq, hHsec, heb⟩ := exists_section_of_isProductOfSections hP
  obtain ⟨H', hH'0, hH'eq, -, -⟩ := exists_section_of_isProductOfSections hP'
  have hh0 : h ≠ 0 := by
    rw [hHeq]; exact mul_ne_zero ((map_ne_zero F.embedding).mpr hH0) (pow_ne_zero _ hz0)
  have hh'0 : h' ≠ 0 := by
    rw [hH'eq]; exact mul_ne_zero ((map_ne_zero F.embedding).mpr hH'0) (pow_ne_zero _ hz0)
  have hspan := hgen.symm.trans hgen'
  have hh'h : h' / h ∈ R := by
    have hmem : h' ∈ _root_.Desingularization.LogRegularModels.spanIn R {h'} :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [← hspan] at hmem
    obtain ⟨r, hr, hre⟩ := mem_span_singleton_iff.mp hmem
    rw [hre, mul_div_assoc, div_self hh0, mul_one]; exact hr
  have hhh' : h / h' ∈ R := by
    have hmem : h ∈ _root_.Desingularization.LogRegularModels.spanIn R {h} :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hspan] at hmem
    obtain ⟨r, hr, hre⟩ := mem_span_singleton_iff.mp hmem
    rw [hre, mul_div_assoc, div_self hh'0, mul_one]; exact hr
  
  have hgR : _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding g) :=
    isUnitIn_of_le (show _root_.Desingularization.LogRegularModels.Dominates R (R0.map F.embedding) from hlo').1
      (isUnitIn_map F.embedding hgu)
  have hig0 : F.embedding g ≠ 0 := (map_ne_zero F.embedding).mpr hg0
  
  have hspecW : ∀ R1 ∈ _root_.Desingularization.LogRegularModels.spec
      (Desingularization.SemistableReduction.BirationalAlgebra.away V f),
      R1 ∈ _root_.Desingularization.LogRegularModels.spec V := by
    intro R1 hR1
    rw [(hB.away_chart hV hfV hf0).2] at hR1
    exact hR1.1
  have transfer : ∀ e', e' ≤ (a₀ + b₀ + 1) * d → ∀ γ ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V
      (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e'),
      ∃ N : ℕ, g ^ N * γ ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V'
        (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e') := by
    intro e' he' γ hγ
    have hcoh := ((weightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D) hH d e' hd he').1
    refine exists_pow_mul_mem_sections_of_away k hcoh hV' hV'Y hgV' hg0 ?_
    rw [← hfg]
    exact ⟨le_away k V f hγ.1, fun R1 hR1 => hγ.2 R1 (hspecW R1 hR1)⟩
  have hVaway : ∀ v ∈ V, ∃ M : ℕ, g ^ M * v ∈ V' := by
    intro v hv
    have hv' : v ∈ Desingularization.SemistableReduction.BirationalAlgebra.away V' g := by
      rw [← hfg]; exact le_away k V f hv
    exact (hB.mem_away hgV' hg0).mp hv'
  
  obtain ⟨N, hNsec⟩ := transfer e heb H hHsec
  set A' := chartAlgebra F.embedding F.gradingElement V' (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h' with hA'def
  have hsA' : (F.embedding (g ^ N * H) * F.gradingElement ^ e) / h' ∈ A' :=
    homogeneous_div_mem_chartAlgebra heb hNsec
  have higA' : F.embedding g ∈ A' := map_mem_chartAlgebra hgV'
  set w := F.embedding g * ((F.embedding (g ^ N * H) * F.gradingElement ^ e) / h') with hwdef
  have hwA' : w ∈ A' := mul_mem higA' hsA'
  have hweq : w = F.embedding g ^ (N + 1) * (h / h') := by
    rw [hwdef, hHeq, map_mul, map_pow]; ring
  have hw0 : w ≠ 0 := by
    rw [hweq]; exact mul_ne_zero (pow_ne_zero _ hig0) (div_ne_zero hh0 hh'0)
  have hwinv : w⁻¹ ∈ R := by
    have : w⁻¹ = (F.embedding g)⁻¹ ^ (N + 1) * (h' / h) := by
      rw [hweq, mul_inv, inv_pow, inv_div]
    rw [this]; exact mul_mem (pow_mem hgR.2.2 _) hh'h
  have hwdeg : w = F.embedding (g ^ (N + 1) * H / H') := by
    rw [hweq, hHeq, hH'eq, map_div₀, map_mul, map_pow]
    field_simp
  
  set C := Desingularization.SemistableReduction.BirationalAlgebra.away A' w with hCdef
  have hCc := (hB.away_chart hA'c hwA' hw0).1
  have hA'C : A' ≤ C := le_away k A' w
  have hwC : w⁻¹ ∈ C := Algebra.subset_adjoin (Or.inr rfl)
  have hgC : (F.embedding g)⁻¹ ∈ C := by
    have : (F.embedding g)⁻¹ = ((F.embedding (g ^ N * H) * F.gradingElement ^ e) / h') * w⁻¹ := by
      have hs0 : (F.embedding (g ^ N * H) * F.gradingElement ^ e) / h' ≠ 0 := by
        intro h0; apply hw0; rw [hwdef, h0, mul_zero]
      rw [hwdef, mul_inv, ← mul_assoc, mul_comm _ (F.embedding g)⁻¹, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [this]; exact mul_mem (hA'C hsA') hwC
  have hhC : h' / h ∈ C := by
    have : h' / h = F.embedding g ^ (N + 1) * w⁻¹ := by
      rw [hweq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hig0), one_mul, inv_div]
    rw [this]; exact mul_mem (pow_mem (hA'C higA') _) hwC
  have hA0C : Algebra.adjoin k ((V.map F.embedding : Set L) ∪ (fun f => f / h) ''
      homogeneousSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d) ≤ C := by
    apply Algebra.adjoin_le
    rintro y (hy | ⟨φ, hφ, rfl⟩)
    · obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨M, hM⟩ := hVaway v hv
      have : F.embedding v = F.embedding (g ^ M * v) * ((F.embedding g)⁻¹) ^ M := by
        rw [map_mul, map_pow, mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hig0, one_pow, one_mul]
      have hmem := mul_mem (hA'C (map_mem_chartAlgebra hM)) (pow_mem hgC M)
      rw [← this] at hmem
      exact hmem
    · obtain ⟨e', he', γ, hγ, rfl⟩ := hφ
      obtain ⟨M, hM⟩ := transfer e' he' γ hγ
      have hmem : (F.embedding (g ^ M * γ) * F.gradingElement ^ e') / h' ∈ A' :=
        homogeneous_div_mem_chartAlgebra he' hM
      have : F.embedding γ * F.gradingElement ^ e' / h =
          ((F.embedding (g ^ M * γ) * F.gradingElement ^ e') / h') * ((F.embedding g)⁻¹) ^ M * (h' / h) := by
        have hgM : F.embedding g ^ M ≠ 0 := pow_ne_zero _ hig0
        rw [map_mul, map_pow, inv_pow]
        field_simp
      show F.embedding γ * F.gradingElement ^ e' / h ∈ C
      rw [this]
      exact mul_mem (mul_mem (hA'C hmem) (pow_mem hgC _)) hhC
  have hAC : chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h ≤ C := by
    unfold chartAlgebra _root_.Desingularization.LogRegularModels.normalization
    apply Algebra.adjoin_le
    intro y hy
    apply hCc.2.2
    exact hB.normal_val.mpr (fun O' hO' hCO' => hB.normal_val.mp hy O' hO' (hA0C.trans hCO'))
  obtain ⟨M, hM⟩ := (hB.mem_away hwA' hw0).mp (hAC hxA)
  
  have hhom : w ^ M * x ∈ F.homogeneousPart m := by
    obtain ⟨c, hc⟩ := (F.mem_grading_iff m x).mp hxm
    refine (F.mem_grading_iff m _).mpr ⟨(g ^ (N + 1) * H / H') ^ M * c, ?_⟩
    rw [hc, hwdeg, map_mul, map_pow, mul_assoc]
  have hkey : x = (w⁻¹) ^ M * (w ^ M * x) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, one_mul]
  rw [hkey]
  exact Submodule.smul_mem _ (⟨(w⁻¹) ^ M, pow_mem hwinv _⟩ : R) (Submodule.subset_span ⟨hM, hhom⟩)

theorem homogeneousSpansAgree {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D := by
  intro hH d e hd A hA A' hA' R hRA hRA' m
  apply Set.Subset.antisymm
  · apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro x ⟨hxA, hxm⟩
    exact mem_span_homogeneous_of_mem_two_charts k F Y I a₀ b₀ J0 Jinf D hD hH hd hA hA' hRA hRA' hxA hxm
  · apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro x ⟨hxA, hxm⟩
    exact mem_span_homogeneous_of_mem_two_charts k F Y I a₀ b₀ J0 Jinf D hD hH hd hA' hA hRA' hRA hxA hxm

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
