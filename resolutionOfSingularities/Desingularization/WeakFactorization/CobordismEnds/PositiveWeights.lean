import Desingularization.WeakFactorization.CobordismEnds.ZeroWeightCharts
import Desingularization.WeakFactorization.BirationalCobordism.SideSliceCriterion
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime)
    {x : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a ∈ A, ∃ b : A, b ∉ p ∧ x * b = a := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨x, hx, 1, h1, by simp⟩
    · refine ⟨1, A.one_mem, b, hb, ?_⟩
      have hb0 : (b : L) ≠ 0 := by
        intro h
        apply hb
        have : b = 0 := Subtype.ext h
        rw [this]
        exact p.zero_mem
      exact inv_mul_cancel₀ hb0
  | algebraMap r => exact ⟨algebraMap k L r, A.algebraMap_mem r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hxb⟩ := hx
    obtain ⟨a', ha', b', hb', hyb⟩ := hy
    refine ⟨a * b' + a' * b, A.add_mem (A.mul_mem ha b'.2) (A.mul_mem ha' b.2), b * b',
      fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    linear_combination (b' : L) * hxb + (b : L) * hyb
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hxb⟩ := hx
    obtain ⟨a', ha', b', hb', hyb⟩ := hy
    refine ⟨a * a', A.mul_mem ha ha', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    linear_combination (y * b') * hxb + a * hyb

private theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k L} {p : Ideal A} (x : A) (hx : x ∉ p) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) (x : L) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn _root_.Desingularization.LogRegularModels.localizationAt
  refine ⟨Algebra.subset_adjoin (Or.inl x.2), ?_, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩
  intro h
  apply hx
  have : x = 0 := Subtype.ext h
  rw [this]
  exact p.zero_mem

private theorem exists_homogeneous_unit_of_degree_one_unit (F : GradedExtension k K L) {A : Subalgebra k L}
    (hA : F.grading.IsInvariant A) {p : Ideal A} (hp : p.IsPrime) {w : L}
    (hw : _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) w)
    (hwd : w ∈ F.grading.pc (fun _ => 1)) :
    ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) f ∧
      ∃ m : ℤ, m ≠ 0 ∧ f ∈ F.grading.pc (fun _ => m) := by
  set G := F.grading with hGdef
  classical
  obtain ⟨hwR, hw0, hwinvR⟩ := hw
  obtain ⟨α, hα, β, hβ, hwβ⟩ := exists_mul_eq_of_mem_localizationAt hp hwR
  obtain ⟨a', ha', b', hb', hwinv⟩ := exists_mul_eq_of_mem_localizationAt hp hwinvR
  obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hA β.2)
  obtain ⟨g, hg, hgsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hA hα)
  have hex : ∃ l0, ∃ h : f l0 ∈ A, (⟨f l0, h⟩ : A) ∉ p := by
    by_contra hcon
    push Not at hcon
    apply hβ
    have hβeq : β = ∑ l ∈ f.support, (⟨f l, (hf l).2⟩ : A) := by
      apply Subtype.ext
      rw [← hfsum]
      simp [Finsupp.sum]
    rw [hβeq]
    exact Ideal.sum_mem _ (fun l _ => hcon l _)
  obtain ⟨l0, hl0A, hl0p⟩ := hex
  let e : Fin 1 → ℤ := fun _ => 1
  let f' := Finsupp.equivMapDomain (Equiv.addRight e) f
  have hf'apply : ∀ l, f' l = f (l - e) := fun l => by
    simp [f', Finsupp.equivMapDomain_apply, sub_eq_add_neg]
  have hf'sum : f'.sum (fun _ x => x) = β := by
    rw [Finsupp.sum_equivMapDomain]
    exact hfsum
  have h1 : ∑ l ∈ g.support ∪ f'.support, g l = α := by
    rw [← hgsum, Finsupp.sum_of_support_subset g Finset.subset_union_left _ (fun _ _ => rfl)]
  have h2 : ∑ l ∈ g.support ∪ f'.support, w * f' l = α := by
    have hs : ∑ i ∈ g.support ∪ f'.support, f' i = f'.sum (fun _ x => x) :=
      (Finsupp.sum_of_support_subset f' Finset.subset_union_right (fun _ x => x) (fun _ _ => rfl)).symm
    rw [← Finset.mul_sum, hs, hf'sum]
    exact hwβ
  have hcomp := (iSupIndep_iff_finsetSum_eq_imp_eq G.pc).mp G.indep (g.support ∪ f'.support) g
    (fun l => w * f' l) (fun l _ => ⟨(hg l).1, by
      have hm := G.mul e (l - e) w (f (l - e)) hwd (hf (l - e)).1
      rw [add_sub_cancel] at hm
      rw [hf'apply]
      exact hm⟩) (h1.trans h2.symm)
  have hfl0 : f l0 ≠ 0 := by
    intro h
    apply hl0p
    have : (⟨f l0, hl0A⟩ : A) = 0 := Subtype.ext h
    rw [this]
    exact p.zero_mem
  have hf'l1 : f' (l0 + e) = f l0 := by rw [hf'apply, add_sub_cancel_right]
  have hmem : l0 + e ∈ g.support ∪ f'.support :=
    Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rw [hf'l1]; exact hfl0))
  have hgl1 : g (l0 + e) = w * f l0 := by rw [hcomp _ hmem, hf'l1]
  have hgA : g (l0 + e) ∈ A := (hg (l0 + e)).2
  have hgp : (⟨g (l0 + e), hgA⟩ : A) ∉ p := by
    intro hgin
    have hprod : (⟨f l0, hl0A⟩ : A) * b' = ⟨a', ha'⟩ * ⟨g (l0 + e), hgA⟩ := by
      apply Subtype.ext
      push_cast
      rw [hgl1, ← hwinv]
      field_simp
    have : (⟨f l0, hl0A⟩ : A) * b' ∈ p := by
      rw [hprod]
      exact p.mul_mem_left _ hgin
    exact (hp.mem_or_mem this).elim hl0p hb'
  have hfun : ∀ l : Fin 1 → ℤ, l = fun _ => l 0 := fun l => funext fun i => by
    rw [Fin.fin_one_eq_zero i]
  by_cases hl0 : l0 0 = 0
  · refine ⟨g (l0 + e), hgA, isUnitIn_localizationAt_of_not_mem _ hgp, 1, one_ne_zero, ?_⟩
    have hdeg : l0 + e = fun _ => 1 := by
      rw [hfun (l0 + e)]
      simp [e, hl0]
    rw [← hdeg]
    exact (hg (l0 + e)).1
  · refine ⟨f l0, hl0A, isUnitIn_localizationAt_of_not_mem _ hl0p, l0 0, hl0, ?_⟩
    rw [← hfun l0]
    exact (hf l0).1

theorem exists_positive_weight_of_zero_weight (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (hEP : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k L}
    (hRB : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
    (h0 : 0 ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R) {RY : Subalgebra k K} (hRY : RY ∈ Y)
    (hoR : LiesOver F.embedding R RY) {t : K} (hut : _root_.Desingularization.LogRegularModels.IsUnitIn R (F.gradingElement / F.embedding t)) (hft : ∀ f ∈ I RY, F.embedding f / F.embedding t ∈ R) :
    ∃ b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R, 1 ≤ b := by
  classical
  obtain ⟨-, R0, hR0Y, hoR0, g0, hg0E, hg00, hext⟩ := h0
  have hv := hH.is_variety
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hv
  obtain ⟨⟨S, -, -, hSchart, hYS⟩, -⟩ := hv
  have hR0Y' := hR0Y
  rw [hYS] at hR0Y'
  simp only [Set.mem_iUnion] at hR0Y'
  obtain ⟨V, hVS, hR0V⟩ := hR0Y'
  have hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y := by
    rw [hYS]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hVS
  obtain ⟨c, -, hcunit, hcg⟩ := exists_unit_mul_mem_sections hH (hSchart V hVS) hVY hR0V hg0E
  obtain ⟨hcR0, hc0, hcinv⟩ := hcunit
  have hprod : IsProductOfSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1))
      (a₀ + b₀ + 1) 1 0 (F.embedding (c * g0)) :=
    ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, fun _ => c * g0, fun _ => hcg,
      fun _ => mul_ne_zero hc0 hg00, by simp⟩
  obtain ⟨-, hAinv, hAspec⟩ := hD hH V (hSchart V hVS) hVY 1 0 one_pos _ hprod
  have hA : chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) 1
      (F.embedding (c * g0)) ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1))
        (a₀ + b₀ + 1) 1 0 :=
    ⟨V, hSchart V hVS, hVY, _, hprod, rfl⟩
  have hoR0' := hoR0
  unfold LiesOver _root_.Desingularization.LogRegularModels.Dominates at hoR0'
  obtain ⟨hmapR, -⟩ := hoR0'
  have hicR : F.embedding c ∈ R := hmapR (Subalgebra.mem_map.mpr ⟨c, hcR0, rfl⟩)
  have hicinvR : F.embedding c⁻¹ ∈ R := hmapR (Subalgebra.mem_map.mpr ⟨c⁻¹, hcinv, rfl⟩)
  have hRA : R ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra F.embedding F.gradingElement V
      (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) 1 (F.embedding (c * g0))) := by
    rw [hAspec]
    refine ⟨hRB, ⟨R0, hR0V, hoR0⟩, ?_⟩
    unfold Desingularization.SemistableReduction.BallPresentations.powIdeal
    rw [pow_one, hext]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
    congr 1
    have hu : IsUnit (⟨F.embedding c, hicR⟩ : R) :=
      IsUnit.of_mul_eq_one ⟨F.embedding c⁻¹, hicinvR⟩
        (Subtype.ext (by
          show F.embedding c * F.embedding c⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]))
    rw [← Submodule.span_singleton_smul_eq hu, pow_zero, mul_one, map_mul]
    rfl
  have hwdeg : F.gradingElement / F.embedding t ∈ F.grading.pc (fun _ => 1) := by
    rw [F.mem_grading_iff]
    exact ⟨t⁻¹, by rw [map_inv₀, zpow_one, div_eq_mul_inv, mul_comm]⟩
  obtain ⟨P, hP, hRP⟩ := hRA
  rw [hRP] at hut
  obtain ⟨f, hfA, hfunit, m, hm0, hfm⟩ := exists_homogeneous_unit_of_degree_one_unit F hAinv hP hut hwdeg
  rw [← hRP] at hfunit
  have hside := (side_properties_of_mem_chartFamily hH hEP hD (a := 0) one_pos (by simp) hA
    (hRP ▸ (⟨P, hP, rfl⟩ : _))).2.2.2 f hfA hfunit
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · obtain ⟨b, -, hb⟩ := hside m (-1) (by omega) hfm
    push_cast at hb
    omega
  · obtain ⟨b, hb, hbpos⟩ := hside m 1 (by omega) hfm
    refine ⟨b, hb, ?_⟩
    push_cast at hbpos
    omega

end

end Desingularization.WeakFactorization.CobordismEnds
