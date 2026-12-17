import Desingularization.WeakFactorization.WeightedModels.WeightSums
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
open scoped Pointwise

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hy

theorem idealProduct_eq_spanIn_prod (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Finset ℤ) (R : Subalgebra k K) :
    idealProduct a S R = _root_.Desingularization.LogRegularModels.spanIn R (∏ l ∈ S, a l R) := by
  show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g : ℤ → K, (∀ l ∈ S, g l ∈ a l R) ∧ f = ∏ l ∈ S, g l} = _
  rw [setOf_prod_eq_prod (fun l => a l R) S]

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem spanIn_idealProduct_chart {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I}
    {R0 R : Subalgebra k K} {C : ToricChart k K} (hle : R0 ≤ R) (hC : C.IsChartAt F Wd R0) (S : Finset ℤ) :
    _root_.Desingularization.LogRegularModels.spanIn R (idealProduct (weightIdeal F Wd.charts) S R0) = _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' C.weightProductExponents C.exponentCone S) := by
  obtain ⟨-, hSp, -, -, -⟩ := hC
  rw [spanIn_idealProduct hle, ← prod_monomial_image_eq]
  have key : ∀ l ∈ S, Submodule.span R (weightIdeal F Wd.charts l R0) =
      Submodule.span R (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l}) := by
    intro l _
    apply SetLike.coe_injective
    rw [hSp l]
    exact spanIn_spanIn_of_le hle _
  rw [Finset.prod_congr rfl key, Submodule.prod_span]
  rfl

private theorem monomial_mem_of_weight_eq_zero' {R0 : Subalgebra k K} {C : ToricChart k K} (hs : C.IsSmoothAt R0)
    {m : Fin C.dim → ℤ} (hm : m ∈ C.exponentCone) (hw : C.weight m = 0) : C.monomial m ∈ R0 := by
  obtain ⟨A0, d, W, -, hR0, -, hPA, -⟩ := hs
  obtain ⟨p, -, rfl⟩ := hR0
  have hker : m ∈ C.weightHom.ker := by simpa [ToricChart.weight] using hw
  have hP : C.monomial m ∈ Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k
      (fun m : C.weightHom.ker => C.monomial (m : Fin C.dim → ℤ))
      {m : C.weightHom.ker | (m : Fin C.dim → ℤ) ∈ C.exponentCone} W :=
    Algebra.subset_adjoin (Or.inl ⟨⟨m, hker⟩, hm, rfl⟩)
  exact Algebra.subset_adjoin (Or.inl (hPA hP))

private theorem sum_weightRange (N' : ℕ) : ∑ l ∈ weightRange N', l = 0 := by
  unfold weightRange
  rw [show ∑ l ∈ (Finset.Icc (-(N' : ℤ)) N').erase 0, l = ∑ l ∈ Finset.Icc (-(N' : ℤ)) N', l from
    Finset.sum_erase _ (f := fun l : ℤ => l) rfl]
  have h : ∑ l ∈ Finset.Icc (-(N' : ℤ)) N', l = ∑ l ∈ Finset.Icc (-(N' : ℤ)) N', -l := by
    apply Finset.sum_nbij' (fun l => -l) (fun l => -l) <;> intro l hl <;> simp_all [Finset.mem_Icc] <;> omega
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem monomial_weightProductExponents_subset [Desingularization.PerfectBaseField k] {R0 : Subalgebra k K} {C : ToricChart k K} (hs : C.IsSmoothAt R0) (N' : ℕ) :
    C.monomial '' C.weightProductExponents C.exponentCone (weightRange N') ⊆ R0 := by
  rintro _ ⟨m, ⟨g, hg, rfl⟩, rfl⟩
  apply monomial_mem_of_weight_eq_zero' hs (sum_mem_cone _ (fun l hl => (hg l hl).1))
  rw [weight_sum, Finset.sum_congr rfl (fun l hl => (hg l hl).2)]
  exact sum_weightRange N'

theorem idealProduct_weightRange_subset [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I}
    {R0 : Subalgebra k K} {C : ToricChart k K} (hC : C.IsChartAt F Wd R0) (N' : ℕ) :
    idealProduct (weightIdeal F Wd.charts) (weightRange N') R0 ⊆ R0 := by
  have hs : C.IsSmoothAt R0 := by
    obtain ⟨-, -, -, -, hs⟩ := hC
    exact hs
  intro x hx
  have h1 : x ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (idealProduct (weightIdeal F Wd.charts) (weightRange N') R0) :=
    mem_spanIn_of_mem hx
  rw [spanIn_idealProduct_chart le_rfl hC] at h1
  exact spanIn_subset (monomial_weightProductExponents_subset hs N') h1

theorem mul_set_subset {R0 R : Subalgebra k K} (hle : R0 ≤ R) {A B : Set K} (hA : A ⊆ R0) (hB : B ⊆ R0) :
    {f | ∃ a ∈ A, ∃ b ∈ B, f = a * b} ⊆ (R : Set K) := by
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (hle (hA ha)) (hle (hB hb))

private theorem isUnit_of_isUnitIn' {R : Subalgebra k K} (a : R.toSubring)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a : K)) : IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1)⟩

private theorem exists_valuation_dominating {R : Subalgebra k K}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O R := by
  have : IsLocalRing R.toSubring := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    rcases hloc (a : K) a.2 with h | h
    · exact Or.inl (isUnit_of_isUnitIn' a h)
    · refine Or.inr (isUnit_of_isUnitIn' (1 - a) ?_)
      have e : ((1 - a : R.toSubring) : K) = 1 - (a : K) := rfl
      rw [e]
      exact h
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R.toSubring)
  obtain ⟨hsub, hlocal⟩ := LocalSubring.le_def.mp hB
  let O : Subalgebra k K :=
    { B.toSubring.toSubsemiring with
      algebraMap_mem' := fun c => hsub (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun x hx => hsub hx, ?_⟩
  rintro f ⟨hfR, hnu⟩
  refine ⟨hsub hfR, ?_⟩
  rintro ⟨hfO, hf0, hfinv⟩
  apply hnu
  have hB' : IsUnit (Subring.inclusion hsub (⟨f, hfR⟩ : R.toSubring)) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹, hfinv⟩, Subtype.ext (mul_inv_cancel₀ hf0)⟩
  obtain ⟨u, hu⟩ := hlocal.map_nonunit _ hB'
  have h1 : ((u⁻¹ : (R.toSubring)ˣ) : R.toSubring) * ⟨f, hfR⟩ = 1 := by
    rw [← hu]; exact u.inv_mul
  have h2 : (((u⁻¹ : (R.toSubring)ˣ) : R.toSubring) : K) * f = 1 := congrArg Subtype.val h1
  have h3 : (((u⁻¹ : (R.toSubring)ˣ) : R.toSubring) : K) = f⁻¹ := eq_inv_of_mul_eq_one_left h2
  exact ⟨hfR, hf0, h3 ▸ ((u⁻¹ : (R.toSubring)ˣ) : R.toSubring).2⟩

private theorem eq_of_dominates_of_isLocal {W : _root_.Desingularization.LogRegularModels.Model k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R R1 R2 : Subalgebra k K}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hd1 : _root_.Desingularization.LogRegularModels.Dominates R R1)
    (hd2 : _root_.Desingularization.LogRegularModels.Dominates R R2) : R1 = R2 := by
  obtain ⟨O, hO, hdO⟩ := exists_valuation_dominating hloc
  obtain ⟨-, hsep⟩ := hW
  exact hsep R1 h1 R2 h2 O hO ⟨hd1.1.trans hdO.1, hd1.2.trans hdO.2⟩ ⟨hd2.1.trans hdO.1, hd2.2.trans hdO.2⟩

theorem radical_clause_of_wall_divisor_radical [Desingularization.PerfectBaseField k] (hDR : WallDivisorRadicalEq.{u}) {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {Wd : Wall F Y I} {N' : ℕ} {R R0 : Subalgebra k K} (hR : R ∈ weightedModel F Wd N') (hR0 : R0 ∈ Wd.space)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {C : ToricChart k K} (hC : C.IsChartAt F Wd R0) :
    _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') R) = _root_.Desingularization.LogRegularModels.radical R (C.monomial '' C.boundaryWeightProductExponents C.exponentCone (weightRange N')) := by
  obtain ⟨hloc, -⟩ := isLocal_and_dominates_of_mem_normalized_blowup hR
  have hs : C.IsSmoothAt R0 := by
    obtain ⟨-, -, -, -, hs⟩ := hC
    exact hs
  have hle : R0 ≤ R := hd.1
  have hDR0 := hDR F Y I Wd R0 C hR0 hC
  have hpb : _root_.Desingularization.LogRegularModels.pullback Wd.space (weightedWallDivisorIdeal F Wd.charts Wd.boundary N') R =
      _root_.Desingularization.LogRegularModels.spanIn R (weightedWallDivisorIdeal F Wd.charts Wd.boundary N' R0) := by
    show _root_.Desingularization.LogRegularModels.spanIn R _ = _
    congr 1
    ext f
    constructor
    · rintro ⟨R', hR', hd', hf⟩
      rwa [eq_of_dominates_of_isLocal Wd.isVariety_space hloc hR' hR0 hd' hd] at hf
    · intro hf
      exact ⟨R0, hR0, hd, hf⟩
  rw [hpb, radical_spanIn]
  have hWD : wallDivisorIdeal F Wd.charts Wd.boundary R0 ⊆ R0 := fun g hg => hg.1
  have hIP : idealProduct (weightIdeal F Wd.charts) (weightRange N') R0 ⊆ R0 :=
    idealProduct_weightRange_subset hC N'
  have hM1 : C.monomial '' C.boundaryExponents C.exponentCone ⊆ R0 := by
    rintro _ ⟨m, hm, rfl⟩
    exact monomial_mem_of_weight_eq_zero' hs hm.1 hm.2.1
  have hM2 : C.monomial '' C.weightProductExponents C.exponentCone (weightRange N') ⊆ R0 :=
    monomial_weightProductExponents_subset hs N'
  have hM : C.monomial '' C.boundaryWeightProductExponents C.exponentCone (weightRange N') =
      {f | ∃ a ∈ C.monomial '' C.boundaryExponents C.exponentCone,
        ∃ b ∈ C.monomial '' C.weightProductExponents C.exponentCone (weightRange N'), f = a * b} := by
    ext f
    constructor
    · rintro ⟨m, ⟨m1, hm1, m2, hm2, rfl⟩, rfl⟩
      exact ⟨_, ⟨m1, hm1, rfl⟩, _, ⟨m2, hm2, rfl⟩, monomial_add C m1 m2⟩
    · rintro ⟨_, ⟨m1, hm1, rfl⟩, _, ⟨m2, hm2, rfl⟩, rfl⟩
      exact ⟨m1 + m2, ⟨m1, hm1, m2, hm2, rfl⟩, monomial_add C m1 m2⟩
  have hP := mul_set_subset le_rfl hWD hIP
  have hMs := mul_set_subset le_rfl hM1 hM2
  have hJ : weightedWallDivisorIdeal F Wd.charts Wd.boundary N' R0 =
      _root_.Desingularization.LogRegularModels.spanIn R0 {f | ∃ a ∈ wallDivisorIdeal F Wd.charts Wd.boundary R0,
        ∃ b ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R0, f = a * b} := rfl
  have hJs : weightedWallDivisorIdeal F Wd.charts Wd.boundary N' R0 ⊆ R0 := by
    rw [hJ]
    exact spanIn_subset hP
  rw [hM]
  apply radical_eq_of_idealOf_radical_eq (fun x hx => hle (hJs hx)) (fun x hx => hle (hMs hx))
  apply idealOf_radical_eq_of_le hle hJs hMs
  rw [hJ, radical_spanIn]
  apply radical_eq_of_idealOf_radical_eq hP hMs
  rw [idealOf_mul hWD hIP, idealOf_mul hM1 hM2, Ideal.radical_mul, Ideal.radical_mul]
  congr 1
  · ext r
    rw [← mem_radical_iff hWD, ← mem_radical_iff hM1, hDR0]
  · congr 1
    exact idealOf_congr hIP hM2 (spanIn_idealProduct_chart le_rfl hC (weightRange N'))

end

end Desingularization.WeakFactorization.WeightedModels
