import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexChart
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationAtNonUnits
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedMaximalIdeal
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem prod_update_mul_zpow {r : ℕ} (e : Fin r → Ksˣ) (i₁ : Fin r) (U : Ksˣ) (a : Fin r → ℤ) :
    (∏ i, (Function.update e i₁ (U * e i₁) i) ^ a i) = U ^ a i₁ * ∏ i, e i ^ a i := by
  have h : (fun i => (Function.update e i₁ (U * e i₁) i) ^ a i) =
      fun i => ((Pi.mulSingle i₁ U : Fin r → Ksˣ) i) ^ a i * e i ^ a i := by
    funext i
    by_cases hi : i = i₁
    · subst hi; simp [mul_zpow]
    · simp [Function.update_of_ne hi, Pi.mulSingle_eq_of_ne hi]
  rw [h, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i₁ (fun i _ hi => by simp [Pi.mulSingle_eq_of_ne hi]) (by simp)]
  simp

theorem spanIn_eq_of_forall_mul_mem {R : Subalgebra kk Ks} {A B : Set Ks} (h1 : ∀ b ∈ B, ∃ r ∈ R, ∃ a ∈ A, b = r * a)
    (h2 : ∀ a ∈ A, ∃ r ∈ R, ∃ b ∈ B, a = r * b) : Desingularization.LogRegularModels.spanIn R A = Desingularization.LogRegularModels.spanIn R B := by
  have key : ∀ {A B : Set Ks}, (∀ b ∈ B, ∃ r ∈ R, ∃ a ∈ A, b = r * a) →
      (Submodule.span R B : Set Ks) ⊆ Submodule.span R A := by
    intro A B h
    refine Submodule.span_le.2 fun b hb => ?_
    obtain ⟨r, hr, a, ha, rfl⟩ := h b hb
    exact Submodule.smul_mem _ (⟨r, hr⟩ : R) (Submodule.subset_span ha)
  exact le_antisymm (key h2) (key h1)

theorem coe_zpow_mem_of_isUnitIn {R : Subalgebra kk Ks} {U : Ksˣ} (hU : Desingularization.LogRegularModels.IsUnitIn R (U : Ks)) (n : ℤ) :
    ((U ^ n : Ksˣ) : Ks) ∈ R := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using R.pow_mem hU.1 m
  · simpa using R.pow_mem hU.2.2 m

theorem radical_zpow_unit_mul {R : Subalgebra kk Ks} {m : Ks} {U : Ksˣ} (hU : Desingularization.LogRegularModels.IsUnitIn R (U : Ks)) (n : ℤ) :
    Desingularization.LogRegularModels.radical R {((U ^ n : Ksˣ) : Ks) * m} = Desingularization.LogRegularModels.radical R {m} := by
  have h : Desingularization.LogRegularModels.spanIn R {((U ^ n : Ksˣ) : Ks) * m} = Desingularization.LogRegularModels.spanIn R {m} :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_eq_of_forall_mul_mem (fun b hb => ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_zpow_mem_of_isUnitIn hU (-n), _, rfl, by
        rw [Set.mem_singleton_iff.1 hb, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]⟩)
      (fun b hb => ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_zpow_mem_of_isUnitIn hU n, _, rfl, by rw [Set.mem_singleton_iff.1 hb]⟩)
  simp only [Desingularization.LogRegularModels.radical, h]

@[reducible] noncomputable def logCoordMulUnit {R : Subalgebra kk Ks} {πR : Set Ks} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (i₁ : Fin C.r)
    (U : Ksˣ) (hU : Desingularization.LogRegularModels.IsUnitIn R (U : Ks)) : Desingularization.LogRegularModels.LogCoordinates R πR where
  r := C.r
  c := C.c
  d := C.d
  e := Function.update C.e i₁ (U * C.e i₁)
  Q := C.Q
  y := C.y
  W := C.W
  fg := C.fg
  sat := C.sat
  gen := C.gen
  maxl := by
    rw [C.maxl]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_eq_of_forall_mul_mem ?_ ?_
    · rintro b (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_zpow_mem_of_isUnitIn hU (a i₁), _, Or.inl ⟨a, ha, ha0, rfl⟩, ?_⟩
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_update_mul_zpow, Units.val_mul]
      · exact ⟨1, R.one_mem, _, Or.inr ⟨j, rfl⟩, (one_mul _).symm⟩
    · rintro b (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_zpow_mem_of_isUnitIn hU (-(a i₁)), _, Or.inl ⟨a, ha, ha0, rfl⟩, ?_⟩
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_update_mul_zpow, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]
      · exact ⟨1, R.one_mem, _, Or.inr ⟨j, rfl⟩, (one_mul _).symm⟩
  res := C.res
  sep := C.sep
  dim := C.dim
  bdry := by
    obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
    refine ⟨a₀, ha₀, hord, ?_⟩
    rw [hrad, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_update_mul_zpow, Units.val_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.radical_zpow_unit_mul hU]

theorem logCoordMulUnit_monomialBase {R : Subalgebra kk Ks} {πR : Set Ks} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (i₁ : Fin C.r)
    (U : Ksˣ) (hU : Desingularization.LogRegularModels.IsUnitIn R (U : Ks)) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordMulUnit C i₁ U hU).e = Function.update C.e i₁ (U * C.e i₁) := rfl
end

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem laurentMonomial_exponent_add {r : ℕ} (e : Fin r → Ksˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_units_ne_zero {r : ℕ} (e : Fin r → Ksˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_nsmul_eq_pow {r : ℕ} (e : Fin r → Ksˣ) (a : Fin r → ℤ) (n : ℕ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  | succ n ih => rw [succ_nsmul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_exponent_add, ih, pow_succ]

theorem exists_nsmul_sub_mem_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    {a₀ : Fin r → ℤ} (ha₀ : a₀ ∈ Q) (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (b : Fin r → ℤ) :
    ∃ n : ℕ, n • a₀ - b ∈ Q := by
  have hb : b ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hgen ▸ AddSubgroup.mem_top b
  suffices h : (∃ n : ℕ, n • a₀ - b ∈ Q) ∧ ∃ n : ℕ, n • a₀ + b ∈ Q from h.1
  induction hb using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn⟩ := hord x hx
    exact ⟨⟨n, hn⟩, ⟨0, by simpa using hx⟩⟩
  | zero => exact ⟨⟨0, by simpa using Q.zero_mem⟩, ⟨0, by simpa using Q.zero_mem⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨n₁, h₁⟩, ⟨m₁, g₁⟩⟩ := hx
    obtain ⟨⟨n₂, h₂⟩, ⟨m₂, g₂⟩⟩ := hy
    refine ⟨⟨n₁ + n₂, ?_⟩, ⟨m₁ + m₂, ?_⟩⟩
    · have := Q.add_mem h₁ h₂; convert this using 1; rw [add_smul]; abel
    · have := Q.add_mem g₁ g₂; convert this using 1; rw [add_smul]; abel
  | neg x _ hx =>
    obtain ⟨⟨n, h⟩, ⟨m, g⟩⟩ := hx
    exact ⟨⟨m, by simpa [sub_eq_add_neg] using g⟩, ⟨n, by simpa [sub_eq_add_neg] using h⟩⟩

variable [Desingularization.PerfectBaseField kk]

theorem mem_monoid_of_laurentMonomial_mem {ϖ : Ks} {R : Subalgebra kk Ks} (hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hϖ : ϖ ∈ R)
    (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {ϖ})) {b : Fin C.r → ℤ} (hb : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b ∈ R) :
    b ∈ C.Q := by
  let π : Desingularization.LogRegularModels.IdealSheaf kk Ks := fun R' => Desingularization.LogRegularModels.spanIn R' {ϖ}
  have hπR : π R ⊆ R := by
    show (Submodule.span R {ϖ} : Set Ks) ⊆ R
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact R.mul_mem c.2 hϖ
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_sub_mem_of_closure_eq_top C.gen ha₀ hord b
  have hmQ := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monoidMonomialsAreMonomial kk Ks π R hPt hπR C _ hn).1
  have hϖr : ϖ ∈ Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀} := by
    have : ϖ ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {ϖ}) := ⟨hϖ, 1, by
      rw [pow_one]; exact Submodule.subset_span (Submodule.subset_span rfl)⟩
    rw [hrad] at this; exact this
  obtain ⟨m, hm⟩ := hϖr.2
  have hMono : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.monomials π R := by
    refine ⟨hb, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_units_ne_zero _ _, ?_⟩
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine ⟨R.mul_mem c.2 hϖ, m * n, ?_⟩
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.1 hm
    have hmono : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀ ^ n = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • a₀ - b) := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_exponent_add, add_sub_cancel, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul_eq_pow]
    have heq : ((c : Ks) * ϖ) ^ (m * n) = ((c : Ks) ^ (m * n) * (g : Ks) ^ n * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (n • a₀ - b)) *
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b := by
      rw [mul_pow, pow_mul ϖ, ← hg]
      show (c : Ks) ^ (m * n) * ((g : Ks) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀) ^ n = _
      rw [mul_pow, hmono]
      ring
    show ((c : Ks) * ϖ) ^ (m * n) ∈ _
    rw [heq]
    exact Submodule.smul_mem _ (⟨_, R.mul_mem (R.mul_mem (R.pow_mem c.2 _) (R.pow_mem g.2 _)) hmQ.1⟩ : R)
      (Submodule.subset_span rfl)
  obtain ⟨a, ha, hu⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial kk Ks π R hPt C _ hMono
  have hsub : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b - a) := by
    rw [div_eq_iff (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_units_ne_zero C.e a), ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_exponent_add, sub_add_cancel]
  rw [hsub] at hu
  have := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialUnitExponentZero kk Ks π R hPt C _ hu
  rw [sub_eq_zero.1 this]; exact ha
end

section
variable {kk F : Type u} [Field kk] [Field F] [Algebra kk F]

theorem prod_update_mul_pow {r : ℕ} (e : Fin r → Fˣ) (i₁ : Fin r) (U : Fˣ) (a : Fin r → ℕ) :
    (∏ i, ((Function.update e i₁ (U * e i₁) i : Fˣ) : F) ^ a i) = (U : F) ^ a i₁ * ∏ i, (e i : F) ^ a i := by
  rw [Fintype.prod_eq_mul_prod_compl i₁, Fintype.prod_eq_mul_prod_compl i₁ (fun i => (e i : F) ^ a i)]
  rw [Function.update_self, Units.val_mul, mul_pow, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ i₁ := by simpa using hi
  rw [Function.update_of_ne hne]

theorem exists_mem_away_of_forall_mem_localizationAt {chart : Subalgebra kk F} {p : Ideal chart} (hp : p.IsPrime) (t : Finset F)
    (ht : ∀ g ∈ t, g ∈ Desingularization.LogRegularModels.localizationAt chart p) :
    ∃ f ∈ chart, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt chart p) f ∧ ∀ g ∈ t, g ∈ Desingularization.SemistableReduction.BirationalAlgebra.away chart f := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, chart.one_mem, ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ chart.one_mem, one_ne_zero, by simpa using _root_.Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem p chart.one_mem⟩,
      fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g t hg ih =>
    obtain ⟨f, hf, hfu, hft⟩ := ih fun g' hg' => ht g' (Finset.mem_insert_of_mem hg')
    obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt hp (ht g (Finset.mem_insert_self g t))
    have hb0 : (b : F) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
    have hbu : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt chart p) (b : F) := ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ b.2, hb0, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem hb⟩
    have hfb := hfu.2.1
    refine ⟨f * b, chart.mul_mem hf b.2, ⟨(Desingularization.LogRegularModels.localizationAt chart p).mul_mem hfu.1 hbu.1, mul_ne_zero hfu.2.1 hb0, by
      rw [mul_inv]; exact (Desingularization.LogRegularModels.localizationAt chart p).mul_mem hfu.2.2 hbu.2.2⟩, ?_⟩
    have hinv : (f * b)⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away chart (f * b) := Algebra.subset_adjoin (Or.inr rfl)
    have hle : Desingularization.SemistableReduction.BirationalAlgebra.away chart f ≤ Desingularization.SemistableReduction.BirationalAlgebra.away chart (f * b) := by
      refine Algebra.adjoin_le ?_
      rintro z (hz | rfl)
      · exact Algebra.subset_adjoin (Or.inl hz)
      · have : f⁻¹ = (b : F) * (f * b)⁻¹ := by field_simp
        rw [this]; exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2)) hinv
    intro g' hg'
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · have : g' = (a : F) * f * (f * b)⁻¹ := by
        rw [← hab]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2))
        (Algebra.subset_adjoin (Or.inl hf))) hinv
    · exact hle (hft g' hg')
end

theorem laurentMonomial_single {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (j : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single j 1) = (e j : F) := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero]) (by simp)]
  rw [Pi.single_eq_same, zpow_one]

theorem laurentMonomial_natCast {F : Type u} [Field F] {r : ℕ} (e : Fin r → Fˣ) (a : Fin r → ℕ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (fun i => (a i : ℤ)) = ∏ i, (e i : F) ^ a i := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Units.coe_prod, zpow_natCast, Units.val_pow_eq_pow_val]

theorem levelChartExistsAtVerticalPoint {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChartExistsAtVerticalPoint g := by
  intro A L B s hM S hS hpi C a i₁ hQ ha1 hu
  set u : L.formField := L.formUniformizer * (∏ i, (C.e i : L.formField) ^ a i)⁻¹ with hudef
  let U : L.formFieldˣ := Units.mk0 u hu.2.1
  have hU : Desingularization.LogRegularModels.IsUnitIn S (U : L.formField) := hu
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordMulUnit C i₁ U hU
  have hC'e : C'.e = Function.update C.e i₁ (U * C.e i₁) := rfl
  obtain ⟨⟨s0, -, -, hs0c, hXeq⟩, -⟩ := B.F.var
  obtain ⟨chart, hA0s, hSA0⟩ := Set.mem_iUnion₂.1 (show S ∈ ⋃ A ∈ s0, Desingularization.LogRegularModels.spec A by rw [← hXeq]; exact hS)
  have hA0 := hs0c chart hA0s
  obtain ⟨p, hp, hSp⟩ := hSA0
  obtain ⟨sp, 𝔰, -, -, -, -, hX⟩ := hM.sp
  have hSn : S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := hX ▸ hS
  obtain ⟨S0, hS0, -, -, -, -, -, -, hdS0⟩ := hSn
  have hpi0 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0 := ⟨sp.pin S0 hS0, fun hu' => hpi.2 ⟨hpi.1, hu'.2.1, hdS0.1 hu'.2.2⟩⟩
  obtain ⟨R1, hR1, -, hS0eq⟩ := sp.vert S0 hS0 hpi0
  obtain ⟨sX, -, hsXc, hXX⟩ := sp.cov
  obtain ⟨AX, hAXs, hR1AX⟩ := Set.mem_iUnion₂.1 (show R1 ∈ ⋃ A ∈ sX, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A by rw [← hXX]; exact hR1)
  obtain ⟨hAXc, hAXl⟩ := hsXc AX hAXs
  have hAXsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec AX ⊆ A.variety := fun R hR => by rw [hXX]; exact Set.mem_iUnion₂.2 ⟨AX, hAXs, hR⟩
  obtain ⟨A'X, hA'Xc, -, hA'X⟩ := sp.chart AX hAXc hAXsub hAXl
  have hOne : (1 : L.formField) ∈ L.subfieldIntegers := ⟨1, L.E.one_mem, by simp, by simp⟩
  have hA'XS : ∀ z ∈ A'X, z ∈ S := by
    intro z hz
    have hzX : z ∈ L.comapSubalgebra AX := (hA'X z).2 ⟨z, hz, 1, A'X.one_mem, hOne, by simpa using hOne, by simp⟩
    have hzR1 : z ∈ L.comapSubalgebra R1 := by
      obtain ⟨q, -, rfl⟩ := hR1AX
      exact Algebra.subset_adjoin (Or.inl hzX)
    rw [← hS0eq] at hzR1
    exact hdS0.1 hzR1
  obtain ⟨t, ht⟩ := hA'Xc.1
  have htS : ∀ z ∈ t, z ∈ Desingularization.LogRegularModels.localizationAt chart p := fun z hz => by
    rw [← hSp]; exact hA'XS z (ht ▸ Algebra.subset_adjoin hz)
  obtain ⟨f, hfA0, hfu, hft⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_away_of_forall_mem_localizationAt hp t htS
  have hfuS : Desingularization.LogRegularModels.IsUnitIn S f := by rw [hSp]; exact hfu
  have hA1 := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).away_chart hA0 hfA0 hfu.2.1
  have hSA1 : S ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) := by rw [hA1.2]; exact ⟨⟨p, hp, hSp⟩, hfuS⟩
  have hA1sub : Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) ⊆ B.F.X := fun R hR => by
    rw [hA1.2] at hR; rw [hXeq]; exact Set.mem_iUnion₂.2 ⟨chart, hA0s, hR.1⟩
  obtain ⟨T, hTfin, hTA1, -, hTgen⟩ := B.F.idl _ hA1.1 hA1sub
  have hgen : ∃ T : Set L.formField, T.Finite ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) T :=
    ⟨T, hTfin, hTA1, fun R hR => by rw [← B.hπ]; exact hTgen R hR⟩
  obtain ⟨s1, hs1A1, hs1u, a₀, hlc⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint kk L.formField (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) S hA1.1 hSA1 hgen C'
  have hA' := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).away_chart hA1.1 hs1A1 hs1u.2.1
  have hA'XA' : ∀ z ∈ A'X, z ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) s1 := by
    intro z hz
    have hle : A'X ≤ Desingularization.SemistableReduction.BirationalAlgebra.away chart f := by rw [← ht]; exact Algebra.adjoin_le fun z hz => hft z hz
    exact Algebra.subset_adjoin (Or.inl (hle hz))
  have hPtS : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S := ⟨_, hA1.1, hSA1⟩
  have hπS : (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) S ⊆ S := by
    show (Submodule.span S {L.formUniformizer} : Set L.formField) ⊆ S
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact S.mul_mem c.2 hpi.1
  have hmonoS : ∀ b : Fin C.r → ℤ, (∀ i, 0 ≤ b i) → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e b ∈ S := fun b hb =>
    ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monoidMonomialsAreMonomial kk L.formField (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) S hPtS hπS C' b ((hQ b).2 hb)).1).1
  have hprod0 : (∏ i, (C.e i : L.formField) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _)
  have hpiEq : L.formUniformizer = ∏ i, (C'.e i : L.formField) ^ a i := by
    rw [hC'e, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_update_mul_pow, ha1, pow_one]
    show L.formUniformizer = u * _
    rw [hudef, mul_assoc, inv_mul_cancel₀ hprod0, mul_one]
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away chart f) s1, C'.e, fun i hi => by rw [hC'e]; exact Function.update_of_ne hi _ _, ?_⟩
  refine ⟨hlc.1, ?_, hQ, hlc.2.2.2.2.1, (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logCoordSeparatingTranscendenceBasis kk L.formField (Desingularization.SemistableReduction.Cubes.principalIdeal L.formUniformizer) S hPtS C').1, C.dim, hpiEq,
    ?_, ?_, ?_⟩
  · rw [hA'.2]; exact ⟨hSA1, hs1u⟩
  · intro i
    obtain ⟨a₀', -, hord, hrad⟩ := C'.bdry
    have hpir : L.formUniformizer ∈ Desingularization.LogRegularModels.radical S {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀'} := by
      have h : L.formUniformizer ∈ Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.spanIn S {L.formUniformizer}) :=
        ⟨hpi.1, 1, by rw [pow_one]; exact Submodule.subset_span (Submodule.subset_span rfl)⟩
      rw [hrad] at h; exact h
    obtain ⟨M, hM'⟩ := hpir.2
    obtain ⟨gg, hgg⟩ := Submodule.mem_span_singleton.1 hM'
    have hpim : L.formUniformizer ^ M = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (M • fun i => (a i : ℤ)) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul_eq_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_natCast, ← hpiEq]
    have hmem : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e ((M • fun i => (a i : ℤ)) - a₀') ∈ S := by
      have heq : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e ((M • fun i => (a i : ℤ)) - a₀') = gg := by
        have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e ((M • fun i => (a i : ℤ)) - a₀') * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀' = L.formUniformizer ^ M := by
          rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_exponent_add, sub_add_cancel, hpim]
        have h3 : (gg : L.formField) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀' = L.formUniformizer ^ M := hgg
        exact mul_right_cancel₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_units_ne_zero C'.e a₀') (h2.trans h3.symm)
      rw [heq]; exact gg.2
    have hnn := (hQ _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_monoid_of_laurentMonomial_mem hPtS hpi.1 C' hmem) i
    obtain ⟨n, hn⟩ := hord (Pi.single i 1) ((hQ _).2 fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    have h1 := (hQ _).1 hn i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at hnn
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.single_eq_same] at h1
    by_contra h0
    have ha0 : a i = 0 := by omega
    rw [ha0] at hnn
    push_cast at hnn
    have : (n : ℤ) * a₀' i ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · rw [C'.maxl]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_eq_of_forall_mul_mem ?_ ?_
    · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · have hδ : (Pi.single j (1 : ℤ) : Fin C.r → ℤ) ≠ 0 := by
          intro h; have := congrFun h j; simp at this
        refine ⟨1, S.one_mem, _, Or.inl ⟨Pi.single j 1, (hQ _).2 fun i => ?_, hδ, rfl⟩, ?_⟩
        · by_cases h : i = j
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · rw [one_mul]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_single C'.e j).symm
      · exact ⟨1, S.one_mem, _, Or.inr ⟨j, rfl⟩, (one_mul _).symm⟩
    · rintro _ (⟨b, hb, hb0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
          by_contra h; push_neg at h; exact hb0 (funext h)
        have hbj : 0 < b j := lt_of_le_of_ne ((hQ b).1 hb j) (Ne.symm hj)
        refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (b - Pi.single j 1), hmonoS _ fun i => ?_, _, Or.inl ⟨j, rfl⟩, ?_⟩
        · by_cases h : i = j
          · subst h; simp; omega
          · simp [Pi.single_eq_of_ne h]; exact (hQ b).1 hb i
        · show _ = _ * (C'.e j : L.formField)
          rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_single C'.e j, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_exponent_add, sub_add_cancel]; rfl
      · exact ⟨1, S.one_mem, _, Or.inr ⟨j, rfl⟩, (one_mul _).symm⟩
  · refine ⟨AX, hAXc, hAXsub, le_trans hAXl.le (Algebra.adjoin_le ?_)⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a', ha', v', -, -, hvO', rfl⟩ := (hA'X z).1 hz
    rw [div_eq_mul_inv, map_mul]
    refine Subalgebra.mul_mem _ (L.embedding_mem_baseChangeSubalgebra _ (hA'XA' a' ha')) ?_
    obtain ⟨c, -, hc1, hcv⟩ := hvO'
    rw [hcv]; exact L.algebraMap_mem_baseChangeSubalgebra _ hc1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
