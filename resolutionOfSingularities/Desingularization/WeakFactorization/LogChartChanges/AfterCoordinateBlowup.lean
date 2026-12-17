import Desingularization.WeakFactorization.LogChartChanges.BlowupByFreeCoordinate
import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_product_set_eq_singleton {R R' : Subalgebra k K} (hRR' : R ≤ R') {P CR : Set K} {p g : K}
    (hP : P = _root_.Desingularization.LogRegularModels.spanIn R {p}) (hC : _root_.Desingularization.LogRegularModels.spanIn R' CR = _root_.Desingularization.LogRegularModels.spanIn R' {g}) :
    _root_.Desingularization.LogRegularModels.spanIn R' {f | ∃ a ∈ P, ∃ b ∈ CR, f = a * b} = _root_.Desingularization.LogRegularModels.spanIn R' {p * g} := by
  classical
  unfold _root_.Desingularization.LogRegularModels.spanIn at hP hC ⊢
  have hg : g ∈ Submodule.span R' CR := by
    have : g ∈ (Submodule.span R' CR : Set K) := by rw [hC]; exact Submodule.subset_span rfl
    exact this
  have hCsub : ∀ b ∈ CR, b ∈ Submodule.span R' {g} := by
    intro b hb
    have : b ∈ (Submodule.span R' CR : Set K) := Submodule.subset_span hb
    rw [hC] at this
    exact this
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [hP] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hCsub b hb)
    refine Submodule.mem_span_singleton.mpr ⟨⟨(r : K), hRR' r.2⟩ * s, ?_⟩
    simp only [Subalgebra.smul_def, MulMemClass.coe_mul]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hp : p ∈ P := by rw [hP]; exact Submodule.subset_span rfl
    have key : ∀ x ∈ Submodule.span R' CR, p * x ∈ Submodule.span R' {f | ∃ a ∈ P, ∃ b ∈ CR, f = a * b} := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨p, hp, x, hx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have : p * (a • x) = a • (p * x) := by
          simp only [Subalgebra.smul_def]; ring
        rw [this]; exact Submodule.smul_mem _ a hx
    exact key g hg

private theorem radical_mul_subset_of_mem_radical {R R' : Subalgebra k K} (hRR' : R ≤ R') {p m g : K} (hg : g ∈ R')
    (hp : p ∈ _root_.Desingularization.LogRegularModels.radical R {m}) :
    _root_.Desingularization.LogRegularModels.radical R' {p * g} ⊆ _root_.Desingularization.LogRegularModels.radical R' {m * g} := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn at hp ⊢
  obtain ⟨hpR, a, ha⟩ := hp
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
  rintro f ⟨hf, n, hn⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨hf, n * (a + 1), Submodule.mem_span_singleton.mpr ⟨s ^ (a + 1) * ⟨(r : K), hRR' r.2⟩ * ⟨p, hRR' hpR⟩ * ⟨g, hg⟩ ^ a, ?_⟩⟩
  simp only [Subalgebra.smul_def] at hr hs ⊢
  have hs' : f ^ n = (s : K) * (p * g) := hs.symm
  have hr' : p ^ a = (r : K) * m := hr.symm
  rw [pow_mul, hs', mul_pow, mul_pow, pow_succ p a, hr']
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  ring

theorem radical_mul_eq_of_radical_mutual {R R' : Subalgebra k K} (hRR' : R ≤ R') {p m g : K} (hg : g ∈ R')
    (hp : p ∈ _root_.Desingularization.LogRegularModels.radical R {m}) (hm : m ∈ _root_.Desingularization.LogRegularModels.radical R {p}) : _root_.Desingularization.LogRegularModels.radical R' {p * g} = _root_.Desingularization.LogRegularModels.radical R' {m * g} :=
  Set.Subset.antisymm (radical_mul_subset_of_mem_radical hRR' hg hp) (radical_mul_subset_of_mem_radical hRR' hg hm)

end

private theorem isUnitIn_mul_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

private theorem isUnitIn_left_of_mul_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) (ha : a ∈ R)
    (hb : b ∈ R) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  obtain ⟨-, h2, h3⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h2
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h2
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hb h3

private theorem isUnitIn_one_aux {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem spanIn_subset_of_le_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn A S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : K), h a.2⟩ : R) • x := by simp [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ hx

private theorem spanIn_spanIn_of_le_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn A S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    have hle : Submodule.span R (_root_.Desingularization.LogRegularModels.spanIn A S) ≤ Submodule.span R S := by
      rw [Submodule.span_le]
      exact spanIn_subset_of_le_aux h S
    exact hle hx
  · intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    exact Submodule.span_mono (fun y hy => (Submodule.subset_span hy : y ∈ Submodule.span A S)) hx

private theorem spanIn_subset_self_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

private theorem radical_spanIn_aux {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.radical R S := by
  unfold _root_.Desingularization.LogRegularModels.radical
  have : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  rw [this]

private theorem exists_common_unit_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K} (hT : T.Finite) (P : K → K → Prop)
    (hP : ∀ b c x, c ∈ A → P b x → P (c * b) x) (h : ∀ x ∈ T, ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ P b x) :
    ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ ∀ x ∈ T, P b x := by
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  induction F using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, isUnitIn_one_aux R, fun x hx => by simp at hx⟩
  | insert a F ha ih =>
    obtain ⟨b₁, hb₁A, hb₁R, hb₁⟩ := h a (by simp)
    obtain ⟨b₂, hb₂A, hb₂R, hb₂⟩ := ih (fun x hx => h x (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
    refine ⟨b₁ * b₂, A.mul_mem hb₁A hb₂A, isUnitIn_mul_aux hb₁R hb₂R, ?_⟩
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · rw [mul_comm]; exact hP _ _ _ hb₂A hb₁
    · exact hP _ _ _ hb₁A (hb₂ x hx)

private theorem exists_away_generatedOn_aux {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A₀ R : Subalgebra k K}
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {SC G : Set K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A₀) (hSC : SC.Finite) (hG : G.Finite)
    (hGR : G ⊆ R) (hJ : ∀ R₂ ∈ _root_.Desingularization.LogRegularModels.spec A₀, J R₂ = _root_.Desingularization.LogRegularModels.spanIn R₂ SC) (hJR : J R = _root_.Desingularization.LogRegularModels.spanIn R G) :
    ∃ f ∈ A₀, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ G ⊆ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f ∧
      ∀ R₂ ∈ _root_.Desingularization.LogRegularModels.spec A₀, _root_.Desingularization.LogRegularModels.IsUnitIn R₂ f → J R₂ = _root_.Desingularization.LogRegularModels.spanIn R₂ G := by
  have hloc := ((hB.spec_iff).mp hR).2
  have hmul : ∀ (U : Set K) b c x, c ∈ A₀ → b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A₀ U → c * b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A₀ U := by
    intro U b c x hc hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    have : c * b * x = (⟨c, hc⟩ : A₀) • (b * x) := by rw [Subalgebra.smul_def]; ring
    rw [this]
    exact Submodule.smul_mem _ _ hx
  have hspanR : _root_.Desingularization.LogRegularModels.spanIn R SC = _root_.Desingularization.LogRegularModels.spanIn R G := by rw [← hJ R hR, hJR]
  obtain ⟨b₁, hb₁A, hb₁R, hb₁⟩ := exists_common_unit_aux (A := A₀) (R := R) hSC
    (fun b x => b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A₀ G) (fun b c x hc hx => hmul G b c x hc hx) (by
      intro x hx
      have : x ∈ _root_.Desingularization.LogRegularModels.spanIn R G := by
        rw [← hspanR]; unfold _root_.Desingularization.LogRegularModels.spanIn; exact Submodule.subset_span hx
      exact (hB.span_loc hloc).mp this)
  obtain ⟨b₂, hb₂A, hb₂R, hb₂⟩ := exists_common_unit_aux (A := A₀) (R := R) hG
    (fun b x => b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A₀ SC) (fun b c x hc hx => hmul SC b c x hc hx) (by
      intro x hx
      have : x ∈ _root_.Desingularization.LogRegularModels.spanIn R SC := by
        rw [hspanR]; unfold _root_.Desingularization.LogRegularModels.spanIn; exact Submodule.subset_span hx
      exact (hB.span_loc hloc).mp this)
  obtain ⟨b₃, hb₃A, hb₃R, hb₃⟩ := hB.spread hR hG hGR
  have hAR : A₀ ≤ R := fun x hx => (hB.mem_local.mp hx) R hR
  refine ⟨b₁ * b₂ * b₃, A₀.mul_mem (A₀.mul_mem hb₁A hb₂A) hb₃A,
    isUnitIn_mul_aux (isUnitIn_mul_aux hb₁R hb₂R) hb₃R, ?_, ?_⟩
  · intro g hg
    have hf0 : b₁ * b₂ * b₃ ≠ 0 := (isUnitIn_mul_aux (isUnitIn_mul_aux hb₁R hb₂R) hb₃R).2.1
    obtain ⟨n, hn⟩ := (hB.mem_away hb₃A hb₃R.2.1).mp (hb₃ hg)
    refine (hB.mem_away (A₀.mul_mem (A₀.mul_mem hb₁A hb₂A) hb₃A) hf0).mpr ⟨n, ?_⟩
    have : (b₁ * b₂ * b₃) ^ n * g = (b₁ * b₂) ^ n * (b₃ ^ n * g) := by ring
    rw [this]
    exact A₀.mul_mem (A₀.pow_mem (A₀.mul_mem hb₁A hb₂A) n) hn
  · intro R₂ hR₂ hfR₂
    have hAR₂ : A₀ ≤ R₂ := fun x hx => (hB.mem_local.mp hx) R₂ hR₂
    have h12 := isUnitIn_left_of_mul_aux hfR₂ (R₂.mul_mem (hAR₂ hb₁A) (hAR₂ hb₂A)) (hAR₂ hb₃A)
    have h1 := isUnitIn_left_of_mul_aux h12 (hAR₂ hb₁A) (hAR₂ hb₂A)
    have h2 := isUnitIn_left_of_mul_aux (by rw [mul_comm] at h12; exact h12) (hAR₂ hb₂A) (hAR₂ hb₁A)
    rw [hJ R₂ hR₂]
    have key : ∀ (U V : Set K) (b : K), _root_.Desingularization.LogRegularModels.IsUnitIn R₂ b → (∀ x ∈ U, b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A₀ V) →
        _root_.Desingularization.LogRegularModels.spanIn R₂ U ⊆ _root_.Desingularization.LogRegularModels.spanIn R₂ V := by
      intro U V b hb hUV
      intro x hx
      unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
      have hle : Submodule.span R₂ U ≤ Submodule.span R₂ V := by
        rw [Submodule.span_le]
        intro u hu
        have h1 : b * u ∈ _root_.Desingularization.LogRegularModels.spanIn R₂ V := spanIn_subset_of_le_aux hAR₂ V (hUV u hu)
        unfold _root_.Desingularization.LogRegularModels.spanIn at h1
        have h2 : u = (⟨b⁻¹, hb.2.2⟩ : R₂) • (b * u) := by
          rw [Subalgebra.smul_def]
          show u = b⁻¹ * (b * u)
          rw [← mul_assoc, inv_mul_cancel₀ hb.2.1, one_mul]
        rw [h2]
        exact Submodule.smul_mem _ _ h1
      exact hle hx
    exact Set.Subset.antisymm (key SC G b₁ h1 hb₁) (key G SC b₂ h2 hb₂)

private theorem dominated_eq_aux {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R R₂ R' : Subalgebra k K} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hR : R ∈ X) (hR₂ : R₂ ∈ X) (h1 : _root_.Desingularization.LogRegularModels.Dominates R' R) (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R₂) : R = R₂ := by
  obtain ⟨O, hO, hOR'⟩ := hB.val_ex hloc
  exact hvar.2 R hR R₂ hR₂ O hO ⟨h1.1.trans hOR'.1, h1.2.trans hOR'.2⟩ ⟨h2.1.trans hOR'.1, h2.2.trans hOR'.2⟩

private theorem pullback_eq_of_unique_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K}
    (hR : R ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) (huniq : ∀ R₂ ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R₂ → R₂ = R) :
    _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₂, hR₂, hd₂, hf⟩
    rw [huniq R₂ hR₂ hd₂] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, hd, hf⟩

private theorem mem_normalization_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {B : Subalgebra k K} {x : K} (hx : x ∈ B) : x ∈ _root_.Desingularization.LogRegularModels.normalization B := by
  unfold _root_.Desingularization.LogRegularModels.normalization
  apply Algebra.subset_adjoin
  show IsIntegral B x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : B))

private theorem spanIn_eq_singleton_of_div_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R' : Subalgebra k K} {G : Set K} {s : K} (hs : s ∈ G) (hs0 : s ≠ 0)
    (hdiv : ∀ g ∈ G, g / s ∈ R') : _root_.Desingularization.LogRegularModels.spanIn R' G = _root_.Desingularization.LogRegularModels.spanIn R' {s} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    refine Submodule.mem_span_singleton.mpr ⟨⟨g / s, hdiv g hg⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show g / s * s = g
    exact div_mul_cancel₀ g hs0
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span hs

private theorem laurentMonomial_add_aux {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

private theorem laurentMonomial_nsmul_aux {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero =>
    unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
    simp
  | succ n ih =>
    rw [succ_nsmul, laurentMonomial_add_aux, ih, pow_succ]

private theorem exists_log_coordinates_after_coordinate_blowup_aux (k : Type u) [Field k] [Desingularization.PerfectBaseField k] :
    Desingularization.WeakFactorization.MonomialTowers.CoordinateChart' k := by
  intro K _ _ X π C R R' Cd S T hX hC hR hCd hST hCR hR' hdom
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hE := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k
  obtain ⟨hvar, hπcoh, hπpr, -⟩ := hX
  obtain ⟨⟨hCcoh, -⟩, -⟩ := hC
  set G : Set K := (fun i => (Cd.e i : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c)) with hGdef
  have hGfin : G.Finite := (S.finite_toSet.image _).union (T.finite_toSet.image _)
  have heR : ∀ i, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := logCoordinates_mem_nonUnits Cd hCd
  have hyR : ∀ t, Cd.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro t
    rw [Cd.maxl]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span (Set.mem_union_right _ ⟨t, rfl⟩)
  have hGR : G ⊆ R := by
    rintro g (⟨i, -, rfl⟩ | ⟨t, -, rfl⟩)
    · exact (heR i).1
    · exact (hyR t).1
  obtain ⟨⟨s0, -, -, hs0aff, hXeq⟩, -⟩ := id hvar
  obtain ⟨A₀, hA₀s, hRA₀⟩ : ∃ A₀ ∈ s0, R ∈ _root_.Desingularization.LogRegularModels.spec A₀ := by
    have : R ∈ ⋃ A ∈ s0, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hR
    simpa using this
  have hA₀aff := hs0aff A₀ hA₀s
  have hA₀X : _root_.Desingularization.LogRegularModels.spec A₀ ⊆ X := fun R₂ h => hXeq ▸ Set.mem_iUnion₂.mpr ⟨A₀, hA₀s, h⟩
  obtain ⟨SC, hSCfin, -, -, hCSC⟩ := hCcoh A₀ hA₀aff hA₀X
  obtain ⟨f, hfA, hfR, hGaway, hCG⟩ := exists_away_generatedOn_aux hB hRA₀ hSCfin hGfin hGR hCSC hCR
  obtain ⟨hA₁aff, hA₁spec⟩ := hB.away_chart hA₀aff hfA hfR.2.1
  have hRA₁ : R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) := by rw [hA₁spec]; exact ⟨hRA₀, hfR⟩
  have hA₁X : _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) ⊆ X := by rw [hA₁spec]; exact fun R₂ h => hA₀X h.1
  obtain ⟨SP, hSPfin, hSPA, -, hπSP⟩ := hπcoh (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) hA₁aff hA₁X
  obtain ⟨s₁, hs₁A, hs₁R, a₀, hL⟩ := hE K π (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) R hA₁aff hRA₁ ⟨SP, hSPfin, hSPA, hπSP⟩ Cd
  obtain ⟨hAaff, hAspec⟩ := hB.away_chart hA₁aff hs₁A hs₁R.2.1
  have hRA : R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁) := by rw [hAspec]; exact ⟨hRA₁, hs₁R⟩
  have hAX : _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁) ⊆ X := by rw [hAspec]; exact fun R₂ h => hA₁X h.1
  have hAR : Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁ ≤ R := fun x hx => (hB.mem_local.mp hx) R hRA
  have hA₁A : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₁R : Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f ≤ R := hA₁A.trans hAR
  have hgen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁) C G := by
    refine ⟨fun g hg => hA₁A (hGaway hg), fun R₂ hR₂ => ?_⟩
    rw [hAspec] at hR₂
    have h2 := hR₂.1
    rw [hA₁spec] at h2
    exact hCG R₂ h2.1 h2.2
  obtain ⟨s, hsG, hs0, hR'chart⟩ := (hN.charts hvar hAX hgen).mp ⟨hR', hAR.trans hdom.1⟩
  have hR'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := ((hB.spec_iff).mp hR'chart).1
  have huniq : ∀ R₂ ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R₂ → R₂ = R :=
    fun R₂ hR₂ hd => (dominated_eq_aux hB hvar hR'loc hR hR₂ hdom hd).symm
  have hchartR' : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s₁) G s, x ∈ R' :=
    fun x hx => (hB.mem_local.mp hx) R' hR'chart
  have hGs : _root_.Desingularization.LogRegularModels.spanIn R' G = _root_.Desingularization.LogRegularModels.spanIn R' {s} := by
    refine spanIn_eq_singleton_of_div_aux hsG hs0 (fun g hg => hchartR' _ ?_)
    unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
    exact mem_normalization_aux (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩))
  have hpull : _root_.Desingularization.LogRegularModels.pullback X C R' = _root_.Desingularization.LogRegularModels.spanIn R' {s} := by
    rw [pullback_eq_of_unique_aux hR hdom huniq, hCR, spanIn_spanIn_of_le_aux hdom.1, hGs]
  obtain ⟨p, hp⟩ := hπpr R hR
  have hπR : π R ⊆ R := by
    rw [hπSP R hRA₁]
    exact spanIn_subset_self_aux (fun x hx => hA₁R (hSPA hx))
  have hpπ : p ∈ π R := by rw [hp]; unfold _root_.Desingularization.LogRegularModels.spanIn; exact Submodule.subset_span rfl
  have hpR : p ∈ R := hπR hpπ
  obtain ⟨-, -, -, -, -, -, ha₀Q, hsat, hrad⟩ := id hL
  set m := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e a₀ with hm
  have hmono : ∀ a ∈ Cd.Q, ∀ R₂ : Subalgebra k K, (∀ j, (Cd.e j : K) ∈ R₂) →
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e a ∈ R₂ := by
    intro a ha R₂ he
    refine laurentMonomial_mem Cd.e he a (fun j hj => ?_)
    exact absurd ((hCd a).mp ha j) (not_le.mpr hj)
  have hmR : m ∈ R := hmono a₀ ha₀Q R (fun j => (heR j).1)
  have hradR : _root_.Desingularization.LogRegularModels.radical R {p} = _root_.Desingularization.LogRegularModels.radical R {m} := by
    rw [← radical_spanIn_aux R {p}, ← hp]
    exact hrad R hRA
  have hself : ∀ x ∈ R, x ∈ _root_.Desingularization.LogRegularModels.radical R {x} := fun x hx =>
    ⟨hx, 1, by rw [pow_one]; unfold _root_.Desingularization.LogRegularModels.spanIn; exact Submodule.subset_span rfl⟩
  have hpm : p ∈ _root_.Desingularization.LogRegularModels.radical R {m} := hradR ▸ hself p hpR
  have hmp : m ∈ _root_.Desingularization.LogRegularModels.radical R {p} := hradR.symm ▸ hself m hmR
  have hsR' : s ∈ R' := hdom.1 (hGR hsG)
  have hπT : _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R' =
      _root_.Desingularization.LogRegularModels.spanIn R' {p * s} := by
    rw [pullback_eq_of_unique_aux hR hdom huniq]
    unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
    rw [spanIn_spanIn_of_le_aux hdom.1]
    refine spanIn_product_set_eq_singleton hdom.1 hp ?_
    rw [hCR, spanIn_spanIn_of_le_aux hdom.1, hGs]
  have hradT : _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R') =
      _root_.Desingularization.LogRegularModels.radical R' {m * s} := by
    rw [hπT, radical_spanIn_aux]
    exact radical_mul_eq_of_radical_mutual hdom.1 hsR' hpm hmp
  rcases hsG with ⟨i0, hi0, rfl⟩ | ⟨t0, ht0, rfl⟩
  · have hrad' : _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R') =
        _root_.Desingularization.LogRegularModels.radical R' {m} := by
      rw [hradT]
      refine radical_singleton_eq_of_pow_mem ⟨1, ?_⟩ ?_
      · rw [pow_one]
        unfold _root_.Desingularization.LogRegularModels.spanIn
        refine Submodule.mem_span_singleton.mpr ⟨⟨(Cd.e i0 : K), hsR'⟩, ?_⟩
        rw [Subalgebra.smul_def]; ring
      · have hsingle : (Pi.single i0 1 : Fin Cd.r → ℤ) ∈ Cd.Q := by
          refine (hCd _).mpr fun j => ?_
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Pi.single_apply, hj]
        obtain ⟨n, hn⟩ := hsat _ hsingle
        have heR' : ∀ j, (Cd.e j : K) ∈ R' := fun j => hdom.1 (heR j).1
        have hM := hmono _ hn R' heR'
        refine ⟨n + 1, ?_⟩
        have hsplit : m ^ (n + 1) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e (n • a₀ - Pi.single i0 1) * (m * (Cd.e i0 : K)) := by
          have h1 : m ^ n = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e (Pi.single i0 1) *
              Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e (n • a₀ - Pi.single i0 1) := by
            rw [hm, ← laurentMonomial_nsmul_aux, ← laurentMonomial_add_aux, add_sub_cancel]
          rw [pow_succ, h1, laurentMonomial_single]
          ring
        rw [hsplit]
        unfold _root_.Desingularization.LogRegularModels.spanIn
        refine Submodule.mem_span_singleton.mpr ⟨⟨_, hM⟩, ?_⟩
        rfl
    obtain ⟨Cd', i₀, ζ, fe, fy, ue, uy, h1, h2, h3, h4⟩ :=
      coordinate_change_of_blowup_by_log_coordinate k hL hCd S T i0 hi0 heR hdom hR'chart hrad'
    obtain ⟨hue, huy, hE', hY', rest⟩ := h4
    refine ⟨Cd', _, i₀, ζ, fe, fy, ue, uy, h1, hpull, h2, h3, hue, huy, fun i => ?_, fun t => ?_, rest⟩
    · have hh := hE' i
      rcases hfe : fe i with _ | i' <;> simp only [hfe] at hh ⊢ <;> exact hh
    · have hh := hY' t
      rcases hfy : fy t with _ | (i' | t') <;> simp only [hfy] at hh ⊢ <;> exact hh
  · obtain ⟨Cd', i₀, ζ, fe, fy, ue, uy, h1, h2, h3, h4⟩ :=
      coordinate_change_of_blowup_by_free_coordinate k hL hCd S T t0 ht0 hs0 heR hyR hdom hR'chart hradT
    obtain ⟨hue, huy, hE', hY', rest⟩ := h4
    refine ⟨Cd', _, i₀, ζ, fe, fy, ue, uy, h1, hpull, h2, h3, hue, huy, fun i => ?_, fun t => ?_, rest⟩
    · have hh := hE' i
      rcases hfe : fe i with _ | i' <;> simp only [hfe] at hh ⊢ <;> exact hh
    · have hh := hY' t
      rcases hfy : fy t with _ | (i' | t') <;> simp only [hfy] at hh ⊢ <;> exact hh

theorem exists_log_coordinates_after_coordinate_blowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.MonomialTowers.CoordinateChart' k := by
  exact exists_log_coordinates_after_coordinate_blowup_aux k

end Desingularization.WeakFactorization.LogChartChanges
