import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControlProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.LogResolution.LocallyPrincipalBlowup
namespace PrincipalSumCases
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_powIdeal {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ J R) (n : ℕ) : (1 : K) ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal J n R := by
  have h1 : (1 : K) ∈ Submodule.span R (J R) := Submodule.subset_span h
  have h2 := Submodule.pow_mem_pow _ h1 n
  rw [one_pow] at h2
  exact h2

private theorem pis_span_singleton_pow (R : Subalgebra k K) (g : K) (n : ℕ) :
    (Submodule.span R {g} : Submodule R K) ^ n = Submodule.span R {g ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem isPrincipalAt_powIdeal {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R) (n : ℕ) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.BallPresentations.powIdeal J n) R := by
  unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨g ^ n, ?_⟩
  show ((Submodule.span R (J R) ^ n : Submodule R K) : Set K) = ((Submodule.span R {g ^ n} : Submodule R K) : Set K)
  rw [hg, ← pis_span_singleton_pow]
  simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

private theorem pis_mul_le_mul {R : Subalgebra k K} {I I' J J' : Submodule R K} (h1 : I ≤ I') (h2 : J ≤ J') :
    I * J ≤ I' * J' :=
  Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul (h1 ha) (h2 hb)

theorem submodule_pow_le_pow {R : Subalgebra k K} {I J : Submodule R K} (h : I ≤ J) : ∀ n : ℕ, I ^ n ≤ J ^ n := by
  intro n
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ n ih => rw [pow_succ, pow_succ]; exact pis_mul_le_mul ih h

theorem span_le_one_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Submodule.span R S ≤ 1 := by
  rw [Submodule.span_le]
  intro x hx
  exact Submodule.mem_one.mpr ⟨⟨x, h hx⟩, rfl⟩

theorem spanIn_union_eq_left {R : Subalgebra k K} {A B : Set K} (hA : _root_.Desingularization.LogRegularModels.spanIn R A = A) (hB : B ⊆ A) :
    _root_.Desingularization.LogRegularModels.spanIn R (A ∪ B) = A := by
  rw [Set.union_eq_left.mpr hB, hA]

theorem spanIn_union_eq_right {R : Subalgebra k K} {A B : Set K} (hB : _root_.Desingularization.LogRegularModels.spanIn R B = B) (hA : A ⊆ B) :
    _root_.Desingularization.LogRegularModels.spanIn R (A ∪ B) = B := by
  rw [Set.union_eq_right.mpr hA, hB]

theorem spanIn_spanIn {R : Subalgebra k K} (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem spanIn_powIdeal {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (n : ℕ) : _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.powIdeal J n R) = Desingularization.SemistableReduction.BallPresentations.powIdeal J n R := by
  simp only [Desingularization.LogRegularModels.spanIn, Desingularization.SemistableReduction.BallPresentations.powIdeal, Submodule.span_eq]

theorem subset_or_subset_of_spanIn_union_principal {R : Subalgebra k K} {A B : Set K} {g : K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hA : _root_.Desingularization.LogRegularModels.spanIn R A = A)
    (hB : _root_.Desingularization.LogRegularModels.spanIn R B = B) (h : _root_.Desingularization.LogRegularModels.spanIn R (A ∪ B) = _root_.Desingularization.LogRegularModels.spanIn R {g}) : A ⊆ B ∨ B ⊆ A := by
  have e : ∀ (t : R) (y : K), t • y = (t : K) * y := fun _ _ => rfl
  have hAs : ∀ x, x ∈ Submodule.span R A → x ∈ A := fun x hx => by rw [← hA]; exact hx
  have hBs : ∀ x, x ∈ Submodule.span R B → x ∈ B := fun x hx => by rw [← hB]; exact hx
  have hS : Submodule.span R (A ∪ B) = Submodule.span R {g} := SetLike.coe_injective h
  have hg : g ∈ Submodule.span R (A ∪ B) := by rw [hS]; exact Submodule.mem_span_singleton_self g
  rw [Submodule.span_union, Submodule.mem_sup] at hg
  obtain ⟨a, ha, b, hb, hab⟩ := hg
  have toG : ∀ x, x ∈ Submodule.span R A ⊔ Submodule.span R B → ∃ r : R, r • g = x := fun x hx => by
    rw [← Submodule.span_union, hS] at hx; exact Submodule.mem_span_singleton.mp hx
  obtain ⟨r, hr⟩ := toG a (Submodule.mem_sup_left ha)
  obtain ⟨s, hs⟩ := toG b (Submodule.mem_sup_right hb)
  by_cases hg0 : g = 0
  · left
    intro x hx
    obtain ⟨t, ht⟩ := toG x (Submodule.mem_sup_left (Submodule.subset_span hx))
    rw [← ht, hg0, smul_zero]
    exact hBs 0 (Submodule.zero_mem _)
  · have hrs : (r : K) + (s : K) = 1 := by
      apply mul_right_cancel₀ hg0
      rw [one_mul, add_mul, ← e, ← e, hr, hs, hab]
    rcases hR (r : K) r.2 with ⟨-, hr0, hrinv⟩ | ⟨-, hs0, hsinv⟩
    · right
      have hgA : g ∈ Submodule.span R A := by
        have hu : ((⟨(r : K)⁻¹, hrinv⟩ : R) * r) = 1 := Subtype.ext (inv_mul_cancel₀ hr0)
        have := Submodule.smul_mem (Submodule.span R A) (⟨(r : K)⁻¹, hrinv⟩ : R) ha
        rwa [← hr, smul_smul, hu, one_smul] at this
      intro x hx
      obtain ⟨t, ht⟩ := toG x (Submodule.mem_sup_right (Submodule.subset_span hx))
      rw [← ht]
      exact hAs _ (Submodule.smul_mem _ t hgA)
    · left
      have hsK : (1 : K) - r = s := by linear_combination (-1 : K) * hrs
      rw [hsK] at hs0 hsinv
      have hgB : g ∈ Submodule.span R B := by
        have hu : ((⟨(s : K)⁻¹, hsinv⟩ : R) * s) = 1 := Subtype.ext (inv_mul_cancel₀ hs0)
        have := Submodule.smul_mem (Submodule.span R B) (⟨(s : K)⁻¹, hsinv⟩ : R) hb
        rwa [← hs, smul_smul, hu, one_smul] at this
      intro x hx
      obtain ⟨t, ht⟩ := toG x (Submodule.mem_sup_left (Submodule.subset_span hx))
      rw [← ht]
      exact hBs _ (Submodule.smul_mem _ t hgB)

theorem mulIdeal_eq_span_mul (I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  show ((Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} : Submodule R K) : Set K) = _
  rw [Submodule.span_mul_span]
  congr 2
  ext x
  rw [Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨a, ha, b, hb, rfl⟩

theorem addIdeal_pow_mulIdeal_eq_of_pow_le {π σ a : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {N c : ℕ} (haR : a R ⊆ R)
    (hσπ : Desingularization.SemistableReduction.BallPresentations.powIdeal σ N R ⊆ π R) :
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal π c) (Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ (c * N))) R = Desingularization.SemistableReduction.BallPresentations.powIdeal π c R := by
  have hsub : Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ (c * N)) R ⊆ Desingularization.SemistableReduction.BallPresentations.powIdeal π c R := by
    rw [mulIdeal_eq_span_mul]
    have hσ : Submodule.span R (σ R) ^ N ≤ Submodule.span R (π R) := by
      intro x hx; exact Submodule.subset_span (hσπ hx)
    have h1 : Submodule.span R (Desingularization.SemistableReduction.BallPresentations.powIdeal σ (c * N) R) = Submodule.span R (σ R) ^ (c * N) :=
      Submodule.span_eq _
    have h2 : Submodule.span R (a R) ≤ 1 := span_le_one_of_subset haR
    have h3 : Submodule.span R (a R) * Submodule.span R (σ R) ^ (c * N) ≤ Submodule.span R (π R) ^ c := by
      calc Submodule.span R (a R) * Submodule.span R (σ R) ^ (c * N)
          ≤ 1 * Submodule.span R (σ R) ^ (c * N) := pis_mul_le_mul h2 le_rfl
        _ = (Submodule.span R (σ R) ^ N) ^ c := by rw [one_mul, mul_comm c N, pow_mul]
        _ ≤ Submodule.span R (π R) ^ c := submodule_pow_le_pow hσ c
    intro x hx
    rw [h1] at hx
    exact h3 hx
  exact spanIn_union_eq_left (spanIn_powIdeal (J := π) c) hsub

theorem addIdeal_pow_mulIdeal_eq_mulIdeal_of_pow_le {π σ a : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {N M₀ : ℕ} (hσR : σ R ⊆ R)
    (hπσ : π R ⊆ Desingularization.SemistableReduction.BallPresentations.powIdeal σ (2 * N) R) (hM : Desingularization.SemistableReduction.BallPresentations.powIdeal π M₀ R ⊆ a R) :
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal π (2 * M₀ + 1)) (Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N))) R =
      Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N)) R := by
  have hσ1 : Submodule.span R (σ R) ≤ 1 := span_le_one_of_subset hσR
  have hπ : Submodule.span R (π R) ≤ Submodule.span R (σ R) ^ (2 * N) := by
    rw [Submodule.span_le]; exact hπσ
  have hπa : Submodule.span R (π R) ^ M₀ ≤ Submodule.span R (a R) := by
    intro x hx; exact Submodule.subset_span (hM hx)
  have hσN : Submodule.span R (σ R) ^ N ≤ 1 := by
    have := submodule_pow_le_pow hσ1 N
    rwa [one_pow] at this
  have hkey : Submodule.span R (π R) ^ (2 * M₀ + 1) ≤
      Submodule.span R (a R) * Submodule.span R (σ R) ^ ((2 * M₀ + 1) * N) := by
    calc Submodule.span R (π R) ^ (2 * M₀ + 1)
        = Submodule.span R (π R) ^ M₀ * Submodule.span R (π R) ^ (M₀ + 1) := by
          rw [← pow_add, show M₀ + (M₀ + 1) = 2 * M₀ + 1 by omega]
      _ ≤ Submodule.span R (a R) * (Submodule.span R (σ R) ^ (2 * N)) ^ (M₀ + 1) :=
          pis_mul_le_mul hπa (submodule_pow_le_pow hπ _)
      _ = Submodule.span R (a R) * (Submodule.span R (σ R) ^ ((2 * M₀ + 1) * N) * Submodule.span R (σ R) ^ N) := by
          rw [← pow_mul, ← pow_add, show 2 * N * (M₀ + 1) = (2 * M₀ + 1) * N + N by ring]
      _ ≤ Submodule.span R (a R) * (Submodule.span R (σ R) ^ ((2 * M₀ + 1) * N) * 1) :=
          pis_mul_le_mul le_rfl (pis_mul_le_mul le_rfl hσN)
      _ = Submodule.span R (a R) * Submodule.span R (σ R) ^ ((2 * M₀ + 1) * N) := by rw [mul_one]
  have hsub : Desingularization.SemistableReduction.BallPresentations.powIdeal π (2 * M₀ + 1) R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N)) R := by
    rw [mulIdeal_eq_span_mul]
    have h1 : Submodule.span R (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N) R) = Submodule.span R (σ R) ^ ((2 * M₀ + 1) * N) :=
      Submodule.span_eq _
    rw [h1]
    intro x hx
    exact hkey hx
  have hB : Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N)) R) =
      Desingularization.SemistableReduction.BallPresentations.mulIdeal a (Desingularization.SemistableReduction.BallPresentations.powIdeal σ ((2 * M₀ + 1) * N)) R := by
    rw [mulIdeal_eq_span_mul]
    simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_eq]
  exact spanIn_union_eq_right hB hsub

theorem monomials_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  simp only [Desingularization.LogRegularModels.monomials, h]

theorem mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  simp only [Desingularization.LogRegularModels.monomials, Set.mem_ofPred_eq] at hm hm' ⊢
  obtain ⟨hmR, hm0, hmπ⟩ := hm
  obtain ⟨hm'R, hm'0, hm'π⟩ := hm'
  refine ⟨R.mul_mem hmR hm'R, mul_ne_zero hm0 hm'0, ?_⟩
  intro f hf
  obtain ⟨hfR, n, hn⟩ := hmπ hf
  obtain ⟨-, n', hn'⟩ := hm'π hf
  have hn1 : f ^ n ∈ Submodule.span R {m} := hn
  have hn2 : f ^ n' ∈ Submodule.span R {m'} := hn'
  have h3 : f ^ (n + n') ∈ Submodule.span R {m} * Submodule.span R {m'} := by
    rw [pow_add]; exact Submodule.mul_mem_mul hn1 hn2
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton] at h3
  exact ⟨hfR, n + n', h3⟩

private theorem pis_mem_spanIn {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) :
    x ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span h

theorem integralClosure_spanIn_union_of_monomial (hIc : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {P C a : Set K} {m₁ m₂ : K}
    (hP : P = _root_.Desingularization.LogRegularModels.spanIn R {m₁}) (hC : C = _root_.Desingularization.LogRegularModels.spanIn R {m₂})
    (hmono : _root_.Desingularization.LogRegularModels.integralClosureIdeal R a = _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.integralClosureIdeal R a ∩ _root_.Desingularization.LogRegularModels.monomials π R)) :
    _root_.Desingularization.LogRegularModels.integralClosureIdeal R (_root_.Desingularization.LogRegularModels.spanIn R (P ∪ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ x ∈ a, ∃ y ∈ C, f = x * y})) =
      _root_.Desingularization.LogRegularModels.integralClosureIdeal R ({m₁} ∪ (fun t => m₂ * t) '' (_root_.Desingularization.LogRegularModels.integralClosureIdeal R a ∩ _root_.Desingularization.LogRegularModels.monomials π R)) := by
  subst hP hC
  have cl : ∀ {I : Set K} {x : K}, x ∈ I → x ∈ Desingularization.LogRegularModels.integralClosureIdeal R I :=
    fun hx => (hIc.span).2.2.1 (pis_mem_spanIn hx)
  have cl2 : ∀ {I : Set K} {x : K}, x ∈ Desingularization.LogRegularModels.spanIn R I → x ∈ Desingularization.LogRegularModels.integralClosureIdeal R I :=
    fun hx => (hIc.span).2.2.1 hx
  apply Set.Subset.antisymm
  · apply hIc.mono le_rfl
    intro z hz
    apply cl2
    have hLT : Submodule.span R (Desingularization.LogRegularModels.spanIn R {m₁} ∪ Desingularization.LogRegularModels.spanIn R {f | ∃ x ∈ a, ∃ y ∈ Desingularization.LogRegularModels.spanIn R {m₂}, f = x * y}) ≤
        Submodule.span R ({m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogRegularModels.integralClosureIdeal R a ∩ Desingularization.LogRegularModels.monomials π R)) := by
      rw [Submodule.span_le]
      rintro w (hw | hw)
      · have hw' : w ∈ Submodule.span R {m₁} := hw
        exact Submodule.span_mono Set.subset_union_left hw'
      · have hDT : Submodule.span R {f | ∃ x ∈ a, ∃ y ∈ Desingularization.LogRegularModels.spanIn R {m₂}, f = x * y} ≤
            Submodule.span R ({m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogRegularModels.integralClosureIdeal R a ∩ Desingularization.LogRegularModels.monomials π R)) := by
          rw [Submodule.span_le]
          rintro f ⟨x, hx, y, hy, rfl⟩
          have hy' : y ∈ Submodule.span R {m₂} := hy
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy'
          have hx' : x ∈ Submodule.span R (Desingularization.LogRegularModels.integralClosureIdeal R a ∩ Desingularization.LogRegularModels.monomials π R) := by
            have := cl hx
            rw [hmono] at this
            exact this
          have hmx : m₂ * x ∈ Submodule.span R ({m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogRegularModels.integralClosureIdeal R a ∩ Desingularization.LogRegularModels.monomials π R)) := by
            have h1 := Submodule.mem_map_of_mem (f := LinearMap.mulLeft R m₂) hx'
            rw [← Submodule.span_image] at h1
            have hf : ⇑(LinearMap.mulLeft R m₂) = fun t => m₂ * t := by
              funext t; exact LinearMap.mulLeft_apply R m₂ t
            rw [hf] at h1
            exact Submodule.span_mono Set.subset_union_right h1
          rw [mul_smul_comm, mul_comm x m₂]
          exact Submodule.smul_mem _ r hmx
        have hw' : w ∈ Submodule.span R {f | ∃ x ∈ a, ∃ y ∈ Desingularization.LogRegularModels.spanIn R {m₂}, f = x * y} := hw
        exact hDT hw'
    exact hLT hz
  · apply hIc.mono le_rfl
    intro z hz
    rcases hz with hz | ⟨t, ⟨ht, -⟩, rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      apply cl
      apply pis_mem_spanIn
      exact Set.mem_union_left _ (pis_mem_spanIn (Set.mem_singleton _))
    · show m₂ * t ∈ _
      have hm2 : m₂ ∈ Desingularization.LogRegularModels.integralClosureIdeal R {m₂} := cl (Set.mem_singleton _)
      have h1 := hIc.mul ht hm2
      rw [mul_comm m₂ t]
      refine hIc.mono le_rfl ?_ h1
      intro w hw
      apply cl
      open Pointwise in
      have hw' : w ∈ Submodule.span R (a * {m₂}) := by
        rw [← Submodule.span_mul_span]; exact hw
      apply pis_mem_spanIn
      apply Set.mem_union_right
      open Pointwise in
      have hsub : Submodule.span R (a * {m₂}) ≤ Submodule.span R {f | ∃ x ∈ a, ∃ y ∈ Desingularization.LogRegularModels.spanIn R {m₂}, f = x * y} := by
        apply Submodule.span_mono
        intro f hf
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hf
        rw [Set.mem_singleton_iff] at hy
        subst hy
        simp only [Set.mem_ofPred_eq]
        exact ⟨x, hx, y, pis_mem_spanIn (Set.mem_singleton _), rfl⟩
      exact hsub hw'

theorem insert_mul_image_subset_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a : Set K} {m₁ m₂ : K} (h1 : m₁ ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (h2 : m₂ ∈ _root_.Desingularization.LogRegularModels.monomials π R) : {m₁} ∪ (fun t => m₂ * t) '' (_root_.Desingularization.LogRegularModels.integralClosureIdeal R a ∩ _root_.Desingularization.LogRegularModels.monomials π R) ⊆ _root_.Desingularization.LogRegularModels.monomials π R := by
  rintro x (hx | ⟨t, ⟨-, ht⟩, rfl⟩)
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact h1
  · exact mul_mem_monomials h2 ht

theorem isPrincipalAt_congr {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ↔ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J' R := by
  simp only [Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt, h]

theorem isLogRegular_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.IsLogRegular π R ↔ _root_.Desingularization.LogRegularModels.IsLogRegular π' R := by
  simp only [Desingularization.LogRegularModels.IsLogRegular, h]

end PrincipalSumCases
end Desingularization.LogResolution.LocallyPrincipalBlowup
