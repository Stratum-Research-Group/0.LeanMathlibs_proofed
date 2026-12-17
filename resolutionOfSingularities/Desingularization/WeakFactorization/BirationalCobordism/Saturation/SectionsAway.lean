import Desingularization.WeakFactorization.BirationalCobordism.Saturation.QuotientSaturated
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism
universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_section_of_isProductOfSections {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {h : L}
    (hP : IsProductOfSections i z V E n d e h) : ∃ H : K, H ≠ 0 ∧ h = i H * z ^ e ∧
      H ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d e) ∧ e ≤ n * d := by
  obtain ⟨a, ha, hsum, g, hg, hg0, rfl⟩ := hP
  refine ⟨∏ l, g l, Finset.prod_ne_zero_iff.mpr (fun l _ => hg0 l), ?_, ?_, ?_⟩
  · rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum, hsum]
  · show (∏ l, g l) ∈ V ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, (∏ l, g l) ∈ coefficientPower E n d e R
    refine ⟨Subalgebra.prod_mem V (fun l _ => (hg l).1), fun R hR => ?_⟩
    exact Submodule.subset_span ⟨a, ha, hsum, g, fun l => (hg l).2 R hR, rfl⟩
  · rw [← hsum]
    calc ∑ l, a l ≤ ∑ _l : Fin d, n := Finset.sum_le_sum (fun l _ => ha l)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem isUnitIn_of_le {R1 R2 : Subalgebra k L} (hle : R1 ≤ R2) {x : L} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R1 x) : _root_.Desingularization.LogRegularModels.IsUnitIn R2 x := by
  obtain ⟨h1, h2, h3⟩ := hu
  exact ⟨hle h1, h2, hle h3⟩

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx3 hy3

theorem isUnitIn_left_of_mul {R : Subalgebra k L} {x y : L} (hx : x ∈ R) (hy : y ∈ R) (hxy : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, hxy0, hxyinv⟩ := hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨hx, hx0, ?_⟩
  have heq : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [heq]
  exact R.mul_mem hy hxyinv

theorem span_singleton_eq_of_mul {R : Subalgebra k L} {a b c c' : L} (hc : c ∈ R) (hc' : c' ∈ R) (h1 : a = c * b)
    (h2 : b = c' * a) : _root_.Desingularization.LogRegularModels.spanIn R {a} = _root_.Desingularization.LogRegularModels.spanIn R {b} := by
  have key : ∀ {u v w : L}, w ∈ R → u = w * v → Submodule.span R {u} ≤ Submodule.span R {v} := by
    intro u v w hw huv
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hsmul : u = (⟨w, hw⟩ : R) • v := by rw [Subalgebra.smul_def]; exact huv
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [le_antisymm (key hc h1) (key hc' h2)]

end

variable (k : Type u) [Field k]

theorem le_away {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (f : K) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem exists_pow_mul_mem_sections_of_away {K : Type u} [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {g : K} (hg : g ∈ V) (hg0 : g ≠ 0) {x : K}
    (hx : x ∈ Desingularization.WeakFactorization.BirationalCobordism.sections (Desingularization.SemistableReduction.BirationalAlgebra.away V g) J) : ∃ N : ℕ, g ^ N * x ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V J := by
  obtain ⟨S, -, hSV, -, hJS⟩ := hJ V hV hVY
  obtain ⟨hxW, hxJ⟩ := hx
  
  have hsm : ∀ {c : K}, c ∈ V → ∀ {y : K}, y ∈ Submodule.span V S → c * y ∈ Submodule.span V S := by
    intro c hc y hy
    have := Submodule.smul_mem _ (⟨c, hc⟩ : V) hy
    rwa [Subalgebra.smul_def] at this
  
  have hden : ∀ w ∈ Desingularization.SemistableReduction.BirationalAlgebra.away V g, ∃ m : ℕ, g ^ m * w ∈ V := by
    intro w hw
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with hw | hw
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hw⟩
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hg0]; exact V.one_mem⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact V.algebraMap_mem r⟩
    | add u v _ _ hu hv =>
      obtain ⟨m, hm⟩ := hu
      obtain ⟨m', hm'⟩ := hv
      refine ⟨m + m', ?_⟩
      have e : g ^ (m + m') * (u + v) = g ^ m' * (g ^ m * u) + g ^ m * (g ^ m' * v) := by ring
      rw [e]
      exact V.add_mem (V.mul_mem (V.pow_mem hg _) hm) (V.mul_mem (V.pow_mem hg _) hm')
    | mul u v _ _ hu hv =>
      obtain ⟨m, hm⟩ := hu
      obtain ⟨m', hm'⟩ := hv
      refine ⟨m + m', ?_⟩
      have e : g ^ (m + m') * (u * v) = (g ^ m * u) * (g ^ m' * v) := by ring
      rw [e]
      exact V.mul_mem hm hm'
  
  have hxspan : x ∈ _root_.Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.BirationalAlgebra.away V g) S := by
    rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_forall_mem_spec]
    intro R hR
    have hRV := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away hg hg0 hR).1
    rw [← hJS R hRV]
    exact hxJ R hR
  
  have hpow : ∀ y : K, y ∈ Submodule.span (Desingularization.SemistableReduction.BirationalAlgebra.away V g) S →
      ∃ N : ℕ, g ^ N * y ∈ Submodule.span V S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem s hs => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hs⟩
    | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
    | add u v _ _ hu hv =>
      obtain ⟨N, hN⟩ := hu
      obtain ⟨N', hN'⟩ := hv
      refine ⟨N + N', ?_⟩
      have e : g ^ (N + N') * (u + v) = g ^ N' * (g ^ N * u) + g ^ N * (g ^ N' * v) := by ring
      rw [e]
      exact Submodule.add_mem _ (hsm (V.pow_mem hg _) hN) (hsm (V.pow_mem hg _) hN')
    | smul w u _ hu =>
      obtain ⟨N, hN⟩ := hu
      obtain ⟨m, hm⟩ := hden w w.2
      refine ⟨m + N, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul]
      have e : g ^ (m + N) * ((w : K) * u) = (g ^ m * w) * (g ^ N * u) := by ring
      rw [e]
      exact hsm hm hN
  obtain ⟨N, hN⟩ := hpow x hxspan
  
  have hspanV : ∀ y : K, y ∈ Submodule.span V S → y ∈ V := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem s hs => exact hSV hs
    | zero => exact V.zero_mem
    | add u v _ _ hu hv => exact V.add_mem hu hv
    | smul r u _ hu => rw [Subalgebra.smul_def]; exact V.mul_mem r.2 hu
  have hN' : g ^ N * x ∈ _root_.Desingularization.LogRegularModels.spanIn V S := hN
  rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_forall_mem_spec] at hN'
  refine ⟨N, show g ^ N * x ∈ V ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, g ^ N * x ∈ J R from ⟨hspanV _ hN, fun R hR => ?_⟩⟩
  rw [hJS R hR]
  exact hN' R hR

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
