import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePullbackStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

theorem exists_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, r a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons (a := a) h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', hr⟩ := exists_of_forall₂_of_mem_right t b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_of_mem {R : Subalgebra vk.integer K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ span R S :=
  Submodule.subset_span h

theorem zero_mem_span {R : Subalgebra vk.integer K} {S : Set K} : (0 : K) ∈ span R S :=
  (Submodule.span R S).zero_mem

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m x : K} : x ∈ span R {m} ↔ ∃ a ∈ R, x = a * m := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mul_mem_radical_singleton {R : Subalgebra vk.integer K} {m x r : K} (hx : x ∈ radical R {m}) (hr : r ∈ R) : r * x ∈ radical R {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  obtain ⟨a, ha, e⟩ := mem_span_singleton.1 hn
  exact mem_span_singleton.2 ⟨r ^ n * a, R.mul_mem (R.pow_mem hr n) ha, by rw [mul_pow, e]; ring⟩

theorem mem_radical_singleton_iff {R : Subalgebra vk.integer K} {m z : K} (hm : m ∈ R) (hz : z ∈ R) :
    z ∈ radical R {m} ↔ (⟨z, hz⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨-, n, hn⟩
    obtain ⟨a, ha, e⟩ := mem_span_singleton.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, ?_⟩⟩
    apply Subtype.ext
    simp [e]
  · rintro ⟨n, hn⟩
    obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hz, n, mem_span_singleton.2 ⟨a, a.2, ?_⟩⟩
    have := congrArg Subtype.val e
    simpa using this.symm

theorem add_mem_radical_singleton {R : Subalgebra vk.integer K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radical R {m}) (hy : y ∈ radical R {m}) :
    x + y ∈ radical R {m} := by
  have hx' := (mem_radical_singleton_iff hm hx.1).1 hx
  have hy' := (mem_radical_singleton_iff hm hy.1).1 hy
  rw [mem_radical_singleton_iff hm (R.add_mem hx.1 hy.1)]
  exact add_mem hx' hy'

theorem zero_mem_radical_singleton {R : Subalgebra vk.integer K} {m : K} : (0 : K) ∈ radical R {m} :=
  ⟨R.zero_mem, 1, by rw [pow_one]; exact zero_mem_span⟩

theorem span_subset_radical_singleton {R : Subalgebra vk.integer K} {m : K} {S : Set K} (hm : m ∈ R) (hS : ∀ y ∈ S, y ∈ radical R {m}) :
    span R S ⊆ radical R {m} := by
  intro x hx
  unfold span at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact zero_mem_radical_singleton
  | add y z _ _ hy hz => exact add_mem_radical_singleton hm hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mul_mem_radical_singleton hy a.2

theorem radical_span_singleton {R : Subalgebra vk.integer K} {m : K} : radical R (span R {m}) = radical R {m} := by
  unfold radical
  have : span R (span R {m}) = span R {m} := by
    unfold span
    exact congrArg SetLike.coe (Submodule.span_eq _)
  rw [this]
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_span_image_of_mem_span_comap (i : K →ₐ[k] K') {O : Subalgebra vk.integer K'} {I : Set K} {x : K} (hx : x ∈ span (O.comap (i.restrictScalars vk.integer)) I) :
    i x ∈ span O (i '' I) := by
  unfold span at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have ha : i (a : K) ∈ O := a.2
      have h2 : (⟨i a, ha⟩ : O) • i y ∈ Submodule.span O (i '' I) := Submodule.smul_mem _ _ hy
      rwa [Subalgebra.smul_def, smul_eq_mul] at h2

theorem apply_mem_integralClosureIdeal_image (hI : IntegralClosureOfIdealProperties vk) (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R.map (i.restrictScalars vk.integer) ≤ R')
    {I : Set K} {f : K} (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) : i f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (i '' I) := by
  rw [hI.val] at hf ⊢
  intro O' hO' hRO'
  have hO : IsValuationSubalgebra (O'.comap (i.restrictScalars vk.integer)) := fun x => by
    rcases hO' (i x) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [Subalgebra.mem_comap, map_inv₀]; exact h)
  have hRO : R ≤ O'.comap (i.restrictScalars vk.integer) := fun x hx => hRO' (hR ⟨x, hx, rfl⟩)
  exact apply_mem_span_image_of_mem_span_comap i (hf _ hO hRO)
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem isHomogeneous_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A.F.G f → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [Pi.single_apply, hb])]
    simp
  rwa [map_one, one_mul, hp] at h
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePullbackStableIdeals
