import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralTransfer
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization

theorem exists_maximal_algebraicIndependent {T P : Type*} [CommRing T] [CommRing P] [Algebra T P] (R : Set P) (D : ℕ)
    (H : ∀ f : Fin (D + 1) → R, ¬ LinearIndependent T (fun i => (f i : P))) :
    ∃ (d : ℕ) (e : Fin d → R), LinearIndependent T (fun i => (e i : P)) ∧
      ∀ r ∈ R, ∃ (c0 : T) (c : Fin d → T), c0 ≠ 0 ∧ c0 • r = ∑ i, c i • (e i : P) := by
  classical
  let S : ℕ → Prop := fun n => ∃ f : Fin n → R, LinearIndependent T (fun i => (f i : P))
  have hS0 : S 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  have hbd : ∀ n, S n → n ≤ D := by
    intro n ⟨f, hf⟩
    by_contra hc
    push Not at hc
    exact H (fun i => f (Fin.castLE hc i)) (hf.comp _ (Fin.castLE_injective _))
  let d := Nat.findGreatest S D
  have hd : S d := Nat.findGreatest_spec (P := S) (Nat.zero_le D) hS0
  have hd1 : ¬ S (d + 1) := by
    intro h
    have := hbd _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self d) this h
  obtain ⟨e, he⟩ := hd
  refine ⟨d, e, he, fun r hr => ?_⟩
  have hn : ¬ LinearIndependent T (fun i => ((Fin.snoc e ⟨r, hr⟩ : Fin (d + 1) → R) i : P)) :=
    fun h => hd1 ⟨_, h⟩
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨g, hg, i0, hi0⟩ := hn
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  by_cases hl : g (Fin.last d) = 0
  · exfalso
    rw [hl, zero_smul, add_zero] at hg
    have := Fintype.linearIndependent_iff.1 he _ hg
    rcases Fin.eq_castSucc_or_eq_last i0 with ⟨j, rfl⟩ | rfl
    · exact hi0 (this j)
    · exact hi0 hl
  · refine ⟨g (Fin.last d), fun i => - g (Fin.castSucc i), hl, ?_⟩
    rw [eq_neg_of_add_eq_zero_right hg, ← Finset.sum_neg_distrib]
    simp [neg_smul]

theorem fg_of_noetherNormalization {k₀ P : Type*} [Field k₀] [CommRing P] [IsDomain P] [Algebra k₀ P] {m d : ℕ}
    (R : Subalgebra k₀ P) (w : Fin m → P) (hwR : ∀ i, w i ∈ R) (e0 : Fin d → P) (δ : P)
    (hδ : δ ∈ Algebra.adjoin k₀ (Set.range w)) (hδ0 : δ ≠ 0)
    (hkey : ∀ r ∈ R, δ * r ∈ Submodule.span (Algebra.adjoin k₀ (Set.range w)) (Set.range e0)) :
    ∃ (s : ℕ) (b : Fin s → P), (∀ i, b i ∈ R) ∧
      ∀ f ∈ R, f ∈ Submodule.span (Algebra.adjoin k₀ (Set.range w)) (Set.range b) := by
  classical
  let T0 := Algebra.adjoin k₀ (Set.range w)
  have : Algebra.FiniteType k₀ T0 :=
    (Subalgebra.fg_iff_finiteType T0).1 ⟨(Set.finite_range w).toFinset, by simp [T0]⟩
  have : IsNoetherianRing T0 := Algebra.FiniteType.isNoetherianRing k₀ T0
  have hT0R : T0 ≤ R := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hwR i
  let Rm : Submodule T0 P :=
    { carrier := R, add_mem' := fun ha hb => R.add_mem ha hb, zero_mem' := R.zero_mem,
      smul_mem' := fun c x hx => by
        rw [Subalgebra.smul_def]; exact R.mul_mem (hT0R c.2) hx }
  let N0 := Submodule.span T0 (Set.range e0)
  have hN0 : IsNoetherian T0 N0 :=
    isNoetherian_of_fg_of_noetherian N0 (Submodule.fg_span (Set.finite_range e0))
  let δw : T0 := ⟨δ, hδ⟩
  let μ : P →ₗ[T0] P := LinearMap.lsmul T0 P δw
  have hμ : Function.Injective μ := by
    intro x y h
    have h' : δ * x = δ * y := by simpa [μ, δw, Subalgebra.smul_def] using h
    exact mul_left_cancel₀ hδ0 h'
  have hle : Rm.map μ ≤ N0 := by
    rintro _ ⟨r, hr, rfl⟩
    have := hkey r hr
    simpa [μ, δw, Subalgebra.smul_def] using this
  have hfg : (Rm.map μ).FG := isNoetherian_submodule.1 hN0 _ hle
  have hRm : Rm.FG := Submodule.fg_of_fg_map_injective μ hμ hfg
  obtain ⟨s, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hRm
  refine ⟨s, b, fun i => ?_, fun f hf => ?_⟩
  · have : b i ∈ Rm := hb ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  · rw [hb]; exact hf

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization
