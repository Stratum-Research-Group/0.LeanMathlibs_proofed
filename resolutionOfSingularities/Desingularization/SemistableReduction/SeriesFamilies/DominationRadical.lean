import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
namespace Desingularization.SemistableReduction.BallFamilies.RadicalMonotonicity
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_dominates_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {R' R : Subalgebra k K} (hw : w.HasCenter R') (hd : Desingularization.LogRegularModels.Dominates R' R) :
    w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hf' : f ∈ R' := hd.1 hf
  refine ⟨(hw.2 f hf').1, ?_⟩
  rw [(hw.2 f hf').2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    have : f ∈ Desingularization.LogRegularModels.nonUnits R' := hd.2 (show f ∈ Desingularization.LogRegularModels.nonUnits R from ⟨hf, h⟩)
    exact this.2

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨(a : K), h a.2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem radical_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, spanIn_mono h S hf.2.choose_spec⟩

theorem spanIn_subset_radical {R : Subalgebra k K} {n : K} (hn : n ∈ R) {T : Set K} (hT : T ⊆ Desingularization.LogRegularModels.radical R {n}) :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.radical R {n} := by
  let I : Ideal R := Ideal.span {⟨n, hn⟩}
  let P : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : ∀ (f : K) (hf : f ∈ R), f ∈ Desingularization.LogRegularModels.radical R {n} ↔ (⟨f, hf⟩ : R) ∈ I.radical := by
    intro f hf
    constructor
    · rintro ⟨_, m, hm⟩
      refine ⟨m, ?_⟩
      unfold Desingularization.LogRegularModels.spanIn at hm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      rw [Ideal.mem_span_singleton']
      refine ⟨a, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ← ha]
      rfl
    · rintro ⟨m, hm⟩
      refine ⟨hf, m, ?_⟩
      rw [Ideal.mem_span_singleton'] at hm
      obtain ⟨a, ha⟩ := hm
      unfold Desingularization.LogRegularModels.spanIn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      have := congrArg Subtype.val ha
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at this
      rw [Subalgebra.smul_def]
      exact this
  have hTP : T ⊆ P := by
    intro t ht
    exact ⟨⟨t, (hT ht).1⟩, (key t (hT ht).1).1 (hT ht), rfl⟩
  have hPr : (P : Set K) ⊆ Desingularization.LogRegularModels.radical R {n} := by
    rintro x ⟨y, hy, rfl⟩
    exact (key (y : K) y.2).2 hy
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  exact hPr ((Submodule.span_le.mpr hTP) hx)

theorem mem_mono_of_dominates (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {X₀ ξ ξ' : Subalgebra k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (h0 : X₀ ∈ X) (hl : IsLocalSubalgebra ξ) (hl' : IsLocalSubalgebra ξ') (hd : Desingularization.LogRegularModels.Dominates ξ X₀) (hd' : Desingularization.LogRegularModels.Dominates ξ' ξ) {n : K}
    (hn : n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) ξ) : n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) ξ' := by
  obtain ⟨hnξ, hn0, hsub⟩ := hn
  refine ⟨hd'.1 hnξ, hn0, ?_⟩
  rw [hI.pull_at hX h0 hl' (dominates_trans hd' hd)]
  rw [hI.pull_at hX h0 hl hd] at hsub
  apply spanIn_subset_radical (hd'.1 hnξ)
  intro f hf
  exact radical_mono hd'.1 (hsub (Submodule.subset_span hf))

end Desingularization.SemistableReduction.BallFamilies.RadicalMonotonicity
