import Foliation.Compat.Algebra.LogOrderLocalBound
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem logOrderLE_mono {π : IdealSheaf k K} {R : Subalgebra k K} {J : Set K} {n m : ℕ} (h : LogOrderLE π R J n)
    (hnm : n ≤ m) : LogOrderLE π R J m := by
  obtain ⟨c, τ, h0, hT, f, hf, d, hd, hu⟩ := h
  exact ⟨c, τ, h0, hT, f, hf, d, le_trans hd hnm, hu⟩

private theorem exists_uniform_bound_on_chart (hB : SubalgebraSpectrumProperties k) {V : Model k K} (P : Subalgebra k K → ℕ → Prop)
    (hmono : ∀ R n m, P R n → n ≤ m → P R m)
    (hloc : ∀ R0 ∈ V, ∃ B : Subalgebra k K, IsAffineChart B ∧ R0 ∈ spec B ∧ spec B ⊆ V ∧
      ∃ n : ℕ, ∀ R ∈ spec B, P R n)
    {A : Subalgebra k K} (hA : IsAffineChart A) :
    ∃ N : ℕ, ∀ R ∈ V, R ∈ spec A → P R N := by
  classical
  let T : Set K := {f | f ∈ A ∧ f ≠ 0 ∧ ∃ n : ℕ, ∀ R ∈ spec A, IsUnitIn R f → P R n}
  have hTA : T ⊆ (A : Set K) := fun f hf => hf.1
  obtain ⟨T', hT'T, hT'fin, hcov⟩ := hB.qc hA hTA
  have hn : ∀ f ∈ T', ∃ n : ℕ, ∀ R ∈ spec A, IsUnitIn R f → P R n := fun f hf => (hT'T hf).2.2
  choose! nf hnf using hn
  refine ⟨hT'fin.toFinset.sup nf, fun R hRV hRA => ?_⟩
  obtain ⟨B, hBc, hRB, _hBV, n, hn⟩ := hloc R hRV
  obtain ⟨f, hfA, g, hgB, hfu, hgu, hab⟩ := hB.refine hA hBc hRA hRB
  have hf0 : f ≠ 0 := hfu.2.1
  have hg0 : g ≠ 0 := hgu.2.1
  have hfT : f ∈ T := by
    refine ⟨hfA, hf0, n, fun R' hR'A hR'f => hn R' ?_⟩
    have h1 := (hB.away_chart hA hfA hf0).2
    have h2 := (hB.away_chart hBc hgB hg0).2
    rw [hab, h2] at h1
    have hmem : R' ∈ {R ∈ spec A | IsUnitIn R f} := ⟨hR'A, hR'f⟩
    rw [← h1, Set.mem_sep_iff] at hmem
    exact hmem.1
  obtain ⟨f', hf'T', hf'u⟩ := hcov R hRA ⟨f, hfT, hfu⟩
  exact hmono R _ _ (hnf f' hf'T' R hRA hf'u)
    (Finset.le_sup (f := nf) (hT'fin.mem_toFinset.2 hf'T'))

theorem exists_forall_logOrderLE (hB : SubalgebraSpectrumProperties k) (hMo : NormalizedBlowupModelProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {j : ℕ} (F : TorusInvariantPair k K j) {W V : Model k K} {I MI : IdealSheaf k K}
    (hW : F.IsNormalizedBlowupModel W) (hV : IsOpenSubspace V W) (hI : F.IsAdmissibleIdeal V I)
    (hM : ∀ R ∈ V, IsTaylorCoeffIdeal (pullback F.X F.π) I MI R) (h1 : ∀ R ∈ V, (1 : K) ∈ MI R) :
    ∃ n : ℕ, ∀ R ∈ V, LogOrderLE (pullback F.X F.π) R (I R) n := by
  classical
  obtain ⟨⟨s, hsfin, -, hsch, hWs⟩, -⟩ := (hMo.var hW).1
  have hloc : ∀ R0 ∈ V, ∃ B : Subalgebra k K, IsAffineChart B ∧ R0 ∈ spec B ∧ spec B ⊆ V ∧
      ∃ n : ℕ, ∀ R ∈ spec B, LogOrderLE (pullback F.X F.π) R (I R) n :=
    fun R0 hR0 => exists_chart_forall_logOrderLE hB hMo hGC hCG hTP hSA F hW hV hI hM h1 R0 hR0
  have hA : ∀ A ∈ s, ∃ N : ℕ, ∀ R ∈ V, R ∈ spec A → LogOrderLE (pullback F.X F.π) R (I R) N :=
    fun A hA => exists_uniform_bound_on_chart hB (fun R n => LogOrderLE (pullback F.X F.π) R (I R) n)
      (fun _ _ _ h hnm => logOrderLE_mono h hnm) hloc (hsch A hA)
  choose! NA hNA using hA
  refine ⟨hsfin.toFinset.sup NA, fun R hR => ?_⟩
  have hRW : R ∈ W := hV.1 hR
  rw [hWs] at hRW
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hRW
  exact logOrderLE_mono (hNA A hAs R hR hRA) (Finset.le_sup (f := NA) (hsfin.mem_toFinset.2 hAs))
end Foliation.Compat.Algebra.LogOrder
