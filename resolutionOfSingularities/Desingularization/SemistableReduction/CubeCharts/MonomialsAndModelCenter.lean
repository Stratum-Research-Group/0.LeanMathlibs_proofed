import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.RescaledSubstitution
import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (hR : w.R = w'.R) (hv : ∀ f, w.v f = w'.v f) :
    w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  simp only at hR hv
  subst hR
  have : v = v' := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) (fun f => (h.2 f).trans (h'.2 f).symm)

variable {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => mem_radical_singleton_mul (hm.2.2 hf) (hm'.2.2 hf)⟩

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_spanIn_singleton_iff]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem pow_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (n : ℕ) :
    m ^ n ∈ Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem prod_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {α : Type} (s : Finset α) (m : α → K)
    (hm : ∀ a ∈ s, m a ∈ Desingularization.LogRegularModels.monomials π R) : (∏ a ∈ s, m a) ∈ Desingularization.LogRegularModels.monomials π R :=
  Finset.prod_induction _ (fun x => x ∈ Desingularization.LogRegularModels.monomials π R) (fun _ _ h h' => mul_mem_monomials h h') (one_mem_monomials hπ) hm

theorem div_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R)
    (hR : m / m' ∈ R) : m / m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨hR, div_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  refine ⟨hfR, n, ?_⟩
  obtain ⟨a, ha, hfa⟩ := mem_spanIn_singleton_iff.1 hn
  rw [mem_spanIn_singleton_iff]
  exact ⟨a * m', R.mul_mem ha hm'.1, by rw [hfa]; field_simp [hm'.2.1]⟩

theorem pullback_boundaryIdeal_subset (hL : LocalAlgebraInputs k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (z : Subalgebra k K) : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ z := by
  apply spanIn_subset
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 ((hL.idls.at_pt (isOpenSubspace_self hL F.var) F.idl hR).1 hf)

theorem isModelCenter_unique (hC : NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem isLogRegular_pullback_of_isGoodAtCenter (hC : NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [isModelCenter_unique hC hs hw h h']; exact hg'

theorem isUnitIn_iff_toFun_eq_one_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {f : K} (hf : f ∈ R) :
    Desingularization.LogRegularModels.IsUnitIn R f ↔ w.v f = 1 := by
  constructor
  · intro hu
    have h1 := (hc.2 f hf).1
    by_contra hne
    exact ((hc.2 f hf).2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro h1
    by_contra hn
    have := (hc.2 f hf).2.2 hn
    linarith

theorem exists_dominated_of_mem_normalizedBlowup {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem prod_zpow_eq_div {β : Type} (s : Finset β) (w : β → K) (e : β → ℤ) (hw : ∀ b, w b ≠ 0) :
    ∏ b ∈ s, w b ^ e b = (∏ b ∈ s, w b ^ (e b).toNat) / ∏ b ∈ s, w b ^ (-(e b)).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (e b)]
  rw [zpow_sub₀ (hw b), zpow_natCast, zpow_natCast]

theorem integralClosureIdeal_spanIn (R : Subalgebra k K) (I : Set K) : Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R I) = Desingularization.LogRegularModels.integralClosureIdeal R I := by
  unfold Desingularization.LogRegularModels.integralClosureIdeal Desingularization.LogRegularModels.spanIn
  simp only [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem spanIn_pullback (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (S : Subalgebra k K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback W J S) = Desingularization.LogRegularModels.pullback W J S := by
  unfold Desingularization.LogRegularModels.pullback; exact spanIn_spanIn _ _

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
