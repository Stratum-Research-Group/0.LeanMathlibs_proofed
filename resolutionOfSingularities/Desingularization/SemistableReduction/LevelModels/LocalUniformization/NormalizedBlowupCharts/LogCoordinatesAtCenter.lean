import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.RescaledSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : SeminormPoint vk K} (hR : w.R = w'.R) (hv : ∀ f, w.v f = w'.v f) :
    w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  simp only at hR hv
  subst hR
  have : v = v' := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : SeminormPoint vk K'} {w w' : SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) (fun f => (h.2 f).trans (h'.2 f).symm)

variable {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R :=
  ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => mem_radical_mul (hm.2.2 hf) (hm'.2.2 hf)⟩

theorem one_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_span_singleton]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem pow_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ monomials π R) (n : ℕ) :
    m ^ n ∈ monomials π R := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem prod_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) {α : Type} (s : Finset α) (m : α → K)
    (hm : ∀ a ∈ s, m a ∈ monomials π R) : (∏ a ∈ s, m a) ∈ monomials π R :=
  Finset.prod_induction _ (fun x => x ∈ monomials π R) (fun _ _ h h' => mul_mem_monomials h h') (one_mem_monomials hπ) hm

theorem div_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R)
    (hR : m / m' ∈ R) : m / m' ∈ monomials π R := by
  refine ⟨hR, div_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  refine ⟨hfR, n, ?_⟩
  obtain ⟨a, ha, hfa⟩ := mem_span_singleton.1 hn
  rw [mem_span_singleton]
  exact ⟨a * m', R.mul_mem ha hm'.1, by rw [hfa]; field_simp [hm'.2.1]⟩

theorem pullback_boundaryIdeal_subset (hL : AlgebraicLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (z : Subalgebra vk.integer K) : pullback F.X F.π z ⊆ z := by
  apply span_subset
  rintro f ⟨R, hR, hd, hf⟩
  exact hd.1 ((hL.idls.at_pt (isOpenSubspace_self hL F.var) F.idl hR).1 hf)

theorem isCenterOnModel_unique (hC : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s : IdealSheaf vk K} {w : SeminormPoint vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra vk.integer K} (h : IsCenterOnModel F s w R) (h' : IsCenterOnModel F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem hasLogCoordinates_of_hasLogCoordinatesAtCenter (hC : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s : IdealSheaf vk K} {w : SeminormPoint vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) {R : Subalgebra vk.integer K} (h : IsCenterOnModel F s w R) : HasLogCoordinates (pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [isCenterOnModel_unique hC hs hw h h']
  exact hg'

theorem isUnitIn_iff_toFun_eq_one {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {f : K} (hf : f ∈ R) :
    IsUnitIn R f ↔ w.v f = 1 := by
  constructor
  · intro hu
    have h1 := (hc.2 f hf).1
    by_contra hne
    exact ((hc.2 f hf).2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro h1
    by_contra hn
    have := (hc.2 f hf).2.2 hn
    linarith

theorem exists_dominated_of_mem_normalizedBlowup {W : ModelSpace vk K} {J : IdealSheaf vk K} {R' : Subalgebra vk.integer K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem prod_zpow_eq_div_prod_pow {β : Type} (s : Finset β) (w : β → K) (e : β → ℤ) (hw : ∀ b, w b ≠ 0) :
    ∏ b ∈ s, w b ^ e b = (∏ b ∈ s, w b ^ (e b).toNat) / ∏ b ∈ s, w b ^ (-(e b)).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (e b)]
  rw [zpow_sub₀ (hw b), zpow_natCast, zpow_natCast]

theorem integralClosureIdeal_span (R : Subalgebra vk.integer K) (I : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal span
  simp only [Submodule.span_eq]

theorem span_pullback (W : ModelSpace vk K) (J : IdealSheaf vk K) (S : Subalgebra vk.integer K) : span S (pullback W J S) = pullback W J S := by
  unfold pullback
  exact span_span _ _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
