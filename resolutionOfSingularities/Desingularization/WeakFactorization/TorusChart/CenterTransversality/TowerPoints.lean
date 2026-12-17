import Desingularization.WeakFactorization.TorusChart.CenterTransversality.NonUnits
import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.TorusChart.CenterTransversality
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X0 : _root_.Desingularization.LogRegularModels.Model k K} {D0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : MonomialTowers.BlowupTower X0 D0)

private theorem dom_refl' (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates R R :=
  ⟨le_rfl, subset_rfl⟩

private theorem dom_trans' {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1⟩

private theorem spaces_succ' (p : ℕ) (hp : p < T.length) :
    T.spaces ⟨p + 1, Nat.succ_lt_succ hp⟩ = _root_.Desingularization.LogRegularModels.normalizedBlowup (T.spaces ⟨p, Nat.lt_succ_of_lt hp⟩) (T.centers ⟨p, hp⟩) :=
  T.blowup ⟨p, hp⟩

private theorem divisors_succ' (p : ℕ) (hp : p < T.length) :
    T.divisors ⟨p + 1, Nat.succ_lt_succ hp⟩ = _root_.Desingularization.LogRegularModels.pullback (T.spaces ⟨p, Nat.lt_succ_of_lt hp⟩)
      (mulIdeal (T.divisors ⟨p, Nat.lt_succ_of_lt hp⟩) (T.centers ⟨p, hp⟩)) :=
  T.boundary ⟨p, hp⟩

theorem tower_point_isLocalRing (hV : ∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) {q} {R : Subalgebra k K} (h : R ∈ T.spaces q) :
    IsLocalRing R := by
  have hreg := (hV q).1
  unfold IsRegularSpace at hreg
  haveI := hreg R h
  infer_instance

theorem center_subset (i : Fin T.length) {R : Subalgebra k K} (h : R ∈ T.spaces i.castSucc) : T.centers i R ⊆ R := by
  have hP := T.permissible i
  unfold IsPermissibleCenter IsRegularCenter at hP
  exact (hP.1.2 R h).1

theorem center_subset_nonunits (i : Fin T.length) {R : Subalgebra k K} (h : R ∈ T.spaces i.castSucc) (h1 : (1 : K) ∉ T.centers i R) :
    T.centers i R ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
  intro x hx
  have hP := T.permissible i
  unfold IsPermissibleCenter IsRegularCenter at hP
  obtain ⟨hsub, hor⟩ := hP.1.2 R h
  have hprime := (hor.resolve_left h1).1
  refine ⟨hsub hx, ?_⟩
  rintro ⟨hxR, hx0, hinv⟩
  apply hprime.ne_top
  have hone : (⟨x⁻¹, hinv⟩ : R) * ⟨x, hxR⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  rw [Ideal.eq_top_iff_one, ← hone]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span hx)

theorem exists_last_point_dominating (hV : ∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) :
    ∀ m p (hp : p + m = T.length), ∀ R ∈ T.spaces ⟨p, by omega⟩, ∃ R' ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  intro m
  induction m with
  | zero =>
    intro p hp R hR
    refine ⟨R, ?_, dom_refl' R⟩
    have e : (⟨p, by omega⟩ : Fin (T.length + 1)) = Fin.last T.length := Fin.ext (by show p = T.length; omega)
    show R ∈ T.spaces (Fin.last T.length)
    rw [← e]
    exact hR
  | succ m ih =>
    intro p hp R hR
    have hlt : p < T.length := by omega
    have hloc : IsLocalRing R := tower_point_isLocalRing T hV hR
    have hP := T.permissible ⟨p, hlt⟩
    unfold IsPermissibleCenter IsRegularCenter at hP
    obtain ⟨R1, hR1, hd1⟩ := exists_blowup_point_dominating (hV ⟨p, by omega⟩).2 hP.1.1 hR hloc
    have hR1' : R1 ∈ T.spaces ⟨p + 1, by omega⟩ := by
      rw [spaces_succ' T p hlt]
      exact hR1
    obtain ⟨R2, hR2, hd2⟩ := ih (p + 1) (by omega) R1 hR1'
    exact ⟨R2, hR2, dom_trans' hd2 hd1⟩

theorem tower_point_dominates_earlier (q : ℕ) : ∀ p (hqp : q ≤ p) (hp : p ≤ T.length), ∀ R0 ∈ T.spaces ⟨p, by omega⟩,
    ∃ R1 ∈ T.spaces ⟨q, by omega⟩, _root_.Desingularization.LogRegularModels.Dominates R0 R1 := by
  intro p hqp
  induction p, hqp using Nat.le_induction with
  | base =>
    intro hp R0 hR0
    exact ⟨R0, hR0, dom_refl' R0⟩
  | succ p hqp ih =>
    intro hp R0 hR0
    rw [spaces_succ' T p (by omega)] at hR0
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR0
    obtain ⟨R1, hR1, hd1⟩ := ih (by omega) R hR
    exact ⟨R1, hR1, dom_trans' hd hd1⟩

theorem boundary_subset_along_tower (h0 : ∀ R ∈ T.spaces 0, T.divisors 0 R ⊆ R) :
    ∀ p (hp : p ≤ T.length), ∀ R ∈ T.spaces ⟨p, by omega⟩, T.divisors ⟨p, by omega⟩ R ⊆ R := by
  intro p
  induction p with
  | zero =>
    intro hp R hR
    have e : (⟨0, by omega⟩ : Fin (T.length + 1)) = 0 := Fin.ext (by simp)
    rw [e] at hR ⊢
    exact h0 R hR
  | succ p ih =>
    intro hp R' hR'
    have hlt : p < T.length := by omega
    rw [divisors_succ' T p hlt]
    apply span_subset_self
    rintro f ⟨R, hR, hd, hf⟩
    obtain ⟨hle, -⟩ := hd
    apply hle
    refine span_subset_self ?_ hf
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact R.mul_mem (ih (by omega) R hR ha) (center_subset T ⟨p, hlt⟩ hR hb)

private theorem divisors_succ_subset_nonunits' (hV : ∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q))
    {p : ℕ} (hp : p < T.length) {R'' : Subalgebra k K} (hR'' : R'' ∈ T.spaces ⟨p + 1, Nat.succ_lt_succ hp⟩)
    (H : ∀ R0 ∈ T.spaces ⟨p, Nat.lt_succ_of_lt hp⟩, _root_.Desingularization.LogRegularModels.Dominates R'' R0 →
      ∀ a ∈ T.divisors ⟨p, Nat.lt_succ_of_lt hp⟩ R0, ∀ b ∈ T.centers ⟨p, hp⟩ R0, a * b ∈ _root_.Desingularization.LogRegularModels.nonUnits R0) :
    T.divisors ⟨p + 1, Nat.succ_lt_succ hp⟩ R'' ⊆ _root_.Desingularization.LogRegularModels.nonUnits R'' := by
  have hloc : IsLocalRing R'' := tower_point_isLocalRing T hV hR''
  rw [divisors_succ' T p hp]
  apply span_subset_nonunits_of_local hloc
  rintro f ⟨R0, hR0, hd, hf⟩
  have hloc0 : IsLocalRing R0 := tower_point_isLocalRing T hV hR0
  have hsub : mulIdeal (T.divisors ⟨p, by omega⟩) (T.centers ⟨p, hp⟩) R0 ⊆ _root_.Desingularization.LogRegularModels.nonUnits R0 := by
    apply span_subset_nonunits_of_local hloc0
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H R0 hR0 hd a ha b hb
  obtain ⟨-, hnn⟩ := hd
  exact hnn (hsub hf)

theorem later_points_nonunit_of_center (hV : ∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) (h0 : ∀ R ∈ T.spaces 0, T.divisors 0 R ⊆ R)
    (q : ℕ) (hq : q < T.length) {R : Subalgebra k K} (hR : R ∈ T.spaces ⟨q, by omega⟩)
    (hC : (1 : K) ∉ T.centers ⟨q, hq⟩ R) :
    ∀ p (hqp : q < p) (hp : p ≤ T.length), ∀ R'' ∈ T.spaces ⟨p, by omega⟩, _root_.Desingularization.LogRegularModels.Dominates R'' R →
      T.divisors ⟨p, by omega⟩ R'' ⊆ _root_.Desingularization.LogRegularModels.nonUnits R'' := by
  suffices H : ∀ d, ∀ (hp : q + 1 + d ≤ T.length), ∀ R'' ∈ T.spaces ⟨q + 1 + d, by omega⟩,
      _root_.Desingularization.LogRegularModels.Dominates R'' R →
        T.divisors ⟨q + 1 + d, by omega⟩ R'' ⊆ _root_.Desingularization.LogRegularModels.nonUnits R'' by
    intro p hqp hp R'' hR'' hd
    obtain ⟨d, rfl⟩ : ∃ d, p = q + 1 + d := ⟨p - (q + 1), by omega⟩
    exact H d hp R'' hR'' hd
  intro d
  induction d with
  | zero =>
    intro hp R'' hR'' hdR
    have hloc'' : IsLocalRing R'' := tower_point_isLocalRing T hV hR''
    refine divisors_succ_subset_nonunits' T hV hq hR'' ?_
    intro R0 hR0 hd0 a ha b hb
    have e : R0 = R := eq_of_dominated_by_common (hV _).2 hR0 hR hloc'' hd0 hdR
    subst e
    exact mul_mem_nonunits (boundary_subset_along_tower T h0 q (by omega) R0 hR0 ha)
      (center_subset_nonunits T ⟨q, hq⟩ hR0 hC hb)
  | succ d ih =>
    intro hp R'' hR'' hdR
    have hloc'' : IsLocalRing R'' := tower_point_isLocalRing T hV hR''
    refine divisors_succ_subset_nonunits' T hV (p := q + 1 + d) (by omega) hR'' ?_
    intro R0 hR0 hd0 a ha b hb
    obtain ⟨R1, hR1, hd1⟩ := tower_point_dominates_earlier T q (q + 1 + d) (by omega) (by omega) R0 hR0
    have e : R1 = R := eq_of_dominated_by_common (hV _).2 hR1 hR hloc'' (dom_trans' hd0 hd1) hdR
    subst e
    have han := ih (by omega) R0 hR0 hd1 ha
    rw [mul_comm]
    exact mul_mem_nonunits (center_subset T ⟨q + 1 + d, by omega⟩ hR0 hb) han

end

end Desingularization.WeakFactorization.TorusChart.CenterTransversality
