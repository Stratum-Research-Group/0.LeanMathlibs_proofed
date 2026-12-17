import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.WeakFactorization.ToricTowers.SpanUnit.SpanUnit
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit

universe u

private theorem os_dom_trans {k K : Type u} [Field k] [Field K] [Algebra k K] {A B C : Subalgebra k K} (h1 : LogRegularModels.Dominates A B)
    (h2 : LogRegularModels.Dominates B C) : LogRegularModels.Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem os_nb_dom {k K : Type u} [Field k] [Field K] [Algebra k K] {X : LogRegularModels.Model k K} {J : LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (h : R ∈ LogRegularModels.normalizedBlowup X J) :
    ∃ R1 ∈ X, LogRegularModels.Dominates R R1 := by
  unfold LogRegularModels.normalizedBlowup at h
  obtain ⟨R1, hR1, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R1, hR1, hd⟩

private theorem os_model_dom {k K : Type u} [Field k] [Field K] [Algebra k K] {Y X : LogRegularModels.Model k K} {I : LogRegularModels.IdealSheaf k K}
    (h : IsModel Y I X) {R : Subalgebra k K} (hR : R ∈ X) : ∃ x ∈ Y, LogRegularModels.Dominates R x := by
  obtain ⟨J, -, -, rfl⟩ := h
  exact os_nb_dom hR

private theorem os_isUnit_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Subalgebra k K} {x : K} (hx : x ∈ D) :
    IsUnit (⟨x, hx⟩ : D) ↔ LogRegularModels.IsUnitIn D x := by
  unfold LogRegularModels.IsUnitIn
  constructor
  · rintro ⟨u, hu⟩
    have h1 : x * ((u⁻¹ : Dˣ) : D) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [hu] at this
      simpa using this
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h1
    refine ⟨hx, hx0, ?_⟩
    have e : (((u⁻¹ : Dˣ) : D) : K) = x⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [← e]
    exact ((u⁻¹ : Dˣ) : D).2
  · rintro ⟨-, hx0, hxi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hxi⟩, Subtype.ext (by simp [hx0])⟩

private theorem os_isLocalRing {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Subalgebra k K}
    (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra D) : IsLocalRing D := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at h
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h a.1 a.2 with h1 | h1
  · exact Or.inl ((os_isUnit_iff a.2).2 h1)
  · right
    have e : (1 - a : D) = ⟨1 - a.1, (1 - a).2⟩ := rfl
    rw [e]
    exact (os_isUnit_iff _).2 h1

private theorem os_unit_one {k K : Type u} [Field k] [Field K] [Algebra k K] (D : Subalgebra k K) : LogRegularModels.IsUnitIn D 1 :=
  ⟨D.one_mem, one_ne_zero, by simp [D.one_mem]⟩

private theorem os_unit_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Subalgebra k K} {a b : K} (ha : LogRegularModels.IsUnitIn D a)
    (hb : LogRegularModels.IsUnitIn D b) : LogRegularModels.IsUnitIn D (a * b) :=
  ⟨D.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact D.mul_mem ha.2.2 hb.2.2⟩

private theorem os_exists_dominated {k K : Type u} [Field k] [Field K] [Algebra k K] {A D : Subalgebra k K} (hAD : A ≤ D) (hD : IsLocalRing D) :
    ∃ P ∈ LogRegularModels.spec A, LogRegularModels.Dominates D P ∧
      ∀ s ∈ A, LogRegularModels.IsUnitIn D s → LogRegularModels.IsUnitIn P s := by
  let p : Ideal A := Ideal.comap (Subalgebra.inclusion hAD) (IsLocalRing.maximalIdeal D)
  have hp : ∀ b : A, b ∉ p ↔ LogRegularModels.IsUnitIn D (b : K) := by
    intro b
    simp only [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact os_isUnit_iff (hAD b.2)
  have hgen : ∀ b : A, LogRegularModels.IsUnitIn D (b : K) →
      (b : K)⁻¹ ∈ LogRegularModels.localizationAt A p := by
    intro b hb
    unfold LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, (hp b).2 hb, rfl⟩)
  have hle : A ≤ LogRegularModels.localizationAt A p := le_localization A p
  have hrep : ∀ f ∈ LogRegularModels.localizationAt A p, ∃ a ∈ A, ∃ b ∈ A,
      LogRegularModels.IsUnitIn D b ∧ f = a * b⁻¹ := by
    intro f hf
    unfold LogRegularModels.localizationAt at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨x, hx, 1, A.one_mem, os_unit_one D, by simp⟩
      · exact ⟨1, A.one_mem, b, b.2, (hp b).1 hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, os_unit_one D, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbu', rfl⟩ := hy
      refine ⟨a * b' + a' * b, A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb), b * b', A.mul_mem hb hb',
        os_unit_mul hbu hbu', ?_⟩
      have h0 : b ≠ 0 := hbu.2.1
      have h0' : b' ≠ 0 := hbu'.2.1
      field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbu', rfl⟩ := hy
      refine ⟨a * a', A.mul_mem ha ha', b * b', A.mul_mem hb hb', os_unit_mul hbu hbu', ?_⟩
      rw [mul_inv]
      ring
  have hPD : LogRegularModels.localizationAt A p ≤ D := by
    intro f hf
    obtain ⟨a, ha, b, -, hbu, rfl⟩ := hrep f hf
    exact D.mul_mem (hAD ha) hbu.2.2
  refine ⟨LogRegularModels.localizationAt A p, ?_, ⟨hPD, ?_⟩, ?_⟩
  · unfold LogRegularModels.spec
    exact ⟨p, inferInstance, rfl⟩
  · intro f hf
    unfold LogRegularModels.nonUnits at hf ⊢
    refine ⟨hPD hf.1, fun hfD => hf.2 ⟨hf.1, hfD.2.1, ?_⟩⟩
    obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hrep f hf.1
    have hf0 : f ≠ 0 := hfD.2.1
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hf0 (by rw [hfab, zero_mul])
    have hb0 : b ≠ 0 := hbu.2.1
    have hainv : a⁻¹ = f⁻¹ * b⁻¹ := by
      rw [hfab, mul_inv, inv_inv]
      field_simp
    have hau : LogRegularModels.IsUnitIn D ((⟨a, ha⟩ : A) : K) :=
      ⟨hAD ha, ha0, by rw [hainv]; exact D.mul_mem hfD.2.2 hbu.2.2⟩
    have e : f⁻¹ = b * a⁻¹ := by
      rw [hfab, mul_inv, inv_inv, mul_comm]
    rw [e]
    exact Subalgebra.mul_mem _ (hle hb) (hgen ⟨a, ha⟩ hau)
  · intro s hs hsu
    exact ⟨hle hs, hsu.2.1, hgen ⟨s, hs⟩ hsu⟩

private theorem os_one_mem_pullback_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : LogRegularModels.Model k K} {I : LogRegularModels.IdealSheaf k K}
    (hY : LogRegularModels.IsNormalVariety Y) (hI : LogRegularModels.IsCoherentIdeal Y I)
    {x D : Subalgebra k K} (hx : x ∈ Y) (hxl : IsLocalRing x) (h1 : (1 : K) ∈ I x) (hxD : x ≤ D)
    (hD : IsLocalRing D) : (1 : K) ∈ LogRegularModels.pullback Y I D := by
  obtain ⟨A, hA, hxA, hAY⟩ := exists_chart hY hx
  obtain ⟨S, -, hSA, -, hS⟩ := hI A hA hAY
  have hAx : A ≤ x := le_of_mem_spectrum hxA
  rw [hS x hxA] at h1
  obtain ⟨s, hs, hsu⟩ := exists_unit_of_one_mem_span hxl (fun y hy => hAx (hSA hy)) h1
  obtain ⟨P, hP, hDP, hPu⟩ := os_exists_dominated (hAx.trans hxD) hD
  have hsD : LogRegularModels.IsUnitIn D s := ⟨hxD hsu.1, hsu.2.1, hxD hsu.2.2⟩
  have hIP : (1 : K) ∈ I P := by
    rw [hS P hP]
    exact one_mem_span_of_unit hs (hPu s (hSA hs) hsD)
  unfold LogRegularModels.pullback
  exact Submodule.subset_span ⟨P, hAY hP, hDP, hIP⟩

private theorem os_transfer {k K : Type u} [Field k] [Field K] [Algebra k K] {Y X : LogRegularModels.Model k K} {I : LogRegularModels.IdealSheaf k K}
    (hY : LogRegularModels.IsNormalVariety Y) (hI : LogRegularModels.IsCoherentIdeal Y I)
    (hX : ∀ R ∈ X, ∃ x ∈ Y, LogRegularModels.Dominates R x) {R R1 : Subalgebra k K} (hR : IsLocalRing R)
    (hR1 : R1 ∈ X) (hd : LogRegularModels.Dominates R R1) (h : (1 : K) ∈ LogRegularModels.pullback Y I R) :
    (1 : K) ∈ LogRegularModels.pullback Y I R1 := by
  obtain ⟨x, hx, hdx, h1⟩ := exists_point_of_one_mem_pullback hY hI hR h
  obtain ⟨x', hx', hdx'⟩ := hX R1 hR1
  have e : x = x' := eq_of_dominated_by_common hY hx hx' hR hdx (os_dom_trans hd hdx')
  subst e
  unfold LogRegularModels.pullback
  exact Submodule.subset_span ⟨x, hx, hdx', h1⟩

theorem off_stage (k : Type u) [Field k] [PerfectField k] : CentersOffBaseStep k := by
  intro K L _ _ _ _ S T2 m hS hI hY hV hlt hge
  have hadm := hS
  unfold WallSideData.Admissible at hadm
  obtain ⟨-, -, -, hchart, hchamb, hres, -⟩ := hadm
  have hres' := hres
  unfold IsChamberResolution at hres'
  obtain ⟨-, -, -, -, ⟨J, -, hXJ, -⟩, -, hclause⟩ := hres'
  have hWY : ∀ R ∈ S.wallSpace.space, ∃ x ∈ S.baseSpace, LogRegularModels.Dominates R x :=
    fun R hR => os_model_dom S.wallSpace.28 hR
  have hX0 : ∀ R ∈ S.restrictedSpace, ∃ x ∈ S.baseSpace, LogRegularModels.Dominates R x := by
    intro R hR
    rw [hXJ] at hR
    obtain ⟨R1, hR1, hd1⟩ := os_nb_dom hR
    obtain ⟨R2, hR2, hd2⟩ := hchamb R1 hR1
    obtain ⟨x, hx, hd3⟩ := hWY R2 hR2
    exact ⟨x, hx, os_dom_trans hd1 (os_dom_trans hd2 hd3)⟩
  have hTY : ∀ j (hj : j ≤ T2.length), ∀ R ∈ T2.spaces ⟨j, by omega⟩,
      ∃ x ∈ S.baseSpace, LogRegularModels.Dominates R x := by
    intro j hj R hR
    obtain ⟨R1, hR1, hd1⟩ := tower_point_dominates_earlier T2 0 j (Nat.zero_le _) hj R hR
    have e0 : (⟨0, by omega⟩ : Fin (T2.length + 1)) = 0 := Fin.ext (by simp)
    rw [e0, T2.space_zero] at hR1
    obtain ⟨x, hx, hd⟩ := hX0 R1 hR1
    exact ⟨x, hx, os_dom_trans hd1 hd⟩
  have key : ∀ j (hj : j ≤ T2.length), ∀ R ∈ T2.spaces ⟨j, by omega⟩,
      (1 : K) ∈ LogRegularModels.pullback S.baseSpace S.centerIdeal R → (1 : K) ∈ T2.divisors ⟨j, by omega⟩ R := by
    intro j
    induction j with
    | zero =>
      intro _ R hR h1
      have hRl : IsLocalRing R := tower_point_isLocalRing T2 hV hR
      have e0 : (⟨0, by omega⟩ : Fin (T2.length + 1)) = 0 := Fin.ext (by simp)
      rw [e0, T2.space_zero] at hR
      rw [e0, T2.divisor_zero]
      have hR' := hR
      rw [hXJ] at hR'
      obtain ⟨R1, hR1, hd1⟩ := os_nb_dom hR'
      obtain ⟨R0, hR0, hd2⟩ := hchamb R1 hR1
      have hd := os_dom_trans hd1 hd2
      obtain ⟨x0, hx0, hd0⟩ := hWY R0 hR0
      obtain ⟨x, hx, hdx, hIx⟩ := exists_point_of_one_mem_pullback hY hI hRl h1
      have hxx : x = x0 := eq_of_dominated_by_common hY hx hx0 hRl hdx (os_dom_trans hd hd0)
      subst hxx
      have hC : S.wallSpace.minus = S.chamber ∨ S.wallSpace.plus = S.chamber := by
        unfold WallSideData.chamber
        split_ifs <;> simp
      obtain ⟨T, -, hT⟩ := hclause S.baseSpace S.centerIdeal S.wallSpace hC R hR R0 hR0 hd
        (S.chamberIndex R0) (hchart R0 hR0).1
      have hs : ∃ s : ℤ, s = 1 ∧ S.wallSpace.plus = S.chamber ∨ s = -1 ∧ S.wallSpace.minus = S.chamber := by
        unfold WallSideData.chamber
        by_cases h : S.sign = 1
        · exact ⟨1, Or.inl ⟨rfl, by simp [h]⟩⟩
        · exact ⟨-1, Or.inr ⟨rfl, by simp [h]⟩⟩
      obtain ⟨s, hs⟩ := hs
      obtain ⟨κ, -, -, -, -, -, hfin⟩ := hT s hs
      apply hfin
      intro A hA R' hR' hle
      have hbase : R' ∈ S.wallSpace.base := by
        have hcov := S.wallSpace.7
        unfold GradedExtension.IsCover at hcov
        rw [hcov.2.2.1]
        exact Set.mem_biUnion hA hR'
      refine (S.wallSpace.18 R' hbase ?_).1
      have hDZ : IsLocalRing (S.fieldMap.degreeZero R') :=
        os_isLocalRing (isLocal_map_of_isLocal S.fieldMap (isLocal_of_mem_variety k S.wallSpace.8 hbase))
      have hp : (1 : K) ∈ LogRegularModels.pullback S.baseSpace S.centerIdeal (S.fieldMap.degreeZero R') :=
        os_one_mem_pullback_of_le hY hI hx (os_isLocalRing (isLocal_of_mem_variety k hY hx)) hIx
          (hd0.1.trans hle) hDZ
      unfold GradedExtension.pullbackIdeal
      exact Submodule.subset_span ⟨1, hp, map_one _⟩
    | succ j ih =>
      intro hj R hR h1
      have hjl : j < T2.length := by omega
      have hRl : IsLocalRing R := tower_point_isLocalRing T2 hV hR
      have hsp : T2.spaces ⟨j + 1, by omega⟩ =
          LogRegularModels.normalizedBlowup (T2.spaces (⟨j, hjl⟩ : Fin T2.length).castSucc) (T2.centers ⟨j, hjl⟩) :=
        T2.blowup ⟨j, hjl⟩
      have hdv : T2.divisors ⟨j + 1, by omega⟩ = LogRegularModels.pullback (T2.spaces (⟨j, hjl⟩ : Fin T2.length).castSucc)
          (mulIdeal (T2.divisors (⟨j, hjl⟩ : Fin T2.length).castSucc) (T2.centers ⟨j, hjl⟩)) :=
        T2.boundary ⟨j, hjl⟩
      rw [hsp] at hR
      rw [hdv]
      obtain ⟨R1, hR1, hd⟩ := os_nb_dom hR
      have hp1 := os_transfer hY hI (hTY j (by omega)) hRl hR1 hd h1
      have hD1 : (1 : K) ∈ T2.divisors (⟨j, hjl⟩ : Fin T2.length).castSucc R1 := ih (by omega) R1 hR1 hp1
      have hC1 : (1 : K) ∈ T2.centers ⟨j, hjl⟩ R1 := by
        by_cases hqm : j < m
        · exact hlt ⟨j, hjl⟩ hqm R1 hR1 hp1
        · exact hge ⟨j, hjl⟩ (by simp; omega) R1 hR1 hD1 hp1
      unfold LogRegularModels.pullback
      refine Submodule.subset_span ⟨R1, hR1, hd, ?_⟩
      unfold mulIdeal
      exact Submodule.subset_span ⟨1, hD1, 1, hC1, (one_mul 1).symm⟩
  intro q R hR h1
  by_cases hqm : (q : ℕ) < m
  · exact hlt q hqm R hR h1
  · exact hge q (by omega) R hR (key q.val (by omega) R hR h1) h1

end Desingularization.WeakFactorization.ToricTowers
