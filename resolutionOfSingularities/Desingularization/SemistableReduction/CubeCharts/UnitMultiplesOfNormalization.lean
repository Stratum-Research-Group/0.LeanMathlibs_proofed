import Desingularization.SemistableReduction.CubeCharts.CoefficientsInSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem mapsToUnitMultiple_one {σ : Type} (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (R : Set K) τ 1 :=
  ⟨1, by rw [← map_one (C (σ := σ) (R := K))]; exact hasCoeffsIn_C R R.one_mem, map_one _,
    by rw [map_one, map_one, one_mul]⟩

theorem mapsToUnitMultiple_mul {σ : Type} {R : Subalgebra k K} {τ : SeriesAlgHom k K σ} {a b : K}
    (ha : MapsToUnitMultiple (R : Set K) τ a) (hb : MapsToUnitMultiple (R : Set K) τ b) : MapsToUnitMultiple (R : Set K) τ (a * b) := by
  obtain ⟨u, hu, hu1, hτu⟩ := ha
  obtain ⟨w, hw, hw1, hτw⟩ := hb
  refine ⟨u * w, hasCoeffsIn_mul R hu hw, by rw [map_mul, hu1, hw1, one_mul], ?_⟩
  rw [map_mul, hτu, hτw, map_mul]; ring

theorem mapsToUnitMultiple_pow {σ : Type} {R : Subalgebra k K} {τ : SeriesAlgHom k K σ} {a : K}
    (ha : MapsToUnitMultiple (R : Set K) τ a) (n : ℕ) : MapsToUnitMultiple (R : Set K) τ (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsToUnitMultiple_one R τ
  | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih ha

theorem mapsToUnitMultiple_inv (hA : CoeffSpanProperties k) {σ : Type} {R : Subalgebra k K} {τ : SeriesAlgHom k K σ} {b : K} (hb : b ≠ 0)
    (h : MapsToUnitMultiple (R : Set K) τ b) : MapsToUnitMultiple (R : Set K) τ b⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : Desingularization.LogRegularModels.IsUnitIn R (constantCoeff u) := by rw [hu1]; exact isUnitIn_one R
  obtain ⟨hui, hinv⟩ := hA.coefIn_inv (R := R) hu hU
  refine ⟨u⁻¹, hui, ?_, ?_⟩
  · have := congrArg constantCoeff hinv
    rw [map_mul, hu1, one_mul, map_one] at this; exact this
  · have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb, map_one]
    have h2 : τ b * (C b⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C b * u * (C b⁻¹ * u⁻¹) = C b * C b⁻¹ * (u * u⁻¹) by ring, ← map_mul,
        mul_inv_cancel₀ hb, hinv, map_one, one_mul]
    calc τ b⁻¹ = τ b⁻¹ * (τ b * (C b⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C b⁻¹ * u⁻¹ := by rw [← mul_assoc, mul_comm (τ b⁻¹), h1, one_mul]

theorem mapsToUnitMultiple_div (hA : CoeffSpanProperties k) {σ : Type} {R : Subalgebra k K} {τ : SeriesAlgHom k K σ} {a b : K} (hb0 : b ≠ 0)
    (ha : MapsToUnitMultiple (R : Set K) τ a) (hb : MapsToUnitMultiple (R : Set K) τ b) : MapsToUnitMultiple (R : Set K) τ (a / b) := by
  rw [div_eq_mul_inv]; exact mapsToUnitMultiple_mul ha (mapsToUnitMultiple_inv hA hb0 hb)

theorem hasCoeffsIn_of_mapsToUnitMultiple {σ : Type} {R T : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K}
    (h : MapsToUnitMultiple (R : Set K) τ m) (hm : m ∈ T) (hLe : R ≤ T) : HasCoeffsIn (T : Set K) (τ m) := by
  obtain ⟨u, hu, _, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_mul T (hasCoeffsIn_C T hm) (hasCoeffsIn_mono (fun x hx => hLe hx) hu)

theorem isLocalizationOf_adjoin_union {C y : Subalgebra k K} (h : IsLocalizationOf C y) (T : Set K) :
    IsLocalizationOf (Algebra.adjoin k ((C : Set K) ∪ T)) (Algebra.adjoin k ((y : Set K) ∪ T)) := by
  refine ⟨Algebra.adjoin_mono (Set.union_subset_union_left T h.1), ?_⟩
  intro x hx
  have key : ∃ a ∈ Algebra.adjoin k ((C : Set K) ∪ T), ∃ b ∈ C, Desingularization.LogRegularModels.IsUnitIn y b ∧ x = a / b := by
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 z hz
        exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, hb, hu, rfl⟩
      · exact ⟨z, Algebra.subset_adjoin (Or.inr hz), 1, C.one_mem, isUnitIn_one y, by rw [div_one]⟩
    | algebraMap r =>
      exact ⟨algebraMap k K r, Subalgebra.algebraMap_mem _ r, 1, C.one_mem, isUnitIn_one y, by rw [div_one]⟩
    | add a b _ _ iha ihb =>
      obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := iha
      obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := ihb
      refine ⟨a1 * b2 + a2 * b1, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha1
        (Algebra.subset_adjoin (Or.inl hb2))) (Subalgebra.mul_mem _ ha2 (Algebra.subset_adjoin (Or.inl hb1))),
        b1 * b2, C.mul_mem hb1 hb2, isUnitIn_mul hu1 hu2, ?_⟩
      rw [div_add_div _ _ hu1.2.1 hu2.2.1, mul_comm b1 a2]
    | mul a b _ _ iha ihb =>
      obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := iha
      obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := ihb
      exact ⟨a1 * a2, Subalgebra.mul_mem _ ha1 ha2, b1 * b2, C.mul_mem hb1 hb2, isUnitIn_mul hu1 hu2,
        by rw [div_mul_div_comm]⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := key
  refine ⟨a, ha, b, Algebra.subset_adjoin (Or.inl hb), ?_, rfl⟩
  exact ⟨Algebra.subset_adjoin (Or.inl (h.1 hb)), hu.2.1, Algebra.subset_adjoin (Or.inl hu.2.2)⟩

theorem spansFractionField_of_closure_eq_top {A : Subalgebra k K} (h : Subfield.closure (A : Set K) = ⊤) : SpansFractionField A := by
  intro x
  have hx : x ∈ Subfield.closure (A : Set K) := by rw [h]; trivial
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hA : Subring.closure (A : Set K) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hz
  by_cases hz0 : z = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [hz0, div_zero, zero_div]⟩
  · exact ⟨y, hy, z, hz, hz0, rfl⟩

theorem spansFractionField_mono {A B : Subalgebra k K} (h : A ≤ B) (hA : SpansFractionField A) : SpansFractionField B := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem fg_adjoin_union {S : Subalgebra k K} (hS : S.FG) {T : Set K} (hT : T.Finite) :
    (Algebra.adjoin k ((S : Set K) ∪ T)).FG := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine hS.sup ?_
  have : T = ((hT.toFinset : Finset K) : Set K) := by simp
  rw [this]; exact Subalgebra.fg_adjoin_finset _

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem le_of_mem_spec_normalization {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A)) : A ≤ R :=
  (le_normalization A).trans (le_of_mem_spec h)

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isOpenSubspace_self {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W := by
  obtain ⟨⟨s, _, _, hs, hWs⟩, _⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hWs]; exact Set.subset_biUnion_of_mem hA

theorem isPoint_of_mem_of_isNormalVariety {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, _, _, hs, hWs⟩, _⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hs A hA, hRA⟩

end
end Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
