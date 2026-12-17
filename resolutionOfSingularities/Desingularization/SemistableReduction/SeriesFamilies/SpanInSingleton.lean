import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientDefs
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnit_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (x : K) :
    Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  simp only [Desingularization.LogRegularModels.IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isUnit_of_dominates {R' R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' R) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R' x :=
  ⟨h.1 hx.1, hx.2.1, h.1 hx.2.2⟩

theorem isUnit_of_dominates_of_mem {R' R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' R) {x : K} (hx : x ∈ R)
    (hu : Desingularization.LogRegularModels.IsUnitIn R' x) : Desingularization.LogRegularModels.IsUnitIn R x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem isUnit_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnit_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h.1 hx
  · rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hxR : x ∈ Desingularization.LogRegularModels.nonUnits R := by
      refine ⟨hx, fun hu => hn ⟨hy, (map_ne_zero i).2 hu.2.1, ?_⟩⟩
      exact Subalgebra.mem_map.2 ⟨x⁻¹, hu.2.2, map_inv₀ i x⟩
    have h2 := h.2 hxR
    exact ⟨h2.1, fun hu => h2.2 ((isUnit_comap_iff i R' x).2 hu)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hn⟩
  have hnm : ¬ Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
    intro hu
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hu.2.2
    have hyx' : y = x⁻¹ := i.toRingHom.injective (show i y = i x⁻¹ by rw [hyx, map_inv₀])
    refine hn ⟨hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), hyx' ▸ hy⟩
  have h2 := h.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, hnm⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnit_comap_iff i R' x).1 hu)⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ c ∈ R, x = c * y := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_spanIn_singleton_iff_div_mem {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ x / y ∈ R := by
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [mul_div_assoc, div_self hy, mul_one]
  · intro h
    exact ⟨x / y, h, by rw [div_mul_cancel₀ x hy]⟩

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} (hle : R ≤ R') {T T' : Set K} (hT : T ⊆ Desingularization.LogRegularModels.spanIn R' T') :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R' T' := by
  intro x hx
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz => exact hT hz
  | zero => exact (Submodule.span R' T').zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' T').add_mem ha hb
  | smul c a _ ha => exact (Submodule.span R' T').smul_mem (⟨(c : K), hle c.2⟩ : R') ha

theorem subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.subset_span

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {x z y₁ y₂ : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R {y₁}) (hz : z ∈ Desingularization.LogRegularModels.spanIn R {y₂}) :
    x * z ∈ Desingularization.LogRegularModels.spanIn R {y₁ * y₂} := by
  rw [mem_spanIn_singleton] at *
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨c * d, R.mul_mem hc hd, by ring⟩

theorem spanIn_singleton_eq_unit_mul {R : Subalgebra k K} {c x : K} (hc : Desingularization.LogRegularModels.IsUnitIn R c) : Desingularization.LogRegularModels.spanIn R {x} = Desingularization.LogRegularModels.spanIn R {c * x} := by
  ext z
  rw [mem_spanIn_singleton, mem_spanIn_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c⁻¹, R.mul_mem hd hc.2.2, by field_simp [hc.2.1]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, R.mul_mem hd hc.1, by ring⟩

theorem isUnit_div_of_spanIn_singleton_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R {x} = Desingularization.LogRegularModels.spanIn R {y}) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R {y} := h ▸ subset_spanIn rfl
  have h2 : y ∈ Desingularization.LogRegularModels.spanIn R {x} := h.symm ▸ subset_spanIn rfl
  rw [mem_spanIn_singleton_iff_div_mem hy] at h1
  rw [mem_spanIn_singleton_iff_div_mem hx] at h2
  exact ⟨h1, div_ne_zero hx hy, by rwa [inv_div]⟩

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalize_le_of_isNormal (hb : SubalgebraSpectrumProperties k) {A P : Subalgebra k K} (hAP : A ≤ P) (hP : IsNormal P) :
    Desingularization.LogRegularModels.normalization A ≤ P := by
  unfold Desingularization.LogRegularModels.normalization
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hP
  rw [hb.normal_val]
  intro O hO hPO
  exact (hb.normal_val.1 hx) O hO (hAP.trans hPO)

theorem map_normalize_le (hb : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {E : Subalgebra k K} {Q : Subalgebra k K'}
    (hE : E.map i ≤ Q) (hQ : IsNormal Q) : (Desingularization.LogRegularModels.normalization E).map i ≤ Q := by
  unfold Desingularization.LogRegularModels.normalization
  rw [AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  apply hQ
  rw [hb.normal_val]
  intro O hO hQO
  have hval : IsValuationSubalgebra (O.comap i) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Subalgebra.mem_comap, map_inv₀] using h)
  have hEO : E ≤ O.comap i := fun y hy => hQO (hE (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩))
  exact (hb.normal_val.1 hx) _ hval hEO

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
