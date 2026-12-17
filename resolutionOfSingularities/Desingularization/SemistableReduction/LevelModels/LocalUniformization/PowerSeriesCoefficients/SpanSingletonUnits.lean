import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') (x : K) :
    IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn R' (i x) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero]

theorem isUnitIn_of_dominates {R' R : Subalgebra vk.integer K} (h : Dominates R' R) {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h.1 hx.1, hx.2.1, h.1 hx.2.2⟩

theorem isUnitIn_of_dominates_of_mem {R' R : Subalgebra vk.integer K} (h : Dominates R' R) {x : K} (hx : x ∈ R)
    (hu : IsUnitIn R' x) : IsUnitIn R x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem dominates_trans {R'' R' R : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h.1 hx
  · rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hxR : x ∈ nonunitsIn R := by
      refine ⟨hx, fun hu => hn ⟨hy, (map_ne_zero i).2 hu.2.1, ?_⟩⟩
      exact Subalgebra.mem_map.2 ⟨x⁻¹, hu.2.2, map_inv₀ i x⟩
    have h2 := h.2 hxR
    exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).2 hu)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hn⟩
  have hnm : ¬ IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) := by
    intro hu
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hu.2.2
    have hyx' : y = x⁻¹ := i.toRingHom.injective (show i y = i x⁻¹ by simpa [map_inv₀] using hyx)
    refine hn ⟨hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), hyx' ▸ hy⟩
  have h2 := h.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, hnm⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).1 hu)⟩

theorem mem_span_singleton {R : Subalgebra vk.integer K} {x y : K} : x ∈ span R {y} ↔ ∃ c ∈ R, x = c * y := by
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_span_singleton_iff_div_mem {R : Subalgebra vk.integer K} {x y : K} (hy : y ≠ 0) : x ∈ span R {y} ↔ x / y ∈ R := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [mul_div_assoc, div_self hy, mul_one]
  · intro h
    exact ⟨x / y, h, by rw [div_mul_cancel₀ x hy]⟩

theorem span_subset_span {R R' : Subalgebra vk.integer K} (hle : R ≤ R') {T T' : Set K} (hT : T ⊆ span R' T') :
    span R T ⊆ span R' T' := by
  intro x hx
  simp only [span, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz => exact hT hz
  | zero => exact (Submodule.span R' T').zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' T').add_mem ha hb
  | smul c a _ ha => exact (Submodule.span R' T').smul_mem (⟨(c : K), hle c.2⟩ : R') ha

theorem subset_span {R : Subalgebra vk.integer K} {T : Set K} : T ⊆ span R T :=
  Submodule.subset_span

theorem mul_mem_span_singleton_mul {R : Subalgebra vk.integer K} {x z y₁ y₂ : K} (hx : x ∈ span R {y₁}) (hz : z ∈ span R {y₂}) :
    x * z ∈ span R {y₁ * y₂} := by
  rw [mem_span_singleton] at *
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨c * d, R.mul_mem hc hd, by ring⟩

theorem span_singleton_eq_span_mul_of_isUnitIn {R : Subalgebra vk.integer K} {c x : K} (hc : IsUnitIn R c) : span R {x} = span R {c * x} := by
  ext z
  rw [mem_span_singleton, mem_span_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c⁻¹, R.mul_mem hd hc.2.2, by field_simp [hc.2.1]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, R.mul_mem hd hc.1, by ring⟩

theorem isUnitIn_div_of_span_eq {R : Subalgebra vk.integer K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : span R {x} = span R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ span R {y} := h ▸ subset_span rfl
  have h2 : y ∈ span R {x} := h.symm ▸ subset_span rfl
  rw [mem_span_singleton_iff_div_mem hy] at h1
  rw [mem_span_singleton_iff_div_mem hx] at h2
  exact ⟨h1, div_ne_zero hx hy, by rwa [inv_div]⟩

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_le (hb : SpecLocalizationProperties vk) {A P : Subalgebra vk.integer K} (hAP : A ≤ P) (hP : IsNormal P) :
    GlobalPrincipalization.normalization A ≤ P := by
  unfold GlobalPrincipalization.normalization
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hP
  rw [hb.normal_val]
  intro O hO hPO
  exact (hb.normal_val.1 hx) O hO (hAP.trans hPO)

theorem map_normalization_le (hb : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {E : Subalgebra vk.integer K} {Q : Subalgebra vk.integer K'}
    (hE : E.map (i.restrictScalars vk.integer) ≤ Q) (hQ : IsNormal Q) : (GlobalPrincipalization.normalization E).map (i.restrictScalars vk.integer) ≤ Q := by
  unfold GlobalPrincipalization.normalization
  rw [AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  apply hQ
  rw [hb.normal_val]
  intro O hO hQO
  have hval : IsValuationSubalgebra (O.comap (i.restrictScalars vk.integer)) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Subalgebra.mem_comap, map_inv₀] using h)
  have hEO : E ≤ O.comap (i.restrictScalars vk.integer) := fun y hy => hQO (hE (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩))
  exact (hb.normal_val.1 hx) _ hval hEO

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
