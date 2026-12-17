import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (x : K) :
    IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isUnitIn_of_dominates {R' R : Subalgebra k K} (h : Dominates R' R) {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h.1 hx.1, hx.2.1, h.1 hx.2.2⟩

theorem isUnitIn_of_dominates_of_mem {R' R : Subalgebra k K} (h : Dominates R' R) {x : K} (hx : x ∈ R)
    (hu : IsUnitIn R' x) : IsUnitIn R x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h.1 hx
  · rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hxR : x ∈ nonUnitsIn R := by
      refine ⟨hx, fun hu => hn ⟨hy, (map_ne_zero i).2 hu.2.1, ?_⟩⟩
      exact Subalgebra.mem_map.2 ⟨x⁻¹, hu.2.2, map_inv₀ i x⟩
    have h2 := h.2 hxR
    exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).2 hu)⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hn⟩
  have hnm : ¬ IsUnitIn (R.map i) (i x) := by
    intro hu
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hu.2.2
    have hyx' : y = x⁻¹ := i.toRingHom.injective (show i y = i x⁻¹ by rw [hyx, map_inv₀])
    refine hn ⟨hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), hyx' ▸ hy⟩
  have h2 := h.2 ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, hnm⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' x).1 hu)⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ c ∈ R, x = c * y := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_spanIn_singleton_iff_div_mem {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) : x ∈ spanIn R {y} ↔ x / y ∈ R := by
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [mul_div_assoc, div_self hy, mul_one]
  · intro h
    exact ⟨x / y, h, by rw [div_mul_cancel₀ x hy]⟩

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} (hle : R ≤ R') {T T' : Set K} (hT : T ⊆ spanIn R' T') :
    spanIn R T ⊆ spanIn R' T' := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz => exact hT hz
  | zero => exact (Submodule.span R' T').zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' T').add_mem ha hb
  | smul c a _ ha => exact (Submodule.span R' T').smul_mem (⟨(c : K), hle c.2⟩ : R') ha

theorem subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ spanIn R T :=
  Submodule.subset_span

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {x z y₁ y₂ : K} (hx : x ∈ spanIn R {y₁}) (hz : z ∈ spanIn R {y₂}) :
    x * z ∈ spanIn R {y₁ * y₂} := by
  rw [mem_spanIn_singleton] at *
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨c * d, R.mul_mem hc hd, by ring⟩

theorem spanIn_singleton_eq_unit_mul {R : Subalgebra k K} {c x : K} (hc : IsUnitIn R c) : spanIn R {x} = spanIn R {c * x} := by
  ext z
  rw [mem_spanIn_singleton, mem_spanIn_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c⁻¹, R.mul_mem hd hc.2.2, by field_simp [hc.2.1]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d * c, R.mul_mem hd hc.1, by ring⟩

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := h ▸ subset_spanIn rfl
  have h2 : y ∈ spanIn R {x} := h.symm ▸ subset_spanIn rfl
  rw [mem_spanIn_singleton_iff_div_mem hy] at h1
  rw [mem_spanIn_singleton_iff_div_mem hx] at h2
  exact ⟨h1, div_ne_zero hx hy, by rwa [inv_div]⟩

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_le_of_isNormal (hb : SubalgebraSpecProperties k) {A P : Subalgebra k K} (hAP : A ≤ P) (hP : IsNormal P) :
    GlobalPresentations.normalization A ≤ P := by
  unfold GlobalPresentations.normalization
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hP
  rw [hb.normal_val]
  intro O hO hPO
  exact (hb.normal_val.1 hx) O hO (hAP.trans hPO)

theorem map_normalization_le (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {E : Subalgebra k K} {Q : Subalgebra k K'}
    (hE : E.map i ≤ Q) (hQ : IsNormal Q) : (GlobalPresentations.normalization E).map i ≤ Q := by
  unfold GlobalPresentations.normalization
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
