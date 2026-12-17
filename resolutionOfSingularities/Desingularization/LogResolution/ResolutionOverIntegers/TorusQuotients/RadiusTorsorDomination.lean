import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PullbackSpanImage
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.Normalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem pullToExtension_eq_spanIn_image_of_isNormalVariety {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    [FaithfulSMul k K] (hv : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K'} (hl : IsLocalSubalgebra R)
    {Rx : Subalgebra k K} (hRx : Rx ∈ X) (hdx : Dominates (comapBase (K := K) R) Rx) (J : IdealSheaf k K) :
    pullToExtension X J R = spanIn R (algebraMap K K' '' J Rx) := by
  have hset : {f | ∃ R₀ ∈ X, Dominates (comapBase (K := K) R) R₀ ∧ f ∈ J R₀} = J Rx := by
    ext f; constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      rwa [hv.dom_eq hX hR₀ hRx (CubeExtension.isLocalSubalgebra_comapBase hl) hd hdx] at hf
    · intro hf; exact ⟨Rx, hRx, hdx, hf⟩
  unfold pullToExtension; rw [hset]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {Nn Dd : IdealSheaf k K}

theorem exists_mem_normalizedBlowup_dominates_comapBase (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hM : ModelProperties k)
    (hNn : F.IsAdmissibleIdeal F.X Nn) (hDd : F.IsAdmissibleIdeal F.X Dd) {c₀ r : ℕ} {T : K'} {R R₁ : Subalgebra k K'}
    (hl : IsLocalSubalgebra R) (hn : IsNormal R) (hR₁ : R₁ ∈ cube F.X F.π c₀ T) (hdR : Dominates R R₁)
    {Rx : Subalgebra k K} (hRx : Rx ∈ F.X) (hdx₁ : Dominates (comapBase (K := K) R₁) Rx)
    {m₁ m₂ : K} (h₁ : pullToExtension F.X Nn R = spanIn R {algebraMap K K' m₁})
    (h₂ : pullToExtension F.X Dd R = spanIn R {algebraMap K K' m₂})
    (hu : IsUnitIn R (algebraMap K K' (m₂ / m₁) * T ^ r)) :
    Dominates (comapBase (K := K) R) Rx ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
    spanIn (comapBase (K := K) R) (torsorNumeratorIdeal F Nn Dd (r * c₀) Rx) = spanIn (comapBase (K := K) R) {m₁} ∧
    spanIn (comapBase (K := K) R) (torsorDenominatorIdeal Nn Dd Rx) = spanIn (comapBase (K := K) R) {m₂} ∧
    ∃ RW ∈ normalizedBlowup F.X (torsorModelIdeal F Nn Dd (r * c₀)), Dominates (comapBase (K := K) R) RW := by
  obtain ⟨hsn, hsd, hdx⟩ := spanIn_image_torsorIdeals_eq_singleton (r := r) hb hv hl hR₁ hdR hRx hdx₁ h₁ h₂ hu
  have hm₁ : m₁ ≠ 0 := by
    intro h; apply hu.2.1; rw [h, div_zero, map_zero, zero_mul]
  have hm₂ : m₂ ≠ 0 := by
    intro h; apply hu.2.1; rw [h, zero_div, map_zero, zero_mul]
  have e₁ := spanIn_comapBase_eq_singleton_of_spanIn_image hb hl hm₁ hsn
  have e₂ := spanIn_comapBase_eq_singleton_of_spanIn_image hb hl hm₂ hsd
  refine ⟨hdx, hm₁, hm₂, e₁, e₂, ?_⟩
  obtain ⟨-, -, hJ⟩ := isAdmissibleIdeal_torsorIdeals (r * c₀) hv hM hNn hDd
  refine hN.up F.var hJ.1 hRx (CubeExtension.isLocalSubalgebra_comapBase hl) (RadiusTorsorBlowup.isNormal_comapBase hn) hdx ⟨m₁ * m₂, ?_⟩
  show spanIn _ (spanIn Rx _) = _
  rw [spanIn_spanIn_of_le hdx.1, spanIn_mul_set_eq_span_mul]
  have a₁ : Submodule.span (comapBase (K := K) R) (torsorNumeratorIdeal F Nn Dd (r * c₀) Rx) = Submodule.span _ {m₁} :=
    SetLike.coe_injective e₁
  have a₂ : Submodule.span (comapBase (K := K) R) (torsorDenominatorIdeal Nn Dd Rx) = Submodule.span _ {m₂} :=
    SetLike.coe_injective e₂
  rw [a₁, a₂, Submodule.span_mul_span, Set.singleton_mul_singleton]
  rfl

theorem exists_mem_radiusTorsorOfIdeals_dominates (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hgr : GradingProperties k) {W : PointSpace k K}
    {N' D' : IdealSheaf k K} {r : ℕ} (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W W N' D' r) {T : K'} {R : Subalgebra k K'}
    (hl : IsLocalSubalgebra R) (hn : IsNormal R) {RW : Subalgebra k K} (hRW : RW ∈ W)
    (hdW : Dominates (comapBase (K := K) R) RW) {m₁ m₂ : K} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (e₁ : spanIn (comapBase (K := K) R) (N' RW) = spanIn (comapBase (K := K) R) {m₁})
    (e₂ : spanIn (comapBase (K := K) R) (D' RW) = spanIn (comapBase (K := K) R) {m₂})
    (hu : IsUnitIn R (algebraMap K K' (m₂ / m₁) * T ^ r)) :
    ∃ R₀ ∈ radiusTorsorOfIdeals F.G W N' D' r T, Dominates R R₀ := by
  obtain ⟨A, n₁, n₂, hChartData, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hb hgr K j F W W N' D' r hH RW hRW
  have hRadiusTorsorChartData := hChartData
  obtain ⟨-, -, -, -, -, -, -, hgen⟩ := hRadiusTorsorChartData
  obtain ⟨g₁, g₂⟩ := hgen RW hRA
  have hAle : A ≤ RW := RadiusTorsor.le_of_mem_spec hRA
  have f₁ : spanIn (comapBase (K := K) R) {n₁} = spanIn (comapBase (K := K) R) {m₁} := by
    rw [← e₁, g₁, spanIn_spanIn_of_le hdW.1]
  have f₂ : spanIn (comapBase (K := K) R) {n₂} = spanIn (comapBase (K := K) R) {m₂} := by
    rw [← e₂, g₂, spanIn_spanIn_of_le hdW.1]
  have hn₁ : n₁ ≠ 0 := by
    intro h; rw [h] at f₁
    have : m₁ ∈ spanIn (comapBase (K := K) R) {(0 : K)} := by rw [f₁]; exact subset_spanIn rfl
    obtain ⟨c, -, hc⟩ := exists_mul_of_mem_spanIn_singleton this; exact hm₁ (by rw [hc, mul_zero])
  have hn₂ : n₂ ≠ 0 := by
    intro h; rw [h] at f₂
    have : m₂ ∈ spanIn (comapBase (K := K) R) {(0 : K)} := by rw [f₂]; exact subset_spanIn rfl
    obtain ⟨c, -, hc⟩ := exists_mul_of_mem_spanIn_singleton this; exact hm₂ (by rw [hc, mul_zero])
  obtain ⟨a₁, ha₁, hm₁a⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hn₁ f₁
  obtain ⟨a₂, ha₂, hm₂a⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hn₂ f₂
  have hu' : IsUnitIn R (algebraMap K K' (n₂ / n₁) * T ^ r) := by
    have e : algebraMap K K' (n₂ / n₁) * T ^ r =
        (algebraMap K K' (m₂ / m₁) * T ^ r) * (algebraMap K K' a₁ * (algebraMap K K' a₂)⁻¹) := by
      rw [hm₁a, hm₂a, map_div₀, map_div₀, map_mul, map_mul]
      have h1 : algebraMap K K' a₁ ≠ 0 := (map_ne_zero _).2 ha₁.2.1
      have h2 : algebraMap K K' a₂ ≠ 0 := (map_ne_zero _).2 ha₂.2.1
      have h3 : algebraMap K K' n₁ ≠ 0 := (map_ne_zero _).2 hn₁
      field_simp
    rw [e]
    exact isUnitIn_mul hu (isUnitIn_mul (isUnitIn_algebraMap_of_le_comapBase le_rfl ha₁) (isUnitIn_inv (isUnitIn_algebraMap_of_le_comapBase le_rfl ha₂)))
  have hC : radiusTorsorChart A n₁ n₂ r T ≤ R := by
    refine MonomialAtPoint.normalization_le_of_isNormal ?_ hn
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hdW.1 (hAle hx)
    · intro x hx
      rcases hx with rfl | hx
      · exact hu'.1
      · rw [Set.mem_singleton_iff.1 hx]; exact hu'.2.2
  obtain ⟨R₀, ⟨hR₀, hd₀⟩, -⟩ := hb.centre hl hC
  exact ⟨R₀, ⟨A, n₁, n₂, hChartData, hR₀⟩, hd₀⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
