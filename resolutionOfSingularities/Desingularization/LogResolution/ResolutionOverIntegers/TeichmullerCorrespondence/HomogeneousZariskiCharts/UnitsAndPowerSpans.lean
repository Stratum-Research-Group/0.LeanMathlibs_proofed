import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SurjectiveWithBoundaryPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocallyMonomialBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_mul {R : Subalgebra Λ K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra Λ K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_inv {R : Subalgebra Λ K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem exists_isUnitIn_eq_mul_of_spanIn_eq {R : Subalgebra Λ K} {a b : K} (hb : b ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    ∃ u, IsUnitIn R u ∧ a = u * b := by
  have ha : a ∈ spanIn R {b} := h ▸ Submodule.subset_span rfl
  have hb' : b ∈ spanIn R {a} := h.symm ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hb'
  have hc' : a = (c : K) * b := by rw [← hc]; rfl
  have hd' : b = (d : K) * a := by rw [← hd]; rfl
  have hdc : (d : K) * c = 1 := by
    have : b = ((d : K) * c) * b := by rw [mul_assoc, ← hc', ← hd']
    exact (mul_eq_right₀ hb).1 this.symm
  refine ⟨c, ⟨c.2, right_ne_zero_of_mul_eq_one hdc, ?_⟩, hc'⟩
  rw [inv_eq_of_mul_eq_one_left hdc]; exact d.2

theorem spanIn_pow_eq_of_spanIn_eq {R : Subalgebra Λ K} {a b : K} (h : spanIn R {a} = spanIn R {b}) (n : ℕ) :
    spanIn R {a ^ n} = spanIn R {b ^ n} := by
  have key : ∀ a b : K, spanIn R {a} = spanIn R {b} → a ^ n ∈ spanIn R {b ^ n} := by
    intro a b h
    have ha : a ∈ spanIn R {b} := h ▸ Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
    refine Submodule.mem_span_singleton.2 ⟨c ^ n, ?_⟩
    rw [← hc]
    change ((c : K) ^ n) * b ^ n = ((c : K) * b) ^ n
    rw [mul_pow]
  apply congrArg (fun s : Submodule R K => (s : Set K))
  apply le_antisymm
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (key a b h)
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (key b a h.symm)

theorem isUnitIn_of_pow {R : Subalgebra Λ K} (hN : ∀ x : K, IsIntegral R x → x ∈ R) {z : K} {n : ℕ} (hn : 0 < n)
    (hz : IsUnitIn R (z ^ n)) : IsUnitIn R z := by
  have hint : ∀ y : K, y ^ n ∈ R → y ∈ R := fun y hy =>
    hN y (IsIntegral.of_pow hn (by
      have : IsIntegral R (algebraMap R K ⟨y ^ n, hy⟩) := isIntegral_algebraMap
      exact this))
  refine ⟨hint z hz.1, fun h0 => hz.2.1 (by rw [h0, zero_pow hn.ne']), hint z⁻¹ (by rw [inv_pow]; exact hz.2.2)⟩

theorem mem_of_pow_mem {R : Subalgebra Λ K} (hN : ∀ x : K, IsIntegral R x → x ∈ R) {y : K} {n : ℕ} (hn : 0 < n)
    (hy : y ^ n ∈ R) : y ∈ R :=
  hN y (IsIntegral.of_pow hn (by
    have : IsIntegral R (algebraMap R K ⟨y ^ n, hy⟩) := isIntegral_algebraMap
    exact this))

theorem dvd_of_pow_eq_unit_mul_pow {R : Subalgebra Λ K} (hN : ∀ x : K, IsIntegral R x → x ∈ R) {X : K} (hX : X ∈ R) (hX0 : X ≠ 0)
    (hXnu : X⁻¹ ∉ R) (hmax : ∀ y ∈ R, ¬ IsUnitIn R y → ∃ c ∈ R, y = X * c) {s w : K} (hw : IsUnitIn R w) {r₀ α : ℕ}
    (hr : 0 < r₀) (h : s ^ r₀ = w * X ^ α) : r₀ ∣ α := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hρ
  set k := α / r₀
  set ρ := α % r₀
  have hα : α = r₀ * k + ρ := (Nat.div_add_mod α r₀).symm
  have hρr : ρ < r₀ := Nat.mod_lt _ hr
  set y := s / X ^ k with hy
  have hXk : X ^ k ≠ 0 := pow_ne_zero _ hX0
  have hy1 : y ^ r₀ = w * X ^ ρ := by
    rw [hy, div_pow, h, hα, pow_add, ← pow_mul, mul_comm k r₀]
    field_simp
  have hyR : y ∈ R := mem_of_pow_mem hN hr (by rw [hy1]; exact R.mul_mem hw.1 (R.pow_mem hX _))
  obtain ⟨ρ', hρ'⟩ := Nat.exists_eq_succ_of_ne_zero hρ
  have hynu : ¬ IsUnitIn R y := by
    intro hU
    have hXρ : IsUnitIn R (X ^ ρ) := by
      have := isUnitIn_mul (isUnitIn_inv hw) (isUnitIn_pow hU r₀)
      rwa [hy1, ← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul] at this
    apply hXnu
    have e : X * (X ^ ρ' * (X ^ ρ)⁻¹) = 1 := by
      rw [← mul_assoc, ← pow_succ', show ρ' + 1 = ρ from hρ'.symm, mul_inv_cancel₀ hXρ.2.1]
    rw [← eq_inv_of_mul_eq_one_right e]
    exact R.mul_mem (R.pow_mem hX _) hXρ.2.2
  obtain ⟨c, hc, hyc⟩ := hmax y hyR hynu
  obtain ⟨e, he⟩ : ∃ e, r₀ = ρ + (e + 1) := ⟨r₀ - ρ - 1, by omega⟩
  have h2 : X ^ (e + 1) * c ^ r₀ = w := by
    have h3 : X ^ ρ * (X ^ (e + 1) * c ^ r₀) = X ^ ρ * w := by
      rw [← mul_assoc, ← pow_add, ← he, ← mul_pow, ← hyc, hy1, mul_comm]
    exact mul_left_cancel₀ (pow_ne_zero _ hX0) h3
  apply hXnu
  have e1 : X * (X ^ e * c ^ r₀ * w⁻¹) = 1 := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', h2, mul_inv_cancel₀ hw.2.1]
  rw [← eq_inv_of_mul_eq_one_right e1]
  exact R.mul_mem (R.mul_mem (R.pow_mem hX _) (R.pow_mem hc _)) hw.2.2
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocallyMonomialBoundaryIdeal
