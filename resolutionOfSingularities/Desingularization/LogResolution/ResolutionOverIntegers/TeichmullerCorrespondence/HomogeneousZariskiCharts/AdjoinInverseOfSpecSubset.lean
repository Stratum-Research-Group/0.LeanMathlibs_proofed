import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_spec_subset {A B : Subalgebra k K} (h : spec B ⊆ spec A) : A ≤ B := by
  intro x hx
  let I : Ideal B :=
    { carrier := {b | (b : K) * x ∈ B}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B) : K) * x ∈ B
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by show ((0 : B) : K) * x ∈ B; simp
      smul_mem' := fun c b hb => by
        show ((c * b : B) : K) * x ∈ B
        push_cast; rw [mul_assoc]; exact mul_mem c.2 hb }
  by_cases hI : I = ⊤
  · have h1 : (1 : B) ∈ I := hI ▸ Submodule.mem_top
    have h1' : ((1 : B) : K) * x ∈ B := h1
    simpa using h1'
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨P, -, hPe⟩ := h ⟨M, hM.isPrime, rfl⟩
    have hxl : x ∈ localizationAt B M := hPe ▸ le_localizationAt A P hx
    obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff hM.isPrime).1 hxl
    exfalso
    apply hb
    apply hIM
    show (b : K) * x ∈ B
    rw [hxe, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    exact a.2

theorem isUnit_mk_of_inv_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) (hi : x⁻¹ ∈ R) (h0 : x ≠ 0) :
    IsUnit (⟨x, hx⟩ : R) :=
  ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

theorem exists_eq_adjoinInv_of_le {AA Z DR B₀ : Subalgebra k K} {g h₀ : K} (hAZ : AA ≤ Z) (hZD : Z ≤ DR) (hg : g ∈ AA) (hg0 : g ≠ 0)
    (hDR : DR = adjoinInv AA g) (hh₀ : h₀ ∈ B₀) (hh₀0 : h₀ ≠ 0) (hZ : Z = adjoinInv B₀ h₀) :
    ∃ h₀' : K, h₀' ∈ B₀ ∧ h₀' ≠ 0 ∧ DR = adjoinInv B₀ h₀' := by
  have hgZ : g ∈ Z := hAZ hg
  rw [hZ] at hgZ
  obtain ⟨n, hn⟩ := (mem_adjoinInv_iff hh₀ hh₀0).1 hgZ
  have hb0 : h₀ ^ n * g ≠ 0 := mul_ne_zero (pow_ne_zero _ hh₀0) hg0
  have h'0 : h₀ * (h₀ ^ n * g) ≠ 0 := mul_ne_zero hh₀0 hb0
  refine ⟨h₀ * (h₀ ^ n * g), mul_mem hh₀ hn, h'0, le_antisymm ?_ ?_⟩
  · have hZle : Z ≤ adjoinInv B₀ (h₀ * (h₀ ^ n * g)) := by
      rw [hZ]
      refine adjoinInv_le (le_adjoinInv _ _) ?_
      have : h₀⁻¹ = (h₀ ^ n * g) * (h₀ * (h₀ ^ n * g))⁻¹ := by field_simp
      rw [this]; exact mul_mem (le_adjoinInv _ _ hn) (inv_mem_adjoinInv _ _)
    rw [hDR]
    refine adjoinInv_le (hAZ.trans hZle) ?_
    have : g⁻¹ = h₀ ^ (n + 1) * (h₀ * (h₀ ^ n * g))⁻¹ := by field_simp; ring
    rw [this]; exact mul_mem (le_adjoinInv _ _ (pow_mem hh₀ _)) (inv_mem_adjoinInv _ _)
  · have hB : B₀ ≤ DR := (hZ ▸ le_adjoinInv B₀ h₀ : B₀ ≤ Z).trans hZD
    refine adjoinInv_le hB ?_
    have hh : h₀⁻¹ ∈ DR := hZD (hZ ▸ inv_mem_adjoinInv B₀ h₀)
    have hgi : g⁻¹ ∈ DR := hDR ▸ inv_mem_adjoinInv AA g
    have : (h₀ * (h₀ ^ n * g))⁻¹ = h₀⁻¹ ^ (n + 1) * g⁻¹ := by
      rw [← mul_assoc, ← pow_succ', mul_inv, inv_pow]
    rw [this]; exact mul_mem (pow_mem hh _) hgi
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts
