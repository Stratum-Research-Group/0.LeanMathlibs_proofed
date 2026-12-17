import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.AbhyankarInequality.DerivationCoeffPolynomial
open IntermediateField Polynomial
open scoped NNReal
open IntermediateField.algebraAdjoinAdjoin

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization

namespace DualDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {K : IntermediateField k Ω}

theorem derivation_apply_div (D : Derivation k K Ω) (g h : K) (h0 : (h : Ω) ≠ 0) :
    D (g / h) = (D g - ((g / h : K) : Ω) * D h) / h := by
  have hK0 : h ≠ 0 := fun e => h0 (by rw [e]; rfl)
  rw [eq_div_iff h0]
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hK0] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  rw [e]; ring

theorem derivation_mem_of_generators_mem (D : Derivation k K Ω) (P : Subalgebra k Ω) {S : Set Ω}
    (hSK : Algebra.adjoin k S ≤ K.toSubalgebra) (hAdjoinLeP : Algebra.adjoin k S ≤ P)
    (hgen : ∀ s (hs : s ∈ S), D ⟨s, hSK (Algebra.subset_adjoin hs)⟩ ∈ P) :
    ∀ x (hx : x ∈ Algebra.adjoin k S), D ⟨x, hSK hx⟩ ∈ P := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r =>
    have : (⟨algebraMap k Ω r, hSK (Subalgebra.algebraMap_mem _ r)⟩ : K) = algebraMap k K r := rfl
    rw [this, D.map_algebraMap]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hSK (add_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ + ⟨y, hSK hy⟩ := rfl
    rw [this, map_add]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hSK (mul_mem hx hy)⟩ : K) = ⟨x, hSK hx⟩ * ⟨y, hSK hy⟩ := rfl
    rw [this, D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact add_mem (mul_mem (hAdjoinLeP hx) ihy) (mul_mem (hAdjoinLeP hy) ihx)

end

end DualDerivations

end Desingularization.LogResolution.LocalUniformizationCharts
