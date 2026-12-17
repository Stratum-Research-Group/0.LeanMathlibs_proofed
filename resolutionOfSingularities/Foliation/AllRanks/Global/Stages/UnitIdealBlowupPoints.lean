import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromStageAction
import Foliation.AllRanks.Global.Stages.BlowupPointsNormal

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_of_mem_nbl_of_one_mem_dominated [Desingularization.PerfectBaseField k] {K : IntermediateField k E} {X Yi W : Model k K} {c : IdealSheaf k K}
    (hXv : IsNormalVariety X) (hWX : ∃ J, W = normalizedBlowup X J) (hYW : IsOpenSubspace Yi W) (hcI : IsCoherentIdeal Yi c) {R : Subalgebra k K}
    (hR : R ∈ normalizedBlowup Yi c) (hunit : ∀ R1 ∈ Yi, Dominates R R1 → (1 : K) ∈ c R1) : R ∈ Yi := by
  have hb : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨R1, hR1, j, hj, hj0, A, hA, hRA, hdom⟩ := hR
  have h1 := hunit R1 hR1 hdom

  obtain ⟨A1, hA1, hR1A1, hA1Y⟩ := hYW.2 R1 hR1
  obtain ⟨S, -, hSA, -, hS⟩ := hcI A1 hA1 hA1Y
  have hA1R1 : A1 ≤ R1 := ((hb.spec_iff.1 hR1A1).2).1
  have hcR1 : ∀ f ∈ c R1, f ∈ R1 := by
    intro f hf
    rw [hS R1 hR1A1] at hf
    exact InvariantIdeals.spanIn_sub R1 (fun x hx => hA1R1 (hSA hx)) hf

  obtain ⟨J, rfl⟩ := hWX
  have hXo : IsOpenSubspace X X := ⟨subset_rfl, exists_chart_spec_subset_of_isVariety K hXv⟩
  obtain ⟨-, hR1ic, hR1fr⟩ := isLocalRing_isIntegrallyClosed_of_mem_nbl hXo J R1 (hYW.1 hR1)

  obtain ⟨hRloc, hAR, hRfrac⟩ := hb.spec_iff.1 hRA
  have hjinvA : j⁻¹ ∈ A := by
    rw [hA]
    refine subalgebra_le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨1, h1, ?_⟩))
    simp
  have hjR1 : j ∈ R1 := hcR1 j hj
  have hjU : IsUnitIn R1 j := by
    by_contra hn
    exact (hdom.2 ⟨hjR1, hn⟩).2 ⟨hdom.1 hjR1, hj0, hAR hjinvA⟩
  have hadj : Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) '' c R1) ≤ R1 := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / j ∈ R1
      rw [div_eq_mul_inv]; exact R1.mul_mem (hcR1 f hf) hjU.2.2
  have hAR1 : A ≤ R1 := by
    intro x hx
    rw [hA] at hx
    have hint := isIntegral_of_mem_normalize hx
    have hint' : IsIntegral R1 x := by
      letI : Algebra (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) '' c R1)) R1 :=
        (Subalgebra.inclusion hadj).toRingHom.toAlgebra
      haveI : IsScalarTower (Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) '' c R1)) R1 K :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact hint.tower_top
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R1) (K := K)).1 hint'
    rw [← hy]; exact y.2
  have hRR1 : R ≤ R1 := by
    intro x hx
    obtain ⟨a, ha, b, hbA, hbU, rfl⟩ := hRfrac x hx
    have hbU1 : IsUnitIn R1 b := by
      by_contra hn
      exact (hdom.2 ⟨hAR1 hbA, hn⟩).2 hbU
    rw [div_eq_mul_inv]; exact R1.mul_mem (hAR1 ha) hbU1.2.2
  have : R = R1 := le_antisymm hRR1 hdom.1
  rw [this]; exact hR1

end Foliation.AllRanks.Global.Stages
