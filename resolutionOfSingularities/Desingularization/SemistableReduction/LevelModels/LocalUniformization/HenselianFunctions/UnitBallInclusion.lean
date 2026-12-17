import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace BallPointCompatibility
namespace UnitTimesMonomial
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem inclusion_mk {S S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : S ≤ S') (z : Ω) (hz : z ∈ S) :
    Subalgebra.inclusion h ⟨z, hz⟩ = ⟨z, h hz⟩ :=
  Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem norm_sub_lt_norm_of_eq_const_mul_monomial {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} (x : Fin r → Ω) (hxS : ∀ j, x j ∈ S) (hx0 : ∀ j, x j ≠ 0)
    (π π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hrc : ∀ j, ‖π' ⟨x j, hxS j⟩ - π ⟨x j, hxS j⟩‖ < ‖π ⟨x j, hxS j⟩‖) (γ : k) (hγ : γ ≠ 0)
    (c : Fin r → ℤ) (f : S) (hf : (f : Ω) = algebraMap k Ω γ * ∏ j, x j ^ c j) : ‖π' f - π f‖ < ‖π f‖ := by
  obtain ⟨g₁, g₂, -, hg₂, hgg⟩ := BallDynamics.BallPointCompatibility.exists_groundValuationRing_mul_eq (Ω := Ω) γ hγ
  let A : S := ∏ j, (⟨x j, hxS j⟩ : S) ^ (c j).toNat
  let Bm : S := ∏ j, (⟨x j, hxS j⟩ : S) ^ (-c j).toNat
  have hsplit : ∏ j, x j ^ c j = (∏ j, x j ^ (c j).toNat) / ∏ j, x j ^ (-c j).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]
    congr 1; omega
  have hBm0 : ∏ j, x j ^ (-c j).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  have key : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S g₁ * f * Bm = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S g₂ * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, A, Bm, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    rw [hf, hsplit, ← hgg]
    field_simp
  have h1 := congrArg π key
  have h2 := congrArg π' key
  simp only [map_mul, AlgHom.commutes] at h1 h2
  have hA : ‖π' A - π A‖ < ‖π A‖ := by
    simp only [A, map_prod, map_pow]; exact norm_prod_sub_prod_lt _ _ _ fun j _ => norm_pow_sub_pow_lt (hrc j) _
  have hB : ‖π' Bm - π Bm‖ < ‖π Bm‖ := by
    simp only [Bm, map_prod, map_pow]; exact norm_prod_sub_prod_lt _ _ _ fun j _ => norm_pow_sub_pow_lt (hrc j) _
  have hA2 : ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * π' A - algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * π A‖ < ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * π A‖ := by
    rw [← mul_sub, norm_mul, norm_mul]; exact mul_lt_mul_of_pos_left hA (norm_pos_iff.2 hg₂)
  have hX := norm_sub_lt_norm_of_mul_eq hB hA2 h1 h2
  rw [← mul_sub, norm_mul, norm_mul] at hX
  exact lt_of_mul_lt_mul_left hX (norm_nonneg _)

theorem inSameUnitBall_of_comp_inclusion {C C' : ValuationChart (normValuation Ω) L} (hT : IsToricRefinement C C') (h : productChartRing C a ≤ productChartRing C' a)
    (π π' : productChartRing C' a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsCentredPoint (productChartRing C' a) C'.x π) (hπ' : IsCentredPoint (productChartRing C' a) C'.x π')
    (hS : InSameUnitBall C.x (π.comp (Subalgebra.inclusion h)) (π'.comp (Subalgebra.inclusion h))) :
    InSameUnitBall C'.x π π' := by
  have hxS : ∀ j, C.x j ∈ productChartRing C' a := fun j => h (ring_le_productChartRing C (C.x_mem j).1)
  have hrc : ∀ j, ‖π' ⟨C.x j, hxS j⟩ - π ⟨C.x j, hxS j⟩‖ < ‖π ⟨C.x j, hxS j⟩‖ := fun j => by
    have := hS.2 j ⟨C.x j, ring_le_productChartRing C (C.x_mem j).1⟩ rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this
  have hx2 : ∀ i (f : productChartRing C' a), (f : Ω) = C'.x i → ‖π' f - π f‖ < ‖π f‖ := by
    intro i f hf
    obtain ⟨γ, α, hγ, hα⟩ := hT.2.1 i
    exact norm_sub_lt_norm_of_eq_const_mul_monomial C.x hxS (boundaryCoord_ne_zero C) π π' hrc γ hγ α f (by rw [hf, hα]; rfl)
  refine ⟨?_, hx2⟩
  have hb : ∀ f, ‖π f‖ ≤ 1 := fun f => (hπ.1 f).1
  have hb' : ∀ f, ‖π' f‖ ≤ 1 := fun f => (hπ'.1 f).1
  have h1 : productChartRing C a ≤ closeSubalgebra π π' hb hb' := fun z hz => ⟨h hz, by
    have := hS.1 ⟨z, hz⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this⟩
  have hx0m : C'.x0 ∈ productChartRing C' a := ring_le_productChartRing C' C'.x0_mem.1
  have hx0c : ‖π' ⟨C'.x0, hx0m⟩ - π ⟨C'.x0, hx0m⟩‖ < ‖π ⟨C'.x0, hx0m⟩‖ := by
    let Pr : productChartRing C' a := ∏ i, (⟨C'.x i, ring_le_productChartRing C' (C'.x_mem i).1⟩ : productChartRing C' a)
    let g : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) := ⟨C'.π, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact C'.pi_lt.le)⟩
    have key : (⟨C'.x0, hx0m⟩ : productChartRing C' a) * Pr = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (productChartRing C' a) g := Subtype.ext (by
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, Subalgebra.coe_algebraMap, Pr]
      exact C'.prod_eq)
    have h1 := congrArg π key
    have h2 := congrArg π' key
    rw [map_mul, AlgHom.commutes] at h1 h2
    have hN : ‖π' Pr - π Pr‖ < ‖π Pr‖ := by
      simp only [Pr, map_prod]; exact norm_prod_sub_prod_lt _ _ _ fun i _ => hx2 i _ rfl
    have hg0 : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g ≠ 0 := by
      show algebraMap k Ω C'.π ≠ 0; exact (map_ne_zero _).2 C'.pi_ne
    have hP : ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g - algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g‖ < ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g‖ := by
      rw [sub_self, norm_zero]; exact norm_pos_iff.2 hg0
    exact norm_sub_lt_norm_of_mul_eq hN hP h1 h2
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x)) ≤ closeSubalgebra π π' hb hb' := Algebra.adjoin_le (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨hx0m, lt_of_lt_of_le hx0c (hb _)⟩
    · have hm : C'.x i ∈ productChartRing C' a := ring_le_productChartRing C' (C'.x_mem i).1
      exact ⟨hm, lt_of_lt_of_le (hx2 i ⟨_, hm⟩ rfl) (hb _)⟩)
  intro f
  have hz : (f : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (productChartRing C a ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x))) := by
    rw [← productChartRing_eq_centerSubalgebra_sup _ hT.2.2.2.2.1]; exact f.2
  obtain ⟨hz', hlt⟩ := mem_closeSub_of_mem_center (inv_mem_productChartRing_of_norm_eq_one (a := a) C') π π' hb hb' _ (centerSubalgebra_mono (sup_le h1 h2) hz)
  exact hlt

end
end UnitTimesMonomial
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
