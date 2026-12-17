import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.DivisionWithRemainder
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.AlgebraicExtension

theorem algebraic_extension {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω]
    (hM : ExistsEtaleSemistableChart k Ω w) : IsAlgebraicValuationExtension k Ω w := by
  classical
  intro l K' C s z h r' c' π' x0' x' y' R' hK' hR' hz hs hπ hπlt hprod hx0 hx' hy' hsI hxy hmin hhz hxv hr hs' hdim
  obtain ⟨B0, hB0, hRB⟩ := C.exists_isAffine
  have hsz : ∀ a ∈ insert z s, w a ≤ 1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [hz, hs a ha]
  have hB := hB0.sup_adjoin (insert z s) hsz
  rw [Finset.coe_insert, ← hK'] at hB
  have hctr : center w (B0 ⊔ Algebra.adjoin (valuationRing k w) (insert z (s : Set Ω))) = R' := by
    rw [hR', hRB, center_sup_center]
  have hB1 : ∀ f ∈ C.R ⊔ Algebra.adjoin (valuationRing k w) (insert z (s : Set Ω)), w f ≤ 1 :=
    sup_adjoin_le_one (fun f hf => C.le_one hf) (by
      intro a ha
      rcases ha with rfl | ha
      exacts [hz, hs a ha])
  have hle : ∀ f ∈ R', w f ≤ 1 := hR' ▸ center_le_one hB1
  have hRR : C.R ≤ R' := hR' ▸ (le_sup_left.trans (le_center _))
  have hzR : z ∈ R' := hR' ▸ le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) (insert z (s : Set Ω)) ≤ _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hu : ∀ i, initialGenerators x0' x' y' i ∈ R' ∧ w (initialGenerators x0' x' y' i) < 1 := by
    rintro (_ | i | j)
    exacts [hx0, hx' i, hy' j]
  have hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → (∀ i, w (H.coeff i) < 1) →
      initialIdealCenter R' (initialGenerators x0' x' y') (H.eval z) := fun H hH h1 =>
    valuation_coeff_lt hRR hzR hxy (fun f hf h1 => C.xy_mem_ideal hf h1) hH h1
  have hmax := isMaximal hR' hB1 hu hsI (fun H hH h1 => exists_div_remainder hRR hzR hu hle hmin hhz hsmall hH h1)
  obtain ⟨C', hC'R, hC'xy, hC'pi⟩ := hM K' (B0 ⊔ Algebra.adjoin (valuationRing k w) (insert z (s : Set Ω))) r' c' C.s π' x0' x' y' C.W
    hB hπ hπlt hprod (by rw [hctr]; exact hx0) (by rw [hctr]; exact hx') (by rw [hctr]; exact hy')
    (fun l => by rw [hctr]; exact hRR (C.W_mem l)) (by rw [hctr]; exact hmax) hxv C.resIndep hr hs' hdim
  exact ⟨C', hC'R.trans hctr, hC'xy, hC'pi⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
