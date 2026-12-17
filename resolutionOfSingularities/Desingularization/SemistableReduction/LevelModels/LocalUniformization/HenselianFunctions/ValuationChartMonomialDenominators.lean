import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointOnAdjoinEmpty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace AdjoinEmptyPoint

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isAffineModel_imageSubalgebra (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) (Y : PushedEmbedding X) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hSD : S ≤ (adjoinEmpty Y).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
    (hfg : S.FG) (hle : S ≤ preimageSubalgebra (pointOnAdjoinEmpty Y) ValuationLeOneSubalgebra.valuationLeOneSubalgebra) (hfr : IntermediateField.adjoin k (S : Set Ω) = adjoinEmpty Y) :
    IsAffineModel (normValuation Ω) (pointOnAdjoinEmpty Y).fieldRange (imageSubalgebra (pointOnAdjoinEmpty Y) S) := by
  refine ⟨?_, fun f hf => imageSubalgebra_le_of_le_preimageSubalgebra hle hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · have h1 : (S.comap ((adjoinEmpty Y).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).FG := by
      refine Subalgebra.fg_of_fg_map _ ((adjoinEmpty Y).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) Subtype.val_injective ?_
      rw [Subalgebra.map_comap_eq, inf_eq_left.2 (fun x hx => ⟨⟨x, hSD hx⟩, rfl⟩)]
      exact hfg
    exact h1.map _
  · obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    obtain ⟨g, hg, h, hh, hz⟩ := (ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq.2 hfr (z : Ω)).1 z.2
    have hzz : z = ⟨g, hSD hg⟩ / ⟨h, hSD hh⟩ := Subtype.ext (by rw [hz]; rfl)
    refine ⟨_, mem_imageSubalgebra ⟨g, hSD hg⟩ hg, _, mem_imageSubalgebra ⟨h, hSD hh⟩ hh, ?_⟩
    rw [hzz, map_div₀]
  · rintro ⟨g, ⟨yg, -, rfl⟩, h, ⟨yh, -, rfl⟩, rfl⟩
    exact AlgHom.mem_fieldRange.2 ⟨yg / yh, map_div₀ _ _ _⟩

theorem exists_valuationChart_hasMonomialDenominatorsOver [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) (Y : PushedEmbedding X) (hY : PreservesCenterAndLowersCorank Y)
    (hE : HasMonomialLocalUniformization (normValuation Ω) (pointOnAdjoinEmpty Y).fieldRange) :
    ∃ (A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (R₁ : ValuationChart (normValuation Ω) (pointOnAdjoinEmpty Y).fieldRange), IsAffineModel (normValuation Ω) K A₁ ∧
      (X.C₁.R : Set Ω) = localizationAtCenter (normValuation Ω) A₁ ∧
      (∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → pointOnAdjoinEmpty Y f ∈ R₁.R ∧ (X.C₃.IsMonomial f → R₁.IsMonomial (pointOnAdjoinEmpty Y f))) ∧ R₁.IsMonomial Y.u ∧
      R₁.HasMonomialDenominatorsOver (imageSubalgebra (pointOnAdjoinEmpty Y) (A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range (![] : Fin 0 → Ω))))) := by
  classical
  obtain ⟨A₁, hA₁, hR₁⟩ := X.C₁.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨B₃, hB₃, hR₃⟩ := X.C₃.exists_isAffineModel_eq_centerSubalgebra
  have h13 : X.C₁.IsRefinedBy X.C₃ := (X.h₂ true).le.trans (X.h₃ true).le
  have hR13 : X.C₁.R ≤ X.C₃.R := h13.ring_le
  have hB3R : B₃ ≤ X.C₃.R := hR₃ ▸ le_centerSubalgebra B₃
  have hA1R : A₁ ≤ X.C₁.R := hR₁ ▸ le_centerSubalgebra A₁
  have hins : insert Y.u (Set.range (![] : Fin 0 → Ω)) = (({Y.u} : Finset Ω) : Set Ω) := by
    ext x; simp
  set U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range (![] : Fin 0 → Ω))) with hU
  set S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := U ⊔ B₃ with hS
  have hUD : U ≤ (adjoinEmpty Y).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := sup_le (fun x hx => mem_adjoinEmpty_of_mem_base Y (hA₁.le_restrictScalars hx))
    (Algebra.adjoin_le fun x hx => by
      rw [hins, Finset.coe_singleton, Set.mem_singleton_iff] at hx; rw [hx]; exact gaussVariable_mem_adjoinEmpty Y)
  have hSD : S ≤ (adjoinEmpty Y).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := sup_le hUD (fun x hx => mem_adjoinEmpty_of_mem_base Y (hB₃.le_restrictScalars hx))
  have hu1 : ‖Y.u‖ < 1 := by rw [norm_gaussVariable_eq_radius]; exact_mod_cast Y.ru_lt
  have hu0 : Y.u ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_gaussVariable_eq_radius]; exact_mod_cast Y.ru_pos.ne')
  have hv3 : ∀ x (hx : x ∈ X.C₃.R), x ∈ preimageSubalgebra (pointOnAdjoinEmpty Y) ValuationLeOneSubalgebra.valuationLeOneSubalgebra := fun x hx =>
    mem_preimageSubalgebra (⟨x, mem_adjoinEmpty_of_mem_base Y (X.C₃.mem_field_of_mem_ring hx)⟩ : adjoinEmpty Y) (normValuation_le_one_iff.2 (norm_le_one_and_norm_sub_lt_one_of_mem_thirdChart Y hY _ hx).1)
  have hSv : S ≤ preimageSubalgebra (pointOnAdjoinEmpty Y) ValuationLeOneSubalgebra.valuationLeOneSubalgebra := by
    refine sup_le (sup_le (fun x hx => hv3 x (hR13 (hA1R hx))) (Algebra.adjoin_le fun x hx => ?_))
      (fun x hx => hv3 x (hB3R hx))
    rw [hins, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
    exact mem_preimageSubalgebra (⟨Y.u, gaussVariable_mem_adjoinEmpty Y⟩ : adjoinEmpty Y) (normValuation_le_one_iff.2 (by rw [pointOnAdjoinEmpty_gaussVariable]; exact hu1.le))
  have hSfg : S.FG := by
    refine (hA₁.1.sup ?_).sup hB₃.1
    rw [hins]; exact Subalgebra.fg_adjoin_finset _
  have huS : Y.u ∈ S := (le_sup_left : U ≤ S) ((le_sup_right : _ ≤ U) (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hfr : IntermediateField.adjoin k (S : Set Ω) = adjoinEmpty Y := by
    refine le_antisymm ((adjoin_le_iff).2 fun x hx => hSD hx) (sup_le (sup_le ?_ ?_) ?_)
    · rw [← ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq.1 hA₁.2.2]
      exact adjoin.mono _ _ _ fun x hx => (le_sup_left : U ≤ S) ((le_sup_left : A₁ ≤ U) hx)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact subset_adjoin k _ huS
    · rw [adjoin_le_iff]; rintro _ ⟨i, _⟩; exact i.elim0
  have hA' := isAffineModel_imageSubalgebra hw Y S hSD hSfg hSv hfr
  let xD : Fin X.C₃.r → adjoinEmpty Y := fun i => ⟨X.C₃.x i, mem_adjoinEmpty_of_mem_base Y (X.C₃.mem_field_of_mem_ring (X.C₃.x_mem i).1)⟩
  let Ψ : Finset Ω := insert Y.u (Finset.univ.image fun i => pointOnAdjoinEmpty Y (xD i))
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ (pointOnAdjoinEmpty Y).fieldRange ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨⟨⟨Y.u, gaussVariable_mem_adjoinEmpty Y⟩, pointOnAdjoinEmpty_gaussVariable Y⟩, hu0⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
      refine ⟨⟨_, rfl⟩, (map_ne_zero _).2 fun h => X.C₃.boundaryCoord_ne_zero i ?_⟩
      simpa [xD] using congrArg Subtype.val h
  obtain ⟨R₁, hDen', hSees⟩ := hE _ hA' Ψ hΨ
  have hA'R : imageSubalgebra (pointOnAdjoinEmpty Y) S ≤ R₁.R := hDen'.1
  have hseex : ∀ i, R₁.IsAdaptedMonomial (pointOnAdjoinEmpty Y (xD i)) := fun i =>
    hSees _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hQR3 : ∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → pointOnAdjoinEmpty Y f ∈ R₁.R := by
    intro f hf
    rw [hR₃] at hf
    obtain ⟨g, hg, h, hh, h1, hfe⟩ := mem_centerSubalgebra.1 hf
    let g' : adjoinEmpty Y := ⟨g, mem_adjoinEmpty_of_mem_base Y (hB₃.le_restrictScalars hg)⟩
    let h' : adjoinEmpty Y := ⟨h, mem_adjoinEmpty_of_mem_base Y (hB₃.le_restrictScalars hh)⟩
    have hfe' : f = g' / h' := Subtype.ext (by rw [hfe]; rfl)
    have hQh : normValuation Ω (pointOnAdjoinEmpty Y h') = 1 := normValuation_pointOnAdjoinEmpty_eq_one Y hY h' (hB3R hh) h1
    rw [hfe', map_div₀, div_eq_mul_inv]
    exact mul_mem (hA'R (mem_imageSubalgebra g' ((le_sup_right : B₃ ≤ S) hg)))
      (R₁.inv_mem_of_valuation_eq_one (hA'R (mem_imageSubalgebra h' ((le_sup_right : B₃ ≤ S) hh))) hQh)
  have hmono : ∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → X.C₃.IsMonomial f → R₁.IsMonomial (pointOnAdjoinEmpty Y f) := by
    intro f hf hM
    obtain ⟨γ, hγ0, e, he, he1, α, hfe⟩ := hM
    let e' : adjoinEmpty Y := ⟨e, mem_adjoinEmpty_of_mem_base Y (X.C₃.mem_field_of_mem_ring he)⟩
    have hfe' : f = algebraMap k (adjoinEmpty Y) γ * e' * ∏ i, xD i ^ α i := Subtype.ext (by rw [hfe]; push_cast; rfl)
    rw [hfe', map_mul, map_mul, map_prod, AlgHom.commutes]
    refine ((R₁.isMonomial_algebraMap hγ0).mul (R₁.isMonomial_of_valuation_eq_one (hQR3 e' he) (normValuation_pointOnAdjoinEmpty_eq_one Y hY e' he he1))).mul (ValuationChart.IsMonomial.prod _ fun i _ => ?_)
    rw [map_zpow₀]; exact (hseex i).1.zpow _
  refine ⟨A₁, R₁, hA₁, by rw [hR₁]; rfl, fun f hf => ⟨hQR3 f hf, hmono f hf⟩,
    (hSees _ (Finset.mem_insert_self _ _)).1, ?_⟩
  obtain ⟨Dn, hADn, hDn⟩ := R₁.exists_subalgebra_mem_iff_hasMonomialDenominator (imageSubalgebra (pointOnAdjoinEmpty Y) U)
  have hUR : imageSubalgebra (pointOnAdjoinEmpty Y) U ≤ R₁.R := (imageSubalgebra_mono (le_sup_left : U ≤ S)).trans hA'R
  have hC1 : ∀ y : adjoinEmpty Y, (y : Ω) ∈ X.C₁.R → R₁.HasMonomialDenominator (imageSubalgebra (pointOnAdjoinEmpty Y) U) (pointOnAdjoinEmpty Y y) := by
    intro y hy
    rw [hR₁] at hy
    obtain ⟨g, hg, h, hh, h1, hye⟩ := mem_centerSubalgebra.1 hy
    let g' : adjoinEmpty Y := ⟨g, mem_adjoinEmpty_of_mem_base Y (hA₁.le_restrictScalars hg)⟩
    let h' : adjoinEmpty Y := ⟨h, mem_adjoinEmpty_of_mem_base Y (hA₁.le_restrictScalars hh)⟩
    have hye' : y = g' / h' := Subtype.ext (by rw [hye]; rfl)
    have hgU : pointOnAdjoinEmpty Y g' ∈ imageSubalgebra (pointOnAdjoinEmpty Y) U := mem_imageSubalgebra g' ((le_sup_left : A₁ ≤ U) hg)
    have hhU : pointOnAdjoinEmpty Y h' ∈ imageSubalgebra (pointOnAdjoinEmpty Y) U := mem_imageSubalgebra h' ((le_sup_left : A₁ ≤ U) hh)
    have hQh : normValuation Ω (pointOnAdjoinEmpty Y h') = 1 := normValuation_pointOnAdjoinEmpty_eq_one Y hY h' (hR13 (hA1R hh)) h1
    rw [hye', map_div₀]
    exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem hgU) (ValuationChart.HasMonomialDenominator.of_mem hhU) (R₁.isMonomial_of_valuation_eq_one (hUR hhU) hQh)
  have hC3 : ∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → R₁.HasMonomialDenominator (imageSubalgebra (pointOnAdjoinEmpty Y) U) (pointOnAdjoinEmpty Y f) := by
    intro f hf
    obtain ⟨b, hb, hbM, hfb⟩ := h13.1.2 f hf
    let b' : adjoinEmpty Y := ⟨b, mem_adjoinEmpty_of_mem_base Y (X.C₁.mem_field_of_mem_ring hb)⟩
    have hbm : R₁.IsMonomial (pointOnAdjoinEmpty Y b') := hmono b' (hR13 hb) hbM
    have hfb' : ((f * b' : adjoinEmpty Y) : Ω) ∈ X.C₁.R := hfb
    have : pointOnAdjoinEmpty Y f = pointOnAdjoinEmpty Y (f * b') / pointOnAdjoinEmpty Y b' := by
      rw [map_mul, mul_div_assoc, div_self hbm.ne_zero, mul_one]
    rw [this]
    exact ValuationChart.HasMonomialDenominator.div (hC1 _ hfb') (hC1 b' hb) hbm
  have hSDn : S ≤ preimageSubalgebra (pointOnAdjoinEmpty Y) Dn := by
    refine sup_le (fun x hx => mem_preimageSubalgebra (⟨x, hUD hx⟩ : adjoinEmpty Y) (hADn (mem_imageSubalgebra _ hx))) (fun x hx => ?_)
    exact mem_preimageSubalgebra (⟨x, mem_adjoinEmpty_of_mem_base Y (hB₃.le_restrictScalars hx)⟩ : adjoinEmpty Y) ((hDn _).2 (hC3 _ (hB3R hx)))
  exact ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hDen' hUR fun g hg => (hDn g).1 (imageSubalgebra_le_of_le_preimageSubalgebra hSDn hg)

end
end AdjoinEmptyPoint
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
