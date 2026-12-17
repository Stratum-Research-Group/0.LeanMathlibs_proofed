import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPointSpan
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_prime_stratum_of_isInClosedFiber (hM : LogChartMonomialsUnitTimesTerm.{u}) (L : FunctionFieldFormOver g B K) {A' R : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ}
    {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField} (hA : IsLogChartWith L A' t e z) (hRA : R ∈ spec A') (hV : IsInClosedFiber L R) :
    ∃ P : Ideal R, P.IsPrime ∧ (∀ x (hx : x ∈ monomialsAtPoint L R), ¬ IsUnitIn R x → (⟨x, hx.1⟩ : R) ∈ P) ∧ localizationAt R P ∈ spec A' ∧
      IsInClosedFiber L (localizationAt R P) ∧ nonunitsIn (localizationAt R P) = span (localizationAt R P) (nonunitsIn (localizationAt R P) ∩ monomialsAtPoint L (localizationAt R P)) := by
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hAR : A' ≤ R := by
    obtain ⟨p, -, rfl⟩ := hRA
    exact self_le_localizationAt A' p
  let T := nonUnitFaceTerms L t e R
  let P := spanIdeal R T
  have hPr := logChartFaceIdealPrime kk g B K L A' r s m t e z hA R hRA (unitFace L t e R) (isFace_unitFace_of_isLogChartWith L hA hAR) subset_rfl
  have hP : P.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h => hPr.1 ?_, fun {x y} hxy => ?_⟩
    · have h' := mem_spanIdeal.1 h
      rw [OneMemClass.coe_one] at h'
      exact h'
    · have h' := mem_spanIdeal.1 hxy
      rw [MulMemClass.coe_mul] at h'
      exact (hPr.2 x x.2 y y.2 h').imp (fun h => mem_spanIdeal.2 h) (fun h => mem_spanIdeal.2 h)
  have hmono : ∀ x (hx : x ∈ monomialsAtPoint L R), ¬ IsUnitIn R x → (⟨x, hx.1⟩ : R) ∈ P := by
    intro x hx hnu
    obtain ⟨q, hq, hq0, hu⟩ := hM kk g B K L A' r s m t e z hA R hRA x hx
    have hT0 : monomialTerm e q ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
    have hTR := monomialTerm_mem_of_le_of_isLogChartWith L hA hAR hq
    have hxe : x = x / monomialTerm e q * monomialTerm e q := (div_mul_cancel₀ x hT0).symm
    have hnf : q ∉ unitFace L t e R := fun hf => hnu (by
      rw [hxe]
      exact (isUnitIn_mul_iff hu.1 hTR).2 ⟨hu, hf.2⟩)
    refine mem_spanIdeal.2 ?_
    show x ∈ span R T
    rw [hxe]
    exact mul_mem_span_of_mem_subalgebra hu.1 (Submodule.subset_span ⟨q, ⟨⟨hq, hq0⟩, hnf⟩, rfl⟩)
  have hξR : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
  have hRξ : R ≤ localizationAt R P := self_le_localizationAt R P
  have hpis : L.uniformizerForm ∈ nonunitsIn (localizationAt R P) := by
    have h := mem_nonunitsIn_localizationAt_of_mem hP (hmono L.uniformizerForm (uniformizerForm_mem_monomialsAtPoint L R) hV.2)
    exact h
  refine ⟨P, hP, hmono, hB.trans hRA hξR, hpis, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨a, b, hb, ha, h⟩ := exists_mul_eq_of_mem_nonunitsIn_localizationAt hP hx
    have hb0 : (b : L.FormField) ≠ 0 := fun h0 => hb (by
      rw [show b = 0 from Subtype.ext h0]
      exact P.zero_mem)
    have hxe : x = (b : L.FormField)⁻¹ * a := by
      rw [← h]
      field_simp
    have haT : (a : L.FormField) ∈ span (localizationAt R P) T := mem_span_of_subalgebra_le hRξ (mem_spanIdeal.1 ha)
    have hxT : x ∈ span (localizationAt R P) T := by
      rw [hxe]
      exact mul_mem_span_of_mem_subalgebra (inv_mem_localizationAt_of_not_mem hb) haT
    refine mem_span_of_subset (fun y hy => ?_) hxT
    obtain ⟨q, hq, rfl⟩ := hy
    have hTR := monomialTerm_mem_of_le_of_isLogChartWith L hA hAR hq.1.1
    refine ⟨?_, monomialTerm_mem_monomialsAtPoint L hA (hAR.trans hRξ) hq.1⟩
    have hmem : (⟨monomialTerm e q, hTR⟩ : R) ∈ P :=
      mem_spanIdeal.2 (Submodule.subset_span (show monomialTerm e q ∈ nonUnitFaceTerms L t e R from ⟨q, hq, rfl⟩))
    exact mem_nonunitsIn_localizationAt_of_mem hP hmem
  · have hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (localizationAt R P) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec hB hξR
    intro x hx
    have h := mem_span_of_subset (R := localizationAt R P)
      (Set.inter_subset_left (s := nonunitsIn (localizationAt R P)) (t := monomialsAtPoint L (localizationAt R P))) hx
    rw [hB.nonU_add hloc] at h
    exact h
end

end Desingularization.SemistableReduction.LevelIdeals
