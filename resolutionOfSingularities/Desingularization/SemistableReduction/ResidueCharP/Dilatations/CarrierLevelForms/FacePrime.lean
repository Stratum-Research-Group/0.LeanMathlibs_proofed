import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialsUnitTimesTerm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

theorem mem_map_span_of_mem_span {P A : Subalgebra vk.integer K} (h : P ≤ A) (T : Set K) (hT : T ⊆ P) (x : K)
    (hx : x ∈ Submodule.span A T) :
    ∃ hxA : x ∈ A, (⟨x, hxA⟩ : A) ∈ (Ideal.span {y : P | (y : K) ∈ T}).map (Subalgebra.inclusion h).toRingHom := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact ⟨h (hT hy), Ideal.mem_map_of_mem (Subalgebra.inclusion h).toRingHom
      (Ideal.subset_span (show (⟨y, hT hy⟩ : P) ∈ {y : P | (y : K) ∈ T} from hy))⟩
  | zero => exact ⟨A.zero_mem, Ideal.zero_mem _⟩
  | add y w _ _ hy hw =>
    obtain ⟨h1, h2⟩ := hy
    obtain ⟨h3, h4⟩ := hw
    exact ⟨A.add_mem h1 h3, Ideal.add_mem _ h2 h4⟩
  | smul c y _ hy =>
    obtain ⟨h1, h2⟩ := hy
    exact ⟨A.mul_mem c.2 h1, Ideal.mul_mem_left _ c h2⟩
end

theorem mem_map_of_algebraMap_mul_mem_map_of_etale (P A : Type u) [CommRing P] [CommRing A] [Algebra P A] [Algebra.Etale P A] (I : Ideal P) [IsDomain (P ⧸ I)]
    (x : P) (b : A) (hxI : x ∉ I) (hbx : algebraMap P A x * b ∈ I.map (algebraMap P A)) : b ∈ I.map (algebraMap P A) := by
  haveI : Algebra.Etale (P ⧸ I) (A ⧸ I.map (algebraMap P A)) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have hx0 : Ideal.Quotient.mk I x ≠ 0 := fun h => hxI (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hz : (Ideal.Quotient.mk I x) • (Ideal.Quotient.mk (I.map (algebraMap P A)) b) = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hbx
  have : Module.IsTorsionFree (P ⧸ I) (A ⧸ I.map (algebraMap P A)) := inferInstance
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((smul_eq_zero.1 hz).resolve_left hx0)

theorem nonUnitMemFacePrime : NonUnitMemFacePrime.{u} := by
  intro kk _ g K _ _ L A' r s m t e z hch ξ hξ hspan x hx
  classical
  obtain ⟨-, hm, ⟨hPA, hEt⟩, hli⟩ := id hch
  have hloc := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ
  have hAξ : A' ≤ ξ := hloc.2.1
  have hface := MonomialResidues.isFace_unitFace (z := z) hPA hAξ
  have hQ := faceQuotientIsNormalDomain kk g g.E₀ K L r s m t e z hm hli _ hface
  have hM := logChartMonomialsUnitTimesTerm_of_logChartFaceIdealPrime logChartFaceIdealPrime.{u}
  let T : Set L.FormField := {y | ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ unitFace L t e ξ, y = monomialTerm e q}
  have hTP : T ⊆ logChartAlgebra L t e z := by
    rintro _ ⟨q, hq, rfl⟩
    exact MonomialResidues.monomialTerm_mem_logChartAlgebra hq.1.1
  have hmonT : nonunitsIn ξ ∩ monomialsAtPoint L ξ ⊆ span ξ T := by
    rintro y ⟨hyN, hyM⟩
    obtain ⟨q, hq, hq0, hU⟩ := hM kk g g.E₀ K L A' r s m t e z hch ξ hξ y hyM
    have hyeq : y = (y / monomialTerm e q) * monomialTerm e q := by rw [div_mul_cancel₀ _ (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0)]
    have hqF : q ∉ unitFace L t e ξ := by
      rintro ⟨-, hqU⟩
      exact hyN.2 (by rw [hyeq]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hU hqU)
    rw [hyeq]
    exact Submodule.smul_mem _ (⟨_, hU.1⟩ : ξ) (Submodule.subset_span ⟨q, ⟨⟨hq, hq0⟩, hqF⟩, rfl⟩)
  have hxT : (x : L.FormField) ∈ span ξ T := by
    rw [hspan] at hx
    exact Submodule.span_le.2 hmonT hx
  obtain ⟨b, hbA, hbU, hbx⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf hloc.2).1 hxT
  letI : Algebra (logChartAlgebra L t e z) A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  haveI : Algebra.Etale (logChartAlgebra L t e z) A' := hEt
  haveI : IsDomain (logChartAlgebra L t e z ⧸ faceComplementIdeal L t e z (unitFace L t e ξ)) := hQ.1
  haveI : IsLocalRing ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc.1
  have hJle : (faceComplementIdeal L t e z (unitFace L t e ξ)).map (algebraMap (logChartAlgebra L t e z) A') ≤
      (IsLocalRing.maximalIdeal ξ).comap (Subalgebra.inclusion hAξ).toRingHom := by
    rw [Ideal.map_le_iff_le_comap, faceComplementIdeal, Ideal.span_le]
    rintro y ⟨q, hq, hy⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff_isUnit]
    show ¬ IsUnitIn ξ (y : L.FormField)
    rw [hy]
    exact fun hU => hq.2 ⟨hq.1, hU⟩
  by_contra hxI
  obtain ⟨hbxA, hbxJ⟩ := mem_map_span_of_mem_span hPA T hTP (b * x) hbx
  have hbJ : (⟨b, hbA⟩ : A') ∈ (faceComplementIdeal L t e z (unitFace L t e ξ)).map (algebraMap (logChartAlgebra L t e z) A') := by
    refine mem_map_of_algebraMap_mul_mem_map_of_etale (logChartAlgebra L t e z) A' _ x _ hxI ?_
    have : algebraMap (logChartAlgebra L t e z) A' x * ⟨b, hbA⟩ = ⟨b * x, hbxA⟩ := Subtype.ext (mul_comm _ _)
    rw [this]
    exact hbxJ
  have := hJle hbJ
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff_isUnit] at this
  exact this hbU

end Desingularization.SemistableReduction.LevelIdeals
