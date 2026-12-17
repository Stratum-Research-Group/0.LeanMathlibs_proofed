import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPoint
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealMonomiality
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialMultipleIdeal

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem inv_coe_unit_mem (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {ν : Subalgebra vk.integer K} (u : νˣ) : ((u : ν) : K)⁻¹ ∈ ν :=
  ((hB.isU_iff _).2 u.isUnit).2.2

theorem isRankOneValuation_of_isDiscreteValuationRing (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {ν : Subalgebra vk.integer K} (hF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra ν) (hD : IsDiscreteValuationRing ν) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsRankOneValuation ν := by
  have hval : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra ν := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨a, ha⟩ : ν) ⟨b, hb⟩
    · right
      have hc' : a * (c : K) = b := congrArg Subtype.val hc
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hc'; exact hb0 hc'.symm
      have : (a / b)⁻¹ = (c : K) := by rw [inv_div, ← hc']; field_simp
      rw [this]; exact c.2
    · left
      have hc' : b * (c : K) = a := congrArg Subtype.val hc
      have : a / b = (c : K) := by rw [← hc']; field_simp
      rw [this]; exact c.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ν
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  refine ⟨hval, fun htop => hϖ.not_isUnit ((hB.isU_iff ϖ).1 ⟨ϖ.2, hϖ0, (fun w => by rw [htop]; trivial : ∀ w : K, w ∈ ν) _⟩), fun O' hO' hle => ?_⟩
  by_cases h : O' ≤ ν
  · exact Or.inl (le_antisymm h hle)
  right
  obtain ⟨y, hyO, hyν⟩ := Set.not_subset.1 h
  have hy0 : y ≠ 0 := by rintro rfl; exact hyν ν.zero_mem
  have hyi : y⁻¹ ∈ ν := (hval y).resolve_left hyν
  refine eq_top_iff.2 fun z _ => ?_
  by_cases hz : z ∈ ν
  · exact hle hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz ν.zero_mem
  have hzi : z⁻¹ ∈ ν := (hval z).resolve_left hz
  obtain ⟨kz, u, hkz⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨z⁻¹, hzi⟩ : ν))
    (fun h => inv_ne_zero hz0 (congrArg Subtype.val h)) hϖ
  obtain ⟨my, u', hmy⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨y⁻¹, hyi⟩ : ν))
    (fun h => inv_ne_zero hy0 (congrArg Subtype.val h)) hϖ
  have hkz' : z⁻¹ = ((u : ν) : K) * (ϖ : K) ^ kz := congrArg Subtype.val hkz
  have hmy' : y⁻¹ = ((u' : ν) : K) * (ϖ : K) ^ my := congrArg Subtype.val hmy
  have hu0 : ((u : ν) : K) ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)
  have hu'0 : ((u' : ν) : K) ≠ 0 := fun h0 => u'.ne_zero (Subtype.ext h0)
  have hmy0 : my ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hmy'
    apply hyν
    have := inv_coe_unit_mem hB u'
    rwa [← hmy', inv_inv] at this
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmy0
  have hc : ((u' : ν) : K) ^ kz * ((u : ν) : K)⁻¹ * (ϖ : K) ^ (m' * kz) ∈ ν :=
    ν.mul_mem (ν.mul_mem (ν.pow_mem (u' : ν).2 _) (inv_coe_unit_mem hB u)) (ν.pow_mem ϖ.2 _)
  have hzeq : z = ((u' : ν) : K) ^ kz * ((u : ν) : K)⁻¹ * (ϖ : K) ^ (m' * kz) * y ^ kz := by
    have h1 : ((u' : ν) : K) ^ kz * ((u : ν) : K)⁻¹ * (ϖ : K) ^ (m' * kz) * y ^ kz * z⁻¹ = 1 := by
      rw [hkz']
      calc ((u' : ν) : K) ^ kz * ((u : ν) : K)⁻¹ * (ϖ : K) ^ (m' * kz) * y ^ kz * (((u : ν) : K) * (ϖ : K) ^ kz)
          = (((u' : ν) : K) * (ϖ : K) ^ (m' + 1)) ^ kz * y ^ kz * (((u : ν) : K)⁻¹ * ((u : ν) : K)) := by ring
        _ = y⁻¹ ^ kz * y ^ kz := by rw [← Nat.succ_eq_add_one, ← hmy', inv_mul_cancel₀ hu0, mul_one]
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy0, one_pow]
    calc z = (((u' : ν) : K) ^ kz * ((u : ν) : K)⁻¹ * (ϖ : K) ^ (m' * kz) * y ^ kz * z⁻¹) * z := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc _ z⁻¹, inv_mul_cancel₀ hz0, mul_one]
  rw [hzeq]
  exact O'.mul_mem (hle hc) (O'.pow_mem hyO _)
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : IdealSheaf L.valuation L.FormField} {G Y : ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : IdealSheaf L.valuation L.FormField}

theorem mem_spec_of_isVerticalHeightOneLocalization (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {ν : Subalgebra L.valuation.integer L.FormField} (h : IsVerticalHeightOneLocalization L ξ ν) : ν ∈ spec ξ :=
  hB.spec_iff.2 ⟨hB.loc_iff.2 h.2.2.2.toIsLocalRing, h.2.1⟩

theorem mem_modelSpace_of_isVerticalHeightOneLocalization (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : VerticalSetting A L 𝔰 G Y ξ φ) {ν : Subalgebra L.valuation.integer L.FormField} (h : IsVerticalHeightOneLocalization L ξ ν) : ν ∈ Y := by
  obtain ⟨affineChart, -, hξA0, hA0Y⟩ := hV.op.2 ξ hV.memY
  exact hA0Y (hB.trans hξA0 (mem_spec_of_isVerticalHeightOneLocalization hB h))

theorem finite_setOf_isVerticalHeightOneLocalization (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hK : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation) (hV : VerticalSetting A L 𝔰 G Y ξ φ) : {ν | IsVerticalHeightOneLocalization L ξ ν}.Finite := by
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.op.2 ξ hV.memY
  refine (hK.fin hA0 (MonomialIdealExponents.uniformizerForm_mem affineChart) VerticalResolutionHypotheses.uniformizerForm_ne_zero).subset fun ν hν => ?_
  have hνA0 := hB.trans hξA0 (mem_spec_of_isVerticalHeightOneLocalization hB hν)
  exact ⟨hνA0, isRankOneValuation_of_isDiscreteValuationRing hB (hB.pt ⟨affineChart, hA0, hνA0⟩).2.2.1 hν.2.2.2, hν.2.2.1.2⟩

theorem containsUniformizerPow_monomialMultipleIdeal (hV : VerticalSetting A L 𝔰 G Y ξ φ) {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ) : ContainsUniformizerPow L Y (monomialMultipleIdeal L ξ x) := by
  obtain ⟨n, hn⟩ := (hx.2.2 (Submodule.subset_span (Set.mem_singleton _) : L.uniformizerForm ∈ span ξ {L.uniformizerForm})).2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨n, fun S _ => ⟨S.pow_mem (MonomialIdealExponents.uniformizerForm_mem S) n, fun ν hν _ => ?_⟩⟩
  exact Submodule.mem_span_singleton.2 ⟨⟨b, hν.1 b.2⟩, by rw [← hb]; rfl⟩

theorem isStrictlyStable_monomialMultipleIdeal (hK : LevelModelStrictStability g) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : VerticalSetting A L 𝔰 G Y ξ φ) {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ) :
    IsStrictlyStable A L Y (monomialMultipleIdeal L ξ x) := by
  intro S hS p hp f hf d
  have hK' := hK A L 𝔰 hV.ok hV.mod
  obtain ⟨c, hc, hce⟩ := hK'.1 S (hV.op.1 hS) p hp f hf.1 d
  refine ⟨c, ⟨hc, fun ν hν hSν => ?_⟩, hce⟩
  have hmono : IsMonomialAt L (fun R => span R {x}) ν :=
    MonomialIdealExponents.isMonomialAt_of_eq_span rfl (Set.singleton_subset_iff.2 (MonomialIdealExponents.monomialsAtPoint_mono hν.1 hx))
  have hst := hK'.2.1 {ν} (fun R => span R {x}) (Set.singleton_subset_iff.2 (hV.op.1 (mem_modelSpace_of_isVerticalHeightOneLocalization hB hV hν)))
    (by rintro R rfl; exact hmono)
  have hpν : IsPresentationAt A L ν p := by
    rcases hp with h | ⟨m, hm, i, rfl, hle⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, i, rfl, hle.trans hSν⟩
  obtain ⟨c', hc', hce'⟩ := hst ν rfl p hpν f (hf.2 ν hν hSν) d
  have : c = c' := L.incl.injective (hce.trans hce'.symm)
  rw [this]; exact hc'
end

variable {kk : Type u} [Field kk]

def MonomialMultipleIdealCoherent (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ x ∈ monomialsAtPoint L ξ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y (monomialMultipleIdeal L ξ x)

end Desingularization.SemistableReduction.LevelIdeals.MonomialMultipleIdeal
