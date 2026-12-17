import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealPresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

lemma one_mem_span_of_inv_mem {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S : Set K} {f : K}
    (hf : f ∈ S) (h0 : f ≠ 0) (hinv : f⁻¹ ∈ R) : (1 : K) ∈ span R S := by
  have h : (⟨f⁻¹, hinv⟩ : R) • f ∈ Submodule.span R S := Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have e : (⟨f⁻¹, hinv⟩ : R) • f = 1 := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ h0
  rw [e] at h
  exact h

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma integralClosure_eq_of_principal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} {R : Subalgebra vk.integer A.K}
    (hR : R ∈ A.variety) (hp : IsPrincipalAt J R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) = J R := by
  obtain ⟨g, hg⟩ := hp
  rw [hg, hIc.span.2.1, hIc.princ (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1]

lemma isStrictlyStable_boundaryIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) : IsStrictlyStable A.c A.F.π := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv R hR
  · intro f hf d
    have e := hI.pull_self A.F.var A.F.idl hR
    have h := A.c.πst m hm R hR p hp f (by rw [e]; exact hf) d
    rw [e, integralClosure_eq_of_principal hB hV hIc A hR (A.pp R hR)] at h
    exact h

lemma isStrictlyStable_integralClosure_radical (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hM : ModelProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk)
    (hStableIdealBasicProperties : StableIdealBasicProperties vk) (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) (h : A.IsStableIdeal J) :
    A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) ∧ IsStrictlyStable A.c (radicalIdeal J) := by
  have hst : A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) :=
    ((hStableIdealBasicProperties A.K A.j A.F A.F.X A.F.X A.c (hM.self A.F).1 (isOpenIn_self hV A.F.var) A.F.inv).1 J h).1
  refine ⟨hst, isStrictlyStable_of_isStableIdeal hT A hst fun R _ => (hIc.span.2.2.2).subset, ?_⟩
  intro R hR p hp
  have hJR : J R ⊆ R := (hI.at_pt (isOpenIn_self hV A.F.var) h.1.1 hR).1
  have hkR := mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp
  show MapsCoeffsInto p.τ (radical R (J R))
  apply hK.krad p.τ hkR hJR
  intro f hf d
  rcases hp with rfl | ⟨m, hm, hp⟩
  · have h1 := torusPresentation_mapsCoeffsInto hT A h R hR f hf d
    exact mem_radical_of_mem (hJR h1) h1
  · exact hIc.sub (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1 hJR (h.2 m hm R hR p hp f hf d)

lemma isStrictlyStable_mul_add_pow (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) (I J : IdealSheaf vk A.K)
    (hI' : IsStrictlyStable A.c I) (hJ' : IsStrictlyStable A.c J) :
    IsStrictlyStable A.c (idealMul I J) ∧ IsStrictlyStable A.c (idealAdd I J) ∧ ∀ n, IsStrictlyStable A.c (idealPow I n) := by
  refine ⟨fun R hR p hp => ?_, fun R hR p hp => ?_, fun n R hR p hp => ?_⟩
  · exact mapsCoeffsInto_span_mul hK p.τ (mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp) (hI' R hR p hp) (hJ' R hR p hp)
  · exact mapsCoeffsInto_span hK p.τ (mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp) (mapsCoeffsInto_union (hI' R hR p hp) (hJ' R hR p hp))
  · exact mapsCoeffsInto_span_pow hK p.τ (mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp) (hI' R hR p hp) n

lemma isStrictlyStable_closureIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (A : LocalizedFrame vk) (ξ : Subalgebra vk.integer A.K) (hξ : ξ ∈ A.variety)
    (hN : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → MapsCoeffsInto p.τ (nonunitsIn ξ)) : IsStrictlyStable A.c (closureIdeal ξ) := by
  intro R hR p hp f hf d
  refine ⟨mapsCoeffsInto_torusPresentation_or_families hB hV hK hT A R hR p hp f hf.1 d, fun hle => ?_⟩
  have hp' : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ := by
    rcases hp with h | ⟨m, hm, hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, mem_presentationsAt_of_le hB hV A.F.var m hR hξ hle hp⟩
  exact hN p hp' f (hf.2 hle) d

lemma one_mem_boundaryIdeal_top (hV : VarietyProperties vk) (A : LocalizedFrame vk) : (1 : A.K) ∈ A.F.π ⊤ := by
  obtain ⟨C, hC, hTC, hCX⟩ := hV.pt A.F.var (hV.top A.F.var)
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl C hC hCX
  rw [hgen ⊤ hTC]
  exact one_mem_span_of_inv_mem hfS hf0 trivial

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties
