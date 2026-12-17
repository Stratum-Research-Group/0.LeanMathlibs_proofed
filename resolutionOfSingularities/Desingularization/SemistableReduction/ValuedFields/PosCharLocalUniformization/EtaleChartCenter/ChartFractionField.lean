import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.CenterLocalRing
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def toField (T : Subalgebra (valuationRing k w) Ω) : Subalgebra (valuationRing k w) K where
  carrier := {f | (f : Ω) ∈ T}
  mul_mem' {_ _} ha hb := T.mul_mem ha hb
  add_mem' {_ _} ha hb := T.add_mem ha hb
  algebraMap_mem' c := T.algebraMap_mem c

variable (S : MonomialChart w K)

theorem mem_ring_iff : ∃ B : Subalgebra (valuationRing k w) Ω, IsAffine w K B ∧ ∀ f, f ∈ S.R ↔ f ∈ localizationAtCenter w B := by
  obtain ⟨B, hB, hR⟩ := S.aff
  exact ⟨B, hB, fun f => by rw [← SetLike.mem_coe, hR]; rfl⟩

theorem ring_le_fractionField : ∀ f ∈ S.R, f ∈ K := by
  obtain ⟨B, hB, hR⟩ := mem_ring_iff S
  intro f hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := (hR f).1 hf
  have hgK : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, B.one_mem, (div_one g).symm⟩
  have hhK : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, B.one_mem, (div_one h).symm⟩
  exact K.div_mem hgK hhK

theorem valuation_le_one_of_mem_ring : ∀ f ∈ S.R, w f ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := mem_ring_iff S
  intro f hf
  exact centerLocalRing_le_one hB.2.1 f ((hR f).1 hf)

theorem inv_mem_ring : ∀ f ∈ S.R, w f = 1 → f⁻¹ ∈ S.R := by
  obtain ⟨B, hB, hR⟩ := mem_ring_iff S
  intro f hf h1
  exact (hR _).2 (inv_mem_centerLocalRing ((hR f).1 hf) h1)

theorem isFractionRing_fractionField : IsFractionRing (toField (K := K) S.R) K := by
  obtain ⟨B, hB, hR⟩ := mem_ring_iff S
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨g, hg, h, hh, hz⟩ := (hB.2.2 z).1 z.2
  have hgR : g ∈ S.R := (hR g).2 (le_centerLocalRing B hg)
  have hhR : h ∈ S.R := (hR h).2 (le_centerLocalRing B hh)
  refine ⟨⟨⟨g, ring_le_fractionField S g hgR⟩, hgR⟩, ⟨⟨h, ring_le_fractionField S h hhR⟩, hhR⟩, ?_⟩
  apply Subtype.ext
  simp only [IntermediateField.coe_div]
  exact hz

noncomputable def valueCoordsInField : Fin (S.r + 1) → K :=
  Fin.cons ⟨S.x0, ring_le_fractionField S _ S.x0_mem.1⟩ fun i => ⟨S.x i, ring_le_fractionField S _ (S.x_mem i).1⟩

theorem fieldGenerator_zero : (valueCoordsInField S 0 : Ω) = S.x0 := rfl
theorem fieldGenerator_succ (i : Fin S.r) : (valueCoordsInField S i.succ : Ω) = S.x i := by simp [valueCoordsInField]

noncomputable def residueCoordsInField : Fin S.c → K := fun j => ⟨S.y j, ring_le_fractionField S _ (S.y_mem j).1⟩
noncomputable def otherCoordsInField : Fin S.s → K := fun l => ⟨S.W l, ring_le_fractionField S _ (S.W_mem l)⟩

theorem isResidueAlgIndependent_fractionField : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent (w.comap (algebraMap k Ω)) (restrict w K) (otherCoordsInField S) := by
  intro P h1 h2
  have e : ((MvPolynomial.aeval (otherCoordsInField S) P : K) : Ω) = MvPolynomial.aeval S.W P := by
    show K.val (MvPolynomial.aeval (otherCoordsInField S) P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  show w ((MvPolynomial.aeval (otherCoordsInField S) P : K) : Ω) = 1
  rw [e]
  exact S.resIndep P h1 h2

theorem isValueIndependent_fractionField : Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent (w.comap (algebraMap k Ω)) (restrict w K) (fun i : Fin S.r => valueCoordsInField S i.succ) := by
  obtain ⟨h0, h1⟩ := S.valIndep
  refine ⟨fun i h => h0 i ?_, fun a γ hγ he => h1 a γ hγ ?_⟩
  · have := congrArg (fun z : K => (z : Ω)) h; simpa [fieldGenerator_succ] using this
  · have : ∀ i, restrict w K (valueCoordsInField S i.succ) = w (S.x i) := fun i => by
      show w (valueCoordsInField S i.succ : Ω) = _; rw [fieldGenerator_succ]
    simpa [this] using he

theorem fractionField_mono (ψ : K) (h : S.monomial (ψ : Ω)) : Desingularization.SemistableReduction.PositiveCharUniformization.IsMonomial (toField (K := K) S.R) (valueCoordsInField S) ψ := by
  obtain ⟨γ, hγ, e, he, he1, a, hψ⟩ := h
  have heK := ring_le_fractionField S e he
  have hiR := inv_mem_ring S e he he1
  refine ⟨γ, a, ⟨e, heK⟩, hγ, fun h0 => ne_zero_of_valuation he1 (congrArg Subtype.val h0), he, ?_, ?_⟩
  · show ((⟨e, heK⟩ : K)⁻¹ : Ω) ∈ S.R
    simpa using hiR
  · apply Subtype.ext
    show (ψ : Ω) = K.val (algebraMap k K γ * (∏ i : Fin S.r, valueCoordsInField S i.succ ^ a i) * ⟨e, heK⟩)
    rw [map_mul, map_mul, map_prod, AlgHom.commutes, hψ]
    simp [fieldGenerator_succ]
    try ring

theorem isPseudouniformizerMultiple_fractionField (ψ : K) (h : S.IsContainedInFull (ψ : Ω)) : Desingularization.SemistableReduction.PositiveCharUniformization.IsPseudouniformizerMultiple (toField (K := K) S.R) ψ := by
  obtain ⟨ϖ, hϖ, g, hg, hψ⟩ := h
  refine ⟨ϖ, hϖ, ⟨g, ring_le_fractionField S g hg⟩, hg, ?_⟩
  apply Subtype.ext
  show (ψ : Ω) = K.val (algebraMap k K ϖ * ⟨g, ring_le_fractionField S g hg⟩)
  rw [map_mul, AlgHom.commutes, hψ]
  rfl

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
