import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.Shape
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.DirectLimitRoot
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootAlgEquiv
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselRoot
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.IntegralSeparableSup
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CoefficientEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem mem_of_mem_henselization (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hp : p.Prime) (hS : LocalUniformizationSetting p w C) (L F3 : IntermediateField C Ω)
    (hF3 : (F3 : Set Ω) = henselization w L) {t : Ω} (ht : rootInHenselization w F3 t) {c : Ω} (hc : c ∈ L)
    (htc : w (t - c) < 1) : t ∈ F3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  obtain ⟨G, hGm, hGc, hGt, hGd⟩ := ht
  have hGc1 : ∀ i, w (G.coeff i) ≤ 1 := fun i => (hGc i).2
  have ht1 : w t ≤ 1 := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.valuation_root_le_one hGm hGc1 hGt
  have hc1 : w c ≤ 1 := by
    have : c = t - (t - c) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le ht1 htc.le)
  have hD1 : ∀ i, w ((derivative G).coeff i) ≤ 1 := fun i => by
    rw [coeff_derivative, map_mul]
    refine mul_le_one' (hGc1 _) ?_
    rw [← Nat.cast_succ]; exact Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselRoot.valuation_natCast_le_one _
  have hct : w (c - t) < 1 := by rwa [Valuation.map_sub_swap]
  have hdc : w ((derivative G).eval c) = 1 := by
    have h := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension.valuation_eval_sub_le hD1 hc1 ht1
    have hlt : w ((derivative G).eval c - (derivative G).eval t) < w ((derivative G).eval t) := by
      rw [hGd]; exact lt_of_le_of_lt h hct
    rw [Valuation.map_eq_of_sub_lt w hlt, hGd]
  have hGc' : w (G.eval c) < w ((derivative G).eval c) ^ 2 := by
    rw [hdc, one_pow]
    have h := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension.valuation_eval_sub_le hGc1 hc1 ht1
    rw [hGt, sub_zero] at h
    exact lt_of_le_of_lt h hct
  have hF := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_tfae p (Or.inr hS.2.2.2) L
  have hcoef : ∀ i, G.coeff i ∈ henselization w L ∧ w (G.coeff i) ≤ 1 := fun i => by
    have h : G.coeff i ∈ (F3 : Set Ω) := (hGc i).1
    rw [hF3] at h
    exact ⟨h, hGc1 i⟩
  obtain ⟨θ, hθH, hθ0, hθc⟩ := hF.2.2.1 G c hcoef (mem_henselization_of_mem w L hc) hc1 hGc'
  have heq : θ = t := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselRoot.hensel_root_unique G t θ hGc1 ht1 hGt hθ0 (by
    rw [hGd]
    have : θ - t = (θ - c) + (c - t) := by ring
    rw [this]
    exact w.map_add_lt (hθc.trans_eq hdc) hct)
  rw [← heq, ← SetLike.mem_coe, hF3]
  exact hθH

theorem isRoot_of_integral (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hs : HasSemistableShapeAfterRootExtraction p w C) : localUniformizationDatum p w C := by
  intro hp hS r s x W θ hsh N x' θ' F1 hT hF1 n hn0 hn T hTs
  obtain ⟨x'', θ'', hroot, hsh'', ⟨c0, hc0, hc0w⟩, happ⟩ :=
    hs hp hS r s x W θ hsh N x' θ' F1 hT hF1 n hn0 hn T hTs
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  obtain ⟨F3, hF3, -, -⟩ := (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_tfae p (Or.inr hS.2.2.2) (grothendieckGroup C x'' W θ'')).1
  have hF3' : (F3 : Set Ω) = henselization w (grothendieckGroup C x'' W θ'') := hF3
  have hW3 : ∀ j, W j ∈ F3 := fun j => mem_of_mem_baseField w _ F3 hF3' (generator_mem_baseField C x'' W θ'' j)
  have hθ'3 : θ' ∈ F3 :=
    mem_of_mem_henselization p w C hp hS _ F3 hF3' (isSimpleRoot_root hT.2.2.2.1 F3 hW3) hc0 hc0w
  have hK : grothendieckGroup C x' W θ' ≤ F3 := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · rw [← hroot i]; exact pow_mem (mem_of_mem_baseField w _ F3 hF3' (variable_mem_baseField C x'' W θ'' i)) _
    · exact hW3 j
    · rw [Set.mem_singleton_iff] at ha; subst ha; exact hθ'3
  have h13 : F1 ≤ F3 := fun a ha => by
    have haH : a ∈ henselization w (grothendieckGroup C x' W θ') := by rw [← hF1]; exact ha
    have hsub : (grothendieckGroup C x' W θ' : Set Ω) ⊆ henselization w (grothendieckGroup C x'' W θ'') := by
      rw [← hF3']; exact fun b hb => hK hb
    have := henselization_subset (grothendieckGroup C x'' W θ'') (grothendieckGroup C x' W θ') hsub haH
    rw [← hF3'] at this
    exact this
  refine ⟨x'', θ'', F3, hroot, ⟨Nat.mul_pos hT.1 hn0,
    Nat.Coprime.mul_left hT.2.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn).symm,
    fun i => by rw [mul_comm, pow_mul, hroot i, hT.2.2.1 i], hsh'', ?_⟩, hF3', h13, ?_⟩
  · intro a ha
    have : a ∈ (F1 : Set Ω) := by rw [hF1]; exact hT.2.2.2.2 ha
    rw [← hF3']; exact h13 this
  · intro t ht
    obtain ⟨G, hGm, hGc, hGt, hGd⟩ := hTs t ht
    obtain ⟨c, hc, hcw⟩ := happ t ht
    exact mem_of_mem_henselization p w C hp hS _ F3 hF3'
      ⟨G, hGm, fun i => ⟨h13 (hGc i).1, (hGc i).2⟩, hGt, hGd⟩ hc hcw

theorem exists_root_of_shape (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hs : HasSemistableShapeAfterRootExtraction p w C) : ResidueFieldCompatible p w C :=
  exists_root_of_integral p w C (isRoot_map_algEquiv p w C) (isRoot_of_integral p w C hs)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
