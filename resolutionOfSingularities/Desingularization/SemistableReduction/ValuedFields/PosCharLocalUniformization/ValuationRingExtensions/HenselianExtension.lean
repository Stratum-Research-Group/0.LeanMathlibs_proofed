import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.HenselizationCompatible
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselLemma
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem extension_of_henselian (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    HenselizationCompatible p w C := by
  classical
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  have hw : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation C Ω w := Or.inr hS.2.2.2
  have hI := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselizations_isomorphic (p := p) hw (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian hw)
  have hU := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.valuedIso_lift hw
  have hK := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.krasner_lemma hw
  have hFiso : Desingularization.SemistableReduction.RegularModels.LocalUniformization.HasIsomorphicValueGroup w F := hI (grothendieckGroup C x W θ) F hF
  have hmemF : ∀ a ∈ grothendieckGroup C x W θ, a ∈ F := fun a ha => by
    have : a ∈ (F : Set Ω) := by rw [hF]; exact mem_henselization_of_mem w _ ha
    exact this
  have hGeneratorMem : ∀ l, W l ∈ F := fun l => hmemF _ (generator_mem_valuationRing (C := C) (x := x) (θ := θ) l)
  have hxF : ∀ i, x i ∈ F := fun i => hmemF _ (coordinate_mem (C := C) (W := W) (θ := θ) i)
  obtain ⟨-, P, -, hlead, hroot, -⟩ := hT.2.2.2.1.2.2.1
  set φF : MvPolynomial (Fin s) C →+* F :=
    MvPolynomial.eval₂Hom (algebraMap C F) (fun l => ⟨W l, hGeneratorMem l⟩) with hφF
  have hcomp : (algebraMap F Ω).comp φF = evalWeight C W := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [hφF, evalWeight]
    · intro l; simp [hφF, evalWeight]
  have hθint : IsIntegral F θ' := by
    refine IsAlgebraic.isIntegral ⟨P.map φF, fun h0 => ?_, ?_⟩
    · have h1 := congrArg (fun q => (algebraMap F Ω) (q.coeff P.natDegree)) h0
      simp only [coeff_map, coeff_zero, map_zero] at h1
      rw [← RingHom.comp_apply, hcomp] at h1
      simp only [Polynomial.leadingCoeff] at hlead
      rw [h1, map_zero] at hlead
      exact zero_ne_one hlead
    · rw [aeval_def, eval₂_map, hcomp, ← eval_map]; exact hroot
  have hxint : ∀ i, IsIntegral F (x' i) := fun i =>
    ⟨X ^ N - Polynomial.C (⟨x i, hxF i⟩ : F), monic_X_pow_sub_C _ hT.1.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hT.2.2.1 i]; exact sub_self _⟩
  have hgen : ∀ a ∈ Set.range x' ∪ {θ'}, IsIntegral F a := by
    rintro a (⟨i, rfl⟩ | ha)
    · exact hxint i
    · rw [Set.mem_singleton_iff.1 ha]; exact hθint
  refine ⟨hθint, fun b hb => ?_⟩
  set R : IntermediateField C Ω := (adjoin F (Set.range x' ∪ {θ'})).restrictScalars C with hR
  have hFR : F ≤ R := fun a ha => (mem_restrictScalars C).2 ((adjoin F _).algebraMap_mem ⟨a, ha⟩)
  have : Algebra.IsAlgebraic F (adjoin F (Set.range x' ∪ {θ'})) := isAlgebraic_adjoin hgen
  have hRint : ∀ a ∈ R, IsIntegral F a := fun a ha =>
    (IntermediateField.isIntegral_iff (x := (⟨a, (mem_restrictScalars C).1 ha⟩ :
      adjoin F (Set.range x' ∪ {θ'})))).1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, (mem_restrictScalars C).1 ha⟩ :
      adjoin F (Set.range x' ∪ {θ'}))).isIntegral
  have hRiso : Desingularization.SemistableReduction.RegularModels.LocalUniformization.HasIsomorphicValueGroup w R := (hU F hFiso).2 R hFR hRint
  have hK0R : grothendieckGroup C x' W θ' ≤ R := by
    show adjoin C _ ≤ _
    rw [adjoin_le_iff]
    rintro a ((⟨i, rfl⟩ | ⟨l, rfl⟩) | ha)
    · exact (mem_restrictScalars C).2 (subset_adjoin F _ (Or.inl ⟨i, rfl⟩))
    · exact hFR (hGeneratorMem l)
    · rw [Set.mem_singleton_iff.1 ha]
      exact (mem_restrictScalars C).2 (subset_adjoin F _ (Or.inr rfl))
  have hb' : b ∈ henselization w (grothendieckGroup C x' W θ') := by rw [← hF']; exact hb
  obtain ⟨hbsep, hbapp⟩ := hb'
  set S := ((minpoly (grothendieckGroup C x' W θ') b).aroots Ω).toFinset.erase b with hSdef
  obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a' ∈ S, ε ≤ w (b - a') := by
    by_cases hSe : S.Nonempty
    · refine ⟨S.inf' hSe fun a' => w (b - a'), ?_, fun a' ha' => Finset.inf'_le _ ha'⟩
      rw [Finset.lt_inf'_iff]
      intro a' ha'
      exact pos_iff_ne_zero.2 ((w.ne_zero_iff).2 (sub_ne_zero.2 (Finset.ne_of_mem_erase ha').symm))
    · exact ⟨1, one_pos, fun a' ha' => absurd ⟨a', ha'⟩ hSe⟩
  obtain ⟨b0, hb0, hb0ε⟩ := hbapp ε hε
  have hbR : b ∈ R := hK (grothendieckGroup C x' W θ') R b b0 hK0R hRiso hbsep (hK0R hb0) (fun a' ha' hne => by
    refine lt_of_lt_of_le hb0ε (hεS a' ?_)
    refine Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ?_⟩
    exact (mem_aroots').2 ⟨Polynomial.map_ne_zero (minpoly.ne_zero hbsep.isIntegral), ha'⟩)
  have h := adjoin_toSubalgebra_of_isAlgebraic (F := F) (S := Set.range x' ∪ {θ'})
    (fun a ha => (hgen a ha).isAlgebraic)
  have : b ∈ (adjoin F (Set.range x' ∪ {θ'})).toSubalgebra := (mem_restrictScalars C).1 hbR
  rwa [h] at this

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
