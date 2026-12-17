import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.UnramifiedLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.HenselianExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselLemma
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

theorem exists_unramified_subextension (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (hp : p.Prime)
    (hS : LocalUniformizationSetting p w C) (F : IntermediateField C Ω) (G : Polynomial Ω) (θ : Ω) (hFiso : GaloisGroupEquivCyclic w F)
    (hGc' : ∀ i, G.coeff i ∈ F ∧ w (G.coeff i) ≤ 1) (hθ1 : w θ ≤ 1) (hG0 : G.eval θ = 0)
    (hG1 : w ((derivative G).eval θ) = 1) :
    IsIntegral F θ ∧ IsIntegral (ResidueReduction.specialFiberResidueField (w := w) F.toSubfield) (ResidueReduction.residueMap w θ) ∧
      (minpoly F θ).natDegree ≤ (minpoly (ResidueReduction.specialFiberResidueField (w := w) F.toSubfield) (ResidueReduction.residueMap w θ)).natDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  have hw : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation C Ω w := Or.inr hS.2.2.2
  have hB := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian hw
  have hI := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselizations_isomorphic (p := p) hw hB
  have hU := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.valuedIso_lift hw
  have hH := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.hensel_lemma hw hB (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.newtonPolygon_slopes_eq_valuation_roots hw) hI
  have hGc : ∀ i, w (G.coeff i) ≤ 1 := fun i => (hGc' i).2
  have hCoeffMem : ∀ i, G.coeff i ∈ F := fun i => (hGc' i).1
  set θb := residueMap w θ with hθb
  set kF : Subfield (residueField w) := specialFiberResidueField (w := w) F.toSubfield with hkF
  have hkmem : ∀ a ∈ F, w a ≤ 1 → residueMap w a ∈ kF := fun a ha h1 => residue_mem_residueSubfield (w := w) ha h1
  have hredG0 : (reduction w G).eval θb = 0 := by rw [← residue_eval hGc hθ1, hG0, residue_zero]
  have hredG1 : (derivative (reduction w G)).eval θb ≠ 0 := by
    rw [← reduction_derivative hGc, ← residue_eval (valuation_derivative_le_one hGc) hθ1]
    intro h0
    have := (residue_eq_zero_iff (by rw [hG1])).1 h0
    rw [hG1] at this; exact lt_irrefl _ this
  set Gb : Polynomial kF := ∑ i ∈ Finset.range (G.natDegree + 1),
    monomial i ⟨residueMap w (G.coeff i), hkmem _ (hCoeffMem i) (hGc i)⟩ with hGb
  have hGbmap : Gb.map (algebraMap kF (residueField w)) = reduction w G := by
    rw [hGb, Polynomial.map_sum, reduction]
    exact Finset.sum_congr rfl fun i _ => by rw [map_monomial]; rfl
  have hGbne : Gb ≠ 0 := by
    intro h0
    have h1 : derivative (reduction w G) = 0 := by rw [← hGbmap, h0, Polynomial.map_zero, derivative_zero]
    exact hredG1 (by rw [h1, eval_zero])
  have hGbroot : aeval θb Gb = 0 := by rw [aeval_def, eval₂_eq_eval_map, hGbmap, hredG0]
  have hθint : IsIntegral kF θb := IsAlgebraic.isIntegral ⟨Gb, hGbne, hGbroot⟩
  set μ := minpoly kF θb with hμ
  set d := μ.natDegree with hd
  have hμmap : ∀ q : Polynomial kF, (q.map (algebraMap kF (residueField w))).eval θb = aeval θb q := fun q => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hμ1 : aeval θb (derivative μ) ≠ 0 := by
    obtain ⟨q, hq⟩ := minpoly.dvd kF θb hGbroot
    intro h0
    apply hredG1
    rw [← hGbmap, Polynomial.derivative_map, hμmap, hq, derivative_mul, map_add, map_mul, map_mul,
      h0, minpoly.aeval]
    ring
  have hlift : ∀ y : kF, ∃ a : Ω, a ∈ F ∧ w a ≤ 1 ∧ residueMap w a = y := fun y => y.2
  choose L hLF hL1 hLr using hlift
  set lo : Polynomial F := ∑ i ∈ Finset.range d, monomial i ⟨L (μ.coeff i), hLF _⟩ with hlo
  have hloc : ∀ i, lo.coeff i = if i < d then (⟨L (μ.coeff i), hLF _⟩ : F) else 0 := by
    intro i
    rw [hlo, finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hlodeg : lo.degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hloc, if_neg (by omega)]
  set μF : Polynomial F := X ^ d + lo with hμF
  have hμFm : μF.Monic := monic_X_pow_add hlodeg
  have hμFnd : μF.natDegree = d := by
    rw [hμF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  set μt : Polynomial Ω := μF.map (algebraMap F Ω) with hμt
  have hμtc : ∀ i, μt.coeff i = if i < d then L (μ.coeff i) else if i = d then 1 else 0 := by
    intro i
    rw [hμt, coeff_map, hμF, coeff_add, coeff_X_pow, hloc]
    by_cases h1 : i < d
    · rw [if_neg (by omega), if_pos h1, if_pos h1, zero_add]; rfl
    · rw [if_neg h1, if_neg h1, add_zero]
      by_cases h2 : i = d
      · rw [if_pos h2, if_pos h2, map_one]
      · rw [if_neg h2, if_neg h2, map_zero]
  have hμtF : ∀ i, μt.coeff i ∈ F := fun i => by
    rw [hμtc]; split_ifs
    · exact hLF _
    · exact F.one_mem
    · exact F.zero_mem
  have hμt1 : ∀ i, w (μt.coeff i) ≤ 1 := fun i => by
    rw [hμtc]; split_ifs
    · exact hL1 _
    · simp
    · simp
  have hredμ : reduction w μt = μ.map (algebraMap kF (residueField w)) := by
    ext i
    rw [coeff_reduction, hμtc, coeff_map]
    by_cases h1 : i < d
    · rw [if_pos h1, hLr]; rfl
    · rw [if_neg h1]
      by_cases h2 : i = d
      · rw [if_pos h2, residue_one, h2, show μ.coeff d = 1 from (minpoly.monic hθint).coeff_natDegree, map_one]
      · rw [if_neg h2, residue_zero, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  set K1 : IntermediateField C Ω := (adjoin F ({θ} : Set Ω)).restrictScalars C with hK1
  have hFK1 : ∀ a ∈ F, a ∈ K1 := fun a ha => (mem_restrictScalars C).2 ((adjoin F _).algebraMap_mem ⟨a, ha⟩)
  have hμtθ : w (μt.eval θ) < 1 := by
    apply (residue_eq_zero_iff (valuation_eval_le_one hμt1 hθ1)).1
    rw [residue_eval hμt1 hθ1, hredμ, hμmap, minpoly.aeval]
  have hμtθ' : w ((derivative μt).eval θ) = 1 := by
    refine valuation_eq_one_of_residue_ne_zero (valuation_eval_le_one (valuation_derivative_le_one hμt1) hθ1) ?_
    rw [residue_eval (valuation_derivative_le_one hμt1) hθ1, reduction_derivative hμt1, hredμ, Polynomial.derivative_map, hμmap]
    exact hμ1
  obtain ⟨θ2, -, hθ2root, hθ2close, -⟩ := hH.1 K1 μt θ
    (fun i => ⟨mem_henselization_of_mem w _ (hFK1 _ (hμtF i)), hμt1 i⟩)
    (mem_henselization_of_mem w _ ((mem_restrictScalars C).2 (mem_adjoin_simple_self F θ))) hθ1
    (by rw [hμtθ', one_pow]; exact hμtθ)
  rw [hμtθ'] at hθ2close
  have hθ21 : w θ2 ≤ 1 := by
    have e : θ2 = θ + (θ2 - θ) := by ring
    rw [e]; exact w.map_add_le hθ1 hθ2close.le
  have hres2 : residueMap w θ2 = θb := by
    have e : θ2 = θ + (θ2 - θ) := by ring
    rw [e, residue_add hθ1 hθ2close.le, (residue_eq_zero_iff hθ2close.le).2 hθ2close, add_zero]
  have hθ2int : IsIntegral F θ2 :=
    ⟨μF, hμFm, by rw [← aeval_def, aeval_def, eval₂_eq_eval_map]; exact hθ2root⟩
  set K2 : IntermediateField C Ω := (adjoin F ({θ2} : Set Ω)).restrictScalars C with hK2
  have hFK2 : F ≤ K2 := fun a ha => (mem_restrictScalars C).2 ((adjoin F _).algebraMap_mem ⟨a, ha⟩)
  have hGθ2 : w (G.eval θ2) < 1 := by
    apply (residue_eq_zero_iff (valuation_eval_le_one hGc hθ21)).1
    rw [residue_eval hGc hθ21, hres2, hredG0]
  have hG'θ2 : w ((derivative G).eval θ2) = 1 := by
    refine valuation_eq_one_of_residue_ne_zero (valuation_eval_le_one (valuation_derivative_le_one hGc) hθ21) ?_
    rw [residue_eval (valuation_derivative_le_one hGc) hθ21, hres2, reduction_derivative hGc]
    exact hredG1
  obtain ⟨θ3, hθ3K, hθ3root, hθ3close, -⟩ := hH.1 K2 G θ2
    (fun i => ⟨mem_henselization_of_mem w _ (hFK2 (hCoeffMem i)), hGc i⟩)
    (mem_henselization_of_mem w _ ((mem_restrictScalars C).2 (mem_adjoin_simple_self F θ2))) hθ21
    (by rw [hG'θ2, one_pow]; exact hGθ2)
  rw [hG'θ2] at hθ3close
  have hTheta3Eq : θ3 = θ := by
    refine hH.2 G θ θ3 hGc hθ1 hG0 hθ3root ?_
    rw [hG1]
    have e : θ3 - θ = (θ3 - θ2) + (θ2 - θ) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt hθ3close hθ2close)
  have hK2int : ∀ a ∈ K2, IsIntegral F a := by
    have : Algebra.IsAlgebraic F (adjoin F ({θ2} : Set Ω)) :=
      isAlgebraic_adjoin (fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact hθ2int)
    exact fun a ha => (IntermediateField.isIntegral_iff (x := (⟨a, (mem_restrictScalars C).1 ha⟩ :
      adjoin F ({θ2} : Set Ω)))).1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, (mem_restrictScalars C).1 ha⟩ :
      adjoin F ({θ2} : Set Ω))).isIntegral
  have hK2iso : Desingularization.SemistableReduction.RegularModels.LocalUniformization.HasIsomorphicValueGroup w K2 := (hU F hFiso).2 K2 hFK2 hK2int
  have hθK2 : θ ∈ adjoin F ({θ2} : Set Ω) := by
    have h := (hU K2 hK2iso).1
    have h' : θ3 ∈ (K2 : Set Ω) := (Set.ext_iff.1 h θ3).1 hθ3K
    rw [hTheta3Eq] at h'
    exact (mem_restrictScalars C).1 h'
  have hθFint : IsIntegral F θ := by
    have : Algebra.IsAlgebraic F (adjoin F ({θ2} : Set Ω)) :=
      isAlgebraic_adjoin (fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact hθ2int)
    exact (IntermediateField.isIntegral_iff (x := (⟨θ, hθK2⟩ : adjoin F ({θ2} : Set Ω)))).1
      (Algebra.IsAlgebraic.isAlgebraic (⟨θ, hθK2⟩ : adjoin F ({θ2} : Set Ω))).isIntegral
  have hfd : (minpoly F θ).natDegree ≤ d := by
    have : FiniteDimensional F (adjoin F ({θ2} : Set Ω)) := adjoin.finiteDimensional hθ2int
    have : Module.Free F (adjoin F ({θ2} : Set Ω)) := Module.Free.of_divisionRing _ _
    have h1 := minpoly.natDegree_le (A := F) (⟨θ, hθK2⟩ : adjoin F ({θ2} : Set Ω))
    rw [IntermediateField.minpoly_eq, adjoin.finrank hθ2int] at h1
    refine h1.trans ?_
    rw [← hμFnd]
    exact natDegree_le_natDegree
      (minpoly.min F θ2 hμFm (by rw [aeval_def, eval₂_eq_eval_map]; exact hθ2root))
  exact ⟨hθFint, hθint, hfd⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
