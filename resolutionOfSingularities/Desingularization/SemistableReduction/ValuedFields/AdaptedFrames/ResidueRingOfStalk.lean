import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.InvariantTrace
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def residueSeriesRing : Subring P where
  carrier := {y | y ∈ U.AA ∧ ‖y‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨U.AA.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨U.AA.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨U.AA.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨U.AA.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨U.AA.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def residueMaximalIdeal : Ideal (residueSeriesRing U) where
  carrier := {y | ‖(y : P)‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖(a : P) + (b : P)‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {y} hy := by
    change ‖((c * y : residueSeriesRing U) : P)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : P)‖ * ‖(y : P)‖ ≤ 1 * ‖(y : P)‖ := mul_le_mul_of_nonneg_right c.2.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

lemma mem_maximalIdeal {y : residueSeriesRing U} : y ∈ residueMaximalIdeal U ↔ ‖(y : P)‖ < 1 := Iff.rfl

instance instIsPrimeResidueMaximalIdeal : (residueMaximalIdeal U).IsPrime where
  ne_top' := by
    intro h
    have : (1 : residueSeriesRing U) ∈ residueMaximalIdeal U := h ▸ Submodule.mem_top
    rw [mem_maximalIdeal] at this; simp at this
  mem_or_mem' {a b} hab := by
    rw [mem_maximalIdeal, Subring.coe_mul, norm_mul] at hab
    by_contra h
    push Not at h
    rw [mem_maximalIdeal, mem_maximalIdeal, not_lt, not_lt] at h
    have ha1 : ‖(a : P)‖ = 1 := le_antisymm a.2.2 h.1
    have hb1 : ‖(b : P)‖ = 1 := le_antisymm b.2.2 h.2
    rw [ha1, hb1, one_mul] at hab; exact lt_irrefl _ hab

abbrev residueRing := residueSeriesRing U ⧸ residueMaximalIdeal U

def reduction : residueSeriesRing U →+* residueRing U := Ideal.Quotient.mk _

lemma residue_eq_zero_iff (y : residueSeriesRing U) : reduction U y = 0 ↔ ‖(y : P)‖ < 1 := by
  rw [reduction, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal]

lemma residue_eq_iff (y z : residueSeriesRing U) : reduction U y = reduction U z ↔ ‖(y : P) - z‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; rfl

lemma residue_surjective : Function.Surjective (reduction U) := Ideal.Quotient.mk_surjective

abbrev integralStalk := (NormedField.valuation (K := U.K')).valuationSubring

def integralSeriesSubring : integralStalk U →+* residueSeriesRing U where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2, mem_representatives.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def residueFieldInclusion : residue U.K' →+* residueRing U :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (integralStalk U)) ((reduction U).comp (integralSeriesSubring U)) (by
    intro a ha
    rw [RingHom.comp_apply, residue_eq_zero_iff]
    have : IsLocalRing.residue _ a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
    exact (residue_eq_zero_iff_norm_lt_one a).1 this)

lemma residue_algebraMap (a : integralStalk U) : residueFieldInclusion U (IsLocalRing.residue _ a) = reduction U (integralSeriesSubring U a) := rfl

def seriesVariable (a : Fin U.M) : residueSeriesRing U := ⟨U.x a, (U.aff.1 a).1, (U.aff.1 a).2⟩

def seriesEvaluation : MvPolynomial (Fin U.M) (integralStalk U) →+* residueSeriesRing U := eval₂Hom (integralSeriesSubring U) (seriesVariable U)

def residueOfElement : MvPolynomial (Fin U.M) (residue U.K') →+* residueRing U := eval₂Hom (residueFieldInclusion U) (fun a => reduction U (seriesVariable U a))

lemma map_residueElement (G : MvPolynomial (Fin U.M) (integralStalk U)) :
    residueOfElement U (map (IsLocalRing.residue _) G) = reduction U (seriesEvaluation U G) := by
  have : (residueOfElement U).comp (map (IsLocalRing.residue _)) = (reduction U).comp (seriesEvaluation U) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [residueOfElement, seriesEvaluation, residue_algebraMap]
    · intro i; simp [residueOfElement, seriesEvaluation]
  exact RingHom.congr_fun this G

lemma coe_evaluation (G : MvPolynomial (Fin U.M) (integralStalk U)) :
    ((seriesEvaluation U G : residueSeriesRing U) : P) = evalAtField U.K' U.x (map (integralStalk U).subtype G) := by
  have : (residueSeriesRing U).subtype.comp (seriesEvaluation U) = (eval₂Hom U.K'.subtype U.x).comp (map (integralStalk U).subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [seriesEvaluation, integralSeriesSubring]
    · intro i; simp [seriesEvaluation, seriesVariable]
  exact RingHom.congr_fun this G

lemma residue_mem_integers (G : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (residue U.K'))
    (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin U.M) U.K') Gb) : ∃ G' : MvPolynomial (Fin U.M) (integralStalk U),
    map (integralStalk U).subtype G' = G ∧ map (IsLocalRing.residue _) G' = Gb := by
  classical
  rw [residue_iff] at h
  refine ⟨∑ β ∈ G.support, MvPolynomial.monomial β ⟨coeff β G, mem_representatives.2 (h β).1⟩, ?_, ?_⟩
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl]; rfl
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl, ← residue_coe]; exact (h β).2
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)

lemma residue_of_mem_integers (G' : MvPolynomial (Fin U.M) (integralStalk U)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction ((map (integralStalk U).subtype G' : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue _) G') := by
  rw [residue_iff]
  intro β
  rw [coeff_map, coeff_map]
  exact ⟨mem_representatives.1 (coeff β G').2, residue_coe _⟩

lemma mem_ideal_iff (Gb : MvPolynomial (Fin U.M) (residue U.K')) : Gb ∈ U.I ↔ residueOfElement U Gb = 0 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G, hG, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := residue_mem_integers U G Gb hG
    rw [map_residueElement, residue_eq_zero_iff, coe_evaluation]; exact hlt
  · intro h
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, residue_of_mem_integers U G', ?_⟩
    rw [map_residueElement, residue_eq_zero_iff, coe_evaluation] at h; exact h

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
