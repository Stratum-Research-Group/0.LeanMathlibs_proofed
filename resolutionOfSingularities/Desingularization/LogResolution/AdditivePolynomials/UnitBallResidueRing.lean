import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.InvariantTrace
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def unitBall : Subring P where
  carrier := {y | y ∈ U.AA ∧ ‖y‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨U.AA.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨U.AA.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨U.AA.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨U.AA.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨U.AA.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def normLtOneIdeal : Ideal (unitBall U) where
  carrier := {y | ‖(y : P)‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖((a + b : unitBall U) : P)‖ < 1
    rw [Subring.coe_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {y} hy := by
    change ‖((c * y : unitBall U) : P)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : P)‖ * ‖(y : P)‖ ≤ 1 * ‖(y : P)‖ := mul_le_mul_of_nonneg_right c.2.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

lemma mem_normLtOneIdeal {y : unitBall U} : y ∈ normLtOneIdeal U ↔ ‖(y : P)‖ < 1 := Iff.rfl

instance instIsPrimeNormLtOneIdeal : (normLtOneIdeal U).IsPrime where
  ne_top' := by
    intro h
    have : (1 : unitBall U) ∈ normLtOneIdeal U := h ▸ Submodule.mem_top
    rw [mem_normLtOneIdeal] at this; simp at this
  mem_or_mem' {a b} hab := by
    rw [mem_normLtOneIdeal, Subring.coe_mul, norm_mul] at hab
    by_contra h
    push Not at h
    rw [mem_normLtOneIdeal, mem_normLtOneIdeal, not_lt, not_lt] at h
    have ha1 : ‖(a : P)‖ = 1 := le_antisymm a.2.2 h.1
    have hb1 : ‖(b : P)‖ = 1 := le_antisymm b.2.2 h.2
    rw [ha1, hb1, one_mul] at hab; exact lt_irrefl _ hab

abbrev residueRing := unitBall U ⧸ normLtOneIdeal U

def reduction : unitBall U →+* residueRing U := Ideal.Quotient.mk _

lemma reduction_eq_zero_iff (y : unitBall U) : reduction U y = 0 ↔ ‖(y : P)‖ < 1 := by
  rw [reduction, Ideal.Quotient.eq_zero_iff_mem, mem_normLtOneIdeal]

lemma reduction_eq_iff (y z : unitBall U) : reduction U y = reduction U z ↔ ‖(y : P) - z‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, reduction_eq_zero_iff]; rfl

lemma reduction_surjective : Function.Surjective (reduction U) := Ideal.Quotient.mk_surjective

abbrev subfieldIntegers := (NormedField.valuation (K := U.K')).valuationSubring

def integersToUnitBall : subfieldIntegers U →+* unitBall U where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2, mem_valuationSubring_iff_norm_le_one.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def residueFieldToResidueRing : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* residueRing U :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (subfieldIntegers U)) ((reduction U).comp (integersToUnitBall U)) (by
    intro a ha
    rw [RingHom.comp_apply, reduction_eq_zero_iff]
    have : IsLocalRing.residue _ a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
    exact (residue_eq_zero_iff_norm_lt_one a).1 this)

lemma residueFieldToResidueRing_residue (a : subfieldIntegers U) : residueFieldToResidueRing U (IsLocalRing.residue _ a) = reduction U (integersToUnitBall U a) := rfl

def frameUnitBall (a : Fin U.M) : unitBall U := ⟨U.x a, (U.aff.1 a).1, (U.aff.1 a).2⟩

def evalFrameUnitBall : MvPolynomial (Fin U.M) (subfieldIntegers U) →+* unitBall U := eval₂Hom (integersToUnitBall U) (frameUnitBall U)

def evalReducedFrame : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') →+* residueRing U := eval₂Hom (residueFieldToResidueRing U) (fun a => reduction U (frameUnitBall U a))

lemma evalReducedFrame_map_residue (G : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    evalReducedFrame U (map (IsLocalRing.residue _) G) = reduction U (evalFrameUnitBall U G) := by
  have : (evalReducedFrame U).comp (map (IsLocalRing.residue _)) = (reduction U).comp (evalFrameUnitBall U) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalReducedFrame, evalFrameUnitBall, residueFieldToResidueRing_residue]
    · intro i; simp [evalReducedFrame, evalFrameUnitBall]
  exact RingHom.congr_fun this G

lemma coe_evalFrameUnitBall (G : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    ((evalFrameUnitBall U G : unitBall U) : P) = evalCoeffField U.K' U.x (map (subfieldIntegers U).subtype G) := by
  have : (unitBall U).subtype.comp (evalFrameUnitBall U) = (eval₂Hom U.K'.subtype U.x).comp (map (subfieldIntegers U).subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalFrameUnitBall, integersToUnitBall]
    · intro i; simp [evalFrameUnitBall, frameUnitBall]
  exact RingHom.congr_fun this G

lemma exists_integral_lift_of_isReduction (G : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb) : ∃ G' : MvPolynomial (Fin U.M) (subfieldIntegers U),
    map (subfieldIntegers U).subtype G' = G ∧ map (IsLocalRing.residue _) G' = Gb := by
  classical
  rw [isReduction_iff] at h
  refine ⟨∑ β ∈ G.support, monomial β ⟨coeff β G, mem_valuationSubring_iff_norm_le_one.2 (h β).1⟩, ?_, ?_⟩
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl]; rfl
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)
  · refine MvPolynomial.ext _ _ fun β => ?_
    rw [coeff_map, coeff_sum, Finset.sum_eq_single β]
    · rw [coeff_monomial, if_pos rfl, ← residueOfNormLeOne_coe]; exact (h β).2
    · intro b _ hb; rw [coeff_monomial, if_neg hb]
    · intro hβ; rw [coeff_monomial, if_pos rfl]
      exact Subtype.ext (notMem_support_iff.1 hβ)

lemma isReduction_map_subtype (G' : MvPolynomial (Fin U.M) (subfieldIntegers U)) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (subfieldIntegers U).subtype G' : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue _) G') := by
  rw [isReduction_iff]
  intro β
  rw [coeff_map, coeff_map]
  exact ⟨mem_valuationSubring_iff_norm_le_one.1 (coeff β G').2, residueOfNormLeOne_coe _⟩

lemma mem_residueIdeal_iff (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ U.I ↔ evalReducedFrame U Gb = 0 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G, hG, hlt⟩
    obtain ⟨G', rfl, rfl⟩ := exists_integral_lift_of_isReduction U G Gb hG
    rw [evalReducedFrame_map_residue, reduction_eq_zero_iff, coe_evalFrameUnitBall]; exact hlt
  · intro h
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) Gb
    refine ⟨_, isReduction_map_subtype U G', ?_⟩
    rw [evalReducedFrame_map_residue, reduction_eq_zero_iff, coe_evalFrameUnitBall] at h; exact h

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end
