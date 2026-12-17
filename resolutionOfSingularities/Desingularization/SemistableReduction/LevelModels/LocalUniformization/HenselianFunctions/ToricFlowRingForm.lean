import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedCoeffsOfMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm
namespace ToricFlowCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω)

def ScaledCoeffsMem (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (g : L) : Prop := ∀ e, z ^ e * A.coeff e g ∈ R

theorem ScaledCoeffsMem.mul {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g * h) := by
  intro e
  rw [coeff_mul, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : z ^ e * (A.coeff p.1 g * A.coeff p.2 h) = (z ^ p.1 * A.coeff p.1 g) * (z ^ p.2 * A.coeff p.2 h) := by
    rw [← hp, pow_add]; ring
  rw [this]; exact Subalgebra.mul_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.add {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g + h) := by
  intro e
  rw [coeff_add, mul_add]
  exact Subalgebra.add_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.algebraMap (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : ScaledCoeffsMem A z R (Algebra.algebraMap k L r) := by
  intro e
  rw [coeff_algebraMap]
  split_ifs with he
  · subst he; rw [pow_zero, one_mul]; exact R.algebraMap_mem r
  · rw [mul_zero]; exact R.zero_mem

def scaledCoeffsSubalgebra (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {y | ∃ g : L, (g : Ω) = y ∧ ScaledCoeffsMem A z R g}
  mul_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g * h, rfl, hg.mul A z hh⟩
  add_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g + h, rfl, hg.add A z hh⟩
  algebraMap_mem' r := ⟨algebraMap k L r, rfl, ScaledCoeffsMem.algebraMap A z R r⟩

variable (C : ValuationChart (normValuation Ω) L)

theorem scaledCoeffsMem_of_normalizedCoeffsMemRing {g : L} (hg : NormalizedCoeffsMemRing A z C g) (hm : (g : Ω) ∈ C.R) : ScaledCoeffsMem A z C.R g := by
  intro e
  have h := Subalgebra.mul_mem _ hm (hg.2 e)
  unfold FlowRingFormIffBallForm.normalizedCoeff at h
  rwa [mul_div_cancel₀ _ hg.1] at h

theorem normalizedCoeffsMemRing_of_scaledCoeffsMem {g : L} (hg0 : (g : Ω) ≠ 0) (hg : ScaledCoeffsMem A z C.R g) (hi : (g : Ω)⁻¹ ∈ C.R) : NormalizedCoeffsMemRing A z C g := by
  refine ⟨hg0, fun e => ?_⟩
  unfold FlowRingFormIffBallForm.normalizedCoeff
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hg e) hi

theorem flowCoeffsIntegral_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα : FlowCoeffsIntegral A C z) : FlowCoeffsIntegral A C' z := by
  obtain ⟨hLE, hx, -, -, hR', -, -⟩ := hT
  have hRR : C.R ≤ C'.R := hLE.1.1
  have hxj : ∀ j (f : L), (f : Ω) = C.x j → NormalizedCoeffsMemRing A z C' f := by
    intro j f hf
    refine ⟨hf ▸ ValuationChart.boundaryCoord_ne_zero C j, fun e => ?_⟩
    show z ^ e * A.coeff e f / (f : Ω) ∈ C'.R
    rw [hf]; exact hRR (hα.2 j f hf e)
  have hx'good : ∀ i (f : L), (f : Ω) = C'.x i → NormalizedCoeffsMemRing A z C' f := by
    intro i f hf
    obtain ⟨γ, a, hγ, ha⟩ := hx i
    let xL : Fin C.r → L := fun j => ⟨C.x j, mem_of_mem_ring C (C.x_mem j).1⟩
    have hfL : f = algebraMap k L γ * ∏ j, xL j ^ a j := by
      apply Subtype.ext
      rw [hf, ha]
      show algebraMap k Ω γ * laurentMonomial C.x a = L.val (algebraMap k L γ * ∏ j, xL j ^ a j)
      rw [map_mul, AlgHom.commutes, map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact (normalizedCoeffsMemRing_algebraMap A C' z γ hγ).mul A z C' (NormalizedCoeffsMemRing.prod A z C' _ (fun j _ => (hxj j (xL j) rfl).zpow A z C' (a j)))
  have hx0good : NormalizedCoeffsMemRing A z C' ⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩ := by
    let xL' : Fin C'.r → L := fun j => ⟨C'.x j, mem_of_mem_ring C' (C'.x_mem j).1⟩
    have hP : ∏ j, C'.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ValuationChart.boundaryCoord_ne_zero C' j
    have hx0 : C'.x0 = algebraMap k Ω C'.π * (∏ j, C'.x j)⁻¹ := by rw [← C'.prod_eq, mul_inv_cancel_right₀ hP]
    have h : (⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩ : L) = algebraMap k L C'.π * ∏ j, xL' j ^ (-1 : ℤ) := by
      apply Subtype.ext
      show C'.x0 = L.val (algebraMap k L C'.π * ∏ j, xL' j ^ (-1 : ℤ))
      rw [hx0, map_mul, AlgHom.commutes, map_prod]
      simp only [zpow_neg, zpow_one, map_inv₀, Finset.prod_inv_distrib]
      rfl
    rw [h]
    exact (normalizedCoeffsMemRing_algebraMap A C' z C'.π C'.pi_ne).mul A z C'
      (NormalizedCoeffsMemRing.prod A z C' _ (fun j _ => (hx'good j (xL' j) rfl).zpow A z C' (-1)))
  have hBR : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x)) ≤ C'.R := by
    intro y hy
    have : y ∈ localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x))) :=
      ⟨y, hy, 1, Subalgebra.one_mem _, map_one _, (div_one y).symm⟩
    rwa [← hR'] at this
  have hB : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x)) ≤ scaledCoeffsSubalgebra A z C'.R := by
    refine sup_le (fun y hy => ⟨⟨y, mem_of_mem_ring C hy⟩, rfl, fun e => hRR (hα.1 _ hy e)⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩, rfl, scaledCoeffsMem_of_normalizedCoeffsMemRing A z C' hx0good C'.x0_mem.1⟩
    · exact ⟨⟨C'.x i, mem_of_mem_ring C' (C'.x_mem i).1⟩, rfl,
        scaledCoeffsMem_of_normalizedCoeffsMemRing A z C' (hx'good i _ rfl) (C'.x_mem i).1⟩
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · have hf' : (f : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x))) := by
      rw [← hR']; exact hf
    obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hf'
    obtain ⟨gL, hgL, hgT⟩ := hB hg
    obtain ⟨hL, hhL, hhT⟩ := hB hh
    have h0 : h ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : h⁻¹ ∈ C'.R := ValuationChart.inv_mem_of_valuation_eq_one C' (hBR hh) h1
    have hG : NormalizedCoeffsMemRing A z C' hL := normalizedCoeffsMemRing_of_scaledCoeffsMem A z C' (by rw [hhL]; exact h0) hhT (by rw [hhL]; exact hinv)
    have hGi : NormalizedCoeffsMemRing A z C' hL⁻¹ := hG.inv A z C'
    have hTi : ScaledCoeffsMem A z C'.R hL⁻¹ := scaledCoeffsMem_of_normalizedCoeffsMemRing A z C' hGi (by rw [IntermediateField.coe_inv, hhL]; exact hinv)
    have hfL : f = gL * hL⁻¹ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, hgL, hhL, hfgh, div_eq_mul_inv]
    rw [hfL]
    exact (hgT.mul A z hTi) e
  · have h := (hx'good i f hf).2 e
    unfold FlowRingFormIffBallForm.normalizedCoeff at h
    rwa [hf] at h

def NormalizedCoeffsNormLtOne (C : ValuationChart (normValuation Ω) L) (g : L) : Prop := NormalizedCoeffsMemRing A z C g ∧ ∀ n, 0 < n → ‖FlowRingFormIffBallForm.normalizedCoeff A z g n‖ < 1

theorem NormalizedCoeffsNormLtOne.mul {g h : L} (hg : NormalizedCoeffsNormLtOne A z C g) (hh : NormalizedCoeffsNormLtOne A z C h) : NormalizedCoeffsNormLtOne A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun n hn => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_ring C (hg.1.2 e)) (fun e => norm_le_one_of_mem_ring C (hh.1.2 e)) hg.2 hh.2 n hn

theorem NormalizedCoeffsNormLtOne.inv {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) : NormalizedCoeffsNormLtOne A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun n hn => ?_⟩
  exact (norm_inverse_le_one_and_lt_one (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_ring C (hg.1.2 e)) hg.2 (convolution_normalizedCoeff_inv A z g hg.1.1) n).2 hn

theorem NormalizedCoeffsNormLtOne.one : NormalizedCoeffsNormLtOne A z C 1 := by
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.NormalizedCoeffsMemRing.one A z C, fun n hn => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]; exact one_pos

theorem NormalizedCoeffsNormLtOne.pow {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) (n : ℕ) : NormalizedCoeffsNormLtOne A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact NormalizedCoeffsNormLtOne.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem NormalizedCoeffsNormLtOne.zpow {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) (n : ℤ) : NormalizedCoeffsNormLtOne A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem NormalizedCoeffsNormLtOne.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, NormalizedCoeffsNormLtOne A z C (F i)) :
    NormalizedCoeffsNormLtOne A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact NormalizedCoeffsNormLtOne.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem normalizedCoeffsNormLtOne_of_isMonomial (hα : FlowCoeffsIntegral A C z) (hno : ¬ HasUnitFlowCoeff A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    NormalizedCoeffsNormLtOne A z C g := by
  obtain ⟨γ, hγ, e, he, hw, a, hga⟩ := hg
  let γL : L := algebraMap k L γ
  let eL : L := ⟨e, mem_of_mem_ring C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_ring C (C.x_mem i).1⟩
  have hgL : g = γL * eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (γL * eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have hE1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hE : NormalizedCoeffsNormLtOne A z C eL := by
    refine ⟨normalizedCoeffsMemRing_of_isMonomial A C z hα eL (ValuationChart.isMonomial_of_valuation_eq_one C he hw), fun n hn => ?_⟩
    have hle : ‖z ^ n * A.coeff n eL‖ ≤ 1 := norm_le_one_of_mem_ring C (hα.1 eL he n)
    have hne : ‖z ^ n * A.coeff n eL‖ ≠ 1 := fun h1 => hno ⟨eL, n, hn, Or.inl ⟨he, h1⟩⟩
    unfold FlowRingFormIffBallForm.normalizedCoeff
    rw [norm_div]
    show ‖z ^ n * A.coeff n eL‖ / ‖e‖ < 1
    rw [hE1, div_one]
    exact lt_of_le_of_ne hle hne
  have hX : ∀ i, NormalizedCoeffsNormLtOne A z C (xL i) := by
    intro i
    have hG := normalizedCoeffsMemRing_of_isMonomial A C z hα (xL i) (ValuationChart.isMonomial_boundaryCoord C i)
    refine ⟨hG, fun n hn => ?_⟩
    have hle : ‖FlowRingFormIffBallForm.normalizedCoeff A z (xL i) n‖ ≤ 1 := norm_le_one_of_mem_ring C (hG.2 n)
    have hne : ‖FlowRingFormIffBallForm.normalizedCoeff A z (xL i) n‖ ≠ 1 := fun h1 => hno ⟨xL i, n, hn, Or.inr ⟨i, rfl, h1⟩⟩
    exact lt_of_le_of_ne hle hne
  have hΓ : NormalizedCoeffsNormLtOne A z C γL := by
    have hR : NormalizedCoeffsMemRing A z C γL := by
      refine ⟨(map_ne_zero _).2 hγ, fun n => ?_⟩
      show z ^ n * A.coeff n (algebraMap k L γ) / ((algebraMap k L γ : L) : Ω) ∈ C.R
      rw [coeff_algebraMap A n γ]
      split_ifs with hn
      · subst hn
        rw [pow_zero, one_mul, show ((algebraMap k L γ : L) : Ω) = algebraMap k Ω γ from rfl,
          div_self ((map_ne_zero _).2 hγ)]
        exact one_mem _
      · rw [mul_zero, zero_div]; exact zero_mem _
    refine ⟨hR, fun n hn => ?_⟩
    unfold FlowRingFormIffBallForm.normalizedCoeff
    rw [show γL = algebraMap k L γ from rfl, coeff_algebraMap A n γ, if_neg (by omega), mul_zero, zero_div, norm_zero]
    exact zero_lt_one
  rw [hgL]
  exact (hΓ.mul A z C hE).mul A z C (NormalizedCoeffsNormLtOne.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem hasUnitFlowCoeff_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα' : FlowCoeffsIntegral A C' z) (hβ : HasUnitFlowCoeff A C z) :
    HasUnitFlowCoeff A C' z := by
  have hRR : C.R ≤ C'.R := hT.1.1.1
  obtain ⟨f, e, he, hcase⟩ := hβ
  rcases hcase with ⟨hfR, hn⟩ | ⟨i, hfi, hn⟩
  · exact ⟨f, e, he, Or.inl ⟨hRR hfR, hn⟩⟩
  by_contra hno
  have hM : C'.IsMonomial (f : Ω) := by rw [hfi]; exact hT.1.2 i
  have h := (normalizedCoeffsNormLtOne_of_isMonomial A z C' hα' hno f hM).2 e he
  unfold FlowRingFormIffBallForm.normalizedCoeff at h
  rw [hfi, hn] at h
  exact lt_irrefl _ h

end ToricFlowCoefficients

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowRingFormsOfToricRefinement : FlowRingFormsOfToricRefinement k Ω := by
  intro _ _ _ L A C C' z hT _ _ hα
  have hα' := ToricFlowCoefficients.flowCoeffsIntegral_of_isToricRefinement A z C C' hT hα
  exact ⟨hα', ToricFlowCoefficients.hasUnitFlowCoeff_of_isToricRefinement A z C C' hT hα'⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
