import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.MonomialNormalizedCoefficients
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion
namespace ToricScaledCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω)

def ScaledCoeffsMem (R : Subalgebra k Ω) (g : L) : Prop := ∀ e, z ^ e * A.coeff e g ∈ R

theorem ScaledCoeffsMem.mul {R : Subalgebra k Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g * h) := by
  intro e
  rw [coeff_mul, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : z ^ e * (A.coeff p.1 g * A.coeff p.2 h) = (z ^ p.1 * A.coeff p.1 g) * (z ^ p.2 * A.coeff p.2 h) := by
    rw [← hp, pow_add]; ring
  rw [this]; exact Subalgebra.mul_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.add {R : Subalgebra k Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g + h) := by
  intro e
  rw [coeff_add, mul_add]
  exact Subalgebra.add_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.algebraMap (R : Subalgebra k Ω) (r : k) : ScaledCoeffsMem A z R (Algebra.algebraMap k L r) := by
  intro e
  rw [coeff_algebraMap]
  split_ifs with he
  · subst he; rw [pow_zero, one_mul]; exact R.algebraMap_mem r
  · rw [mul_zero]; exact R.zero_mem

def scaledCoeffSubalgebra (R : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := {y | ∃ g : L, (g : Ω) = y ∧ ScaledCoeffsMem A z R g}
  mul_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g * h, rfl, hg.mul A z hh⟩
  add_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g + h, rfl, hg.add A z hh⟩
  algebraMap_mem' r := ⟨algebraMap k L r, rfl, ScaledCoeffsMem.algebraMap A z R r⟩

variable (C : ValuationChart (normValuation Ω) L)

theorem scaledCoeffsMem_of_hasNormalizedCoeffsInChart {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (hm : (g : Ω) ∈ C.R) : ScaledCoeffsMem A z C.R g := by
  intro e
  have h := Subalgebra.mul_mem _ hm (hg.2 e)
  unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
  rwa [mul_div_cancel₀ _ hg.1] at h

theorem hasNormalizedCoeffsInChart_of_scaledCoeffsMem {g : L} (hg0 : (g : Ω) ≠ 0) (hg : ScaledCoeffsMem A z C.R g) (hi : (g : Ω)⁻¹ ∈ C.R) : HasNormalizedCoeffsInChart A z C g := by
  refine ⟨hg0, fun e => ?_⟩
  unfold RingAlphaBetaBallCriterion.normalizedCoeff
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hg e) hi

theorem scaledCoeffsMemCenterRing_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα : ScaledCoeffsMemCenterRing A C z) : ScaledCoeffsMemCenterRing A C' z := by
  obtain ⟨hLE, hx, -, -, hR'⟩ := hT
  have hRR : C.R ≤ C'.R := hLE.1.1
  have hxj : ∀ j (f : L), (f : Ω) = C.x j → HasNormalizedCoeffsInChart A z C' f := by
    intro j f hf
    refine ⟨hf ▸ ValuationChart.monomialCoords_ne_zero C j, fun e => ?_⟩
    show z ^ e * A.coeff e f / (f : Ω) ∈ C'.R
    rw [hf]; exact hRR (hα.2 j f hf e)
  have hx'good : ∀ i (f : L), (f : Ω) = C'.x i → HasNormalizedCoeffsInChart A z C' f := by
    intro i f hf
    obtain ⟨a, ha⟩ := hx i
    let xL : Fin C.r → L := fun j => ⟨C.x j, mem_of_mem_centerRing C (C.x_mem j).1⟩
    have hfL : f = ∏ j, xL j ^ a j := by
      apply Subtype.ext
      rw [hf, ha]
      show _ = L.val (∏ j, xL j ^ a j)
      rw [map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact HasNormalizedCoeffsInChart.prod A z C' _ (fun j _ => (hxj j (xL j) rfl).zpow A z C' (a j))
  have hBR : C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ C'.R := by
    intro y hy
    have : y ∈ centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) :=
      ⟨y, hy, 1, Subalgebra.one_mem _, map_one _, (div_one y).symm⟩
    rwa [← hR'] at this
  have hB : C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ scaledCoeffSubalgebra A z C'.R := by
    refine sup_le (fun y hy => ⟨⟨y, mem_of_mem_centerRing C hy⟩, rfl, fun e => hRR (hα.1 _ hy e)⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨C'.x i, mem_of_mem_centerRing C' (C'.x_mem i).1⟩, rfl,
      scaledCoeffsMem_of_hasNormalizedCoeffsInChart A z C' (hx'good i _ rfl) (C'.x_mem i).1⟩
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · have hf' : (f : Ω) ∈ centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) := by
      rw [← hR']; exact hf
    obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hf'
    obtain ⟨gL, hgL, hgT⟩ := hB hg
    obtain ⟨hL, hhL, hhT⟩ := hB hh
    have h0 : h ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : h⁻¹ ∈ C'.R := ValuationChart.inv_mem C' (hBR hh) h1
    have hG : HasNormalizedCoeffsInChart A z C' hL := hasNormalizedCoeffsInChart_of_scaledCoeffsMem A z C' (by rw [hhL]; exact h0) hhT (by rw [hhL]; exact hinv)
    have hGi : HasNormalizedCoeffsInChart A z C' hL⁻¹ := hG.inv A z C'
    have hTi : ScaledCoeffsMem A z C'.R hL⁻¹ := scaledCoeffsMem_of_hasNormalizedCoeffsInChart A z C' hGi (by rw [IntermediateField.coe_inv, hhL]; exact hinv)
    have hfL : f = gL * hL⁻¹ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, hgL, hhL, hfgh, div_eq_mul_inv]
    rw [hfL]
    exact (hgT.mul A z hTi) e
  · have h := (hx'good i f hf).2 e
    unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
    rwa [hf] at h

def HasSmallNormalizedCoeffs (C : ValuationChart (normValuation Ω) L) (g : L) : Prop := HasNormalizedCoeffsInChart A z C g ∧ ∀ n, 0 < n → ‖RingAlphaBetaBallCriterion.normalizedCoeff A z g n‖ < 1

theorem HasSmallNormalizedCoeffs.mul {g h : L} (hg : HasSmallNormalizedCoeffs A z C g) (hh : HasSmallNormalizedCoeffs A z C h) : HasSmallNormalizedCoeffs A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun n hn => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) (fun e => norm_le_one_of_mem_centerRing C (hh.1.2 e)) hg.2 hh.2 n hn

theorem HasSmallNormalizedCoeffs.inv {g : L} (hg : HasSmallNormalizedCoeffs A z C g) : HasSmallNormalizedCoeffs A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun n hn => ?_⟩
  exact (norm_lt_one_of_convolution_eq_single (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) hg.2 (convolution_normalizedCoeff_inv A z g hg.1.1) n).2 hn

theorem HasSmallNormalizedCoeffs.one : HasSmallNormalizedCoeffs A z C 1 := by
  refine ⟨Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion.HasNormalizedCoeffsInChart.one A z C, fun n hn => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]; exact one_pos

theorem HasSmallNormalizedCoeffs.pow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℕ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasSmallNormalizedCoeffs.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasSmallNormalizedCoeffs.zpow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℤ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem HasSmallNormalizedCoeffs.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasSmallNormalizedCoeffs A z C (F i)) :
    HasSmallNormalizedCoeffs A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasSmallNormalizedCoeffs.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem hasSmallNormalizedCoeffs_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (hno : ¬ ExistsScaledCoeffNormOne A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    HasSmallNormalizedCoeffs A z C g := by
  obtain ⟨e, he, hw, a, hga⟩ := hg
  let eL : L := ⟨e, mem_of_mem_centerRing C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hgL : g = eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have hE1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hE : HasSmallNormalizedCoeffs A z C eL := by
    refine ⟨hasNormalizedCoeffsInChart_of_isMonomial A C z hα eL (ValuationChart.isMonomial_of_valuation_eq_one C he hw), fun n hn => ?_⟩
    have hle : ‖z ^ n * A.coeff n eL‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hα.1 eL he n)
    have hne : ‖z ^ n * A.coeff n eL‖ ≠ 1 := fun h1 => hno ⟨eL, n, hn, Or.inl ⟨he, h1⟩⟩
    unfold RingAlphaBetaBallCriterion.normalizedCoeff
    rw [norm_div]
    show ‖z ^ n * A.coeff n eL‖ / ‖e‖ < 1
    rw [hE1, div_one]
    exact lt_of_le_of_ne hle hne
  have hX : ∀ i, HasSmallNormalizedCoeffs A z C (xL i) := by
    intro i
    have hG := hasNormalizedCoeffsInChart_of_isMonomial A C z hα (xL i) (ValuationChart.isMonomial_monomialCoords C i)
    refine ⟨hG, fun n hn => ?_⟩
    have hle : ‖RingAlphaBetaBallCriterion.normalizedCoeff A z (xL i) n‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hG.2 n)
    have hne : ‖RingAlphaBetaBallCriterion.normalizedCoeff A z (xL i) n‖ ≠ 1 := fun h1 => hno ⟨xL i, n, hn, Or.inr ⟨i, rfl, h1⟩⟩
    exact lt_of_le_of_ne hle hne
  rw [hgL]
  exact hE.mul A z C (HasSmallNormalizedCoeffs.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem existsScaledCoeffNormOne_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα' : ScaledCoeffsMemCenterRing A C' z) (hβ : ExistsScaledCoeffNormOne A C z) :
    ExistsScaledCoeffNormOne A C' z := by
  have hRR : C.R ≤ C'.R := hT.1.1.1
  obtain ⟨f, e, he, hcase⟩ := hβ
  rcases hcase with ⟨hfR, hn⟩ | ⟨i, hfi, hn⟩
  · exact ⟨f, e, he, Or.inl ⟨hRR hfR, hn⟩⟩
  by_contra hno
  have hM : C'.IsMonomial (f : Ω) := by rw [hfi]; exact hT.1.2 i
  have h := (hasSmallNormalizedCoeffs_of_isMonomial A z C' hα' hno f hM).2 e he
  unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
  rw [hfi, hn] at h
  exact lt_irrefl _ h

end ToricScaledCoefficients

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ringAlphaBetaToricStable : ThickUniformizationToricStable k Ω := by
  intro L A C C' z hT _ _ hα
  have hα' := ToricScaledCoefficients.scaledCoeffsMemCenterRing_of_isToricRefinement A z C C' hT hα
  exact ⟨hα', ToricScaledCoefficients.existsScaledCoeffNormOne_of_isToricRefinement A z C C' hT hα'⟩

end Desingularization.LogResolution.FormalFlows
