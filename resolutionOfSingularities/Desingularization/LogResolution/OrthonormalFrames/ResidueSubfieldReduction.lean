import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.ReductionOrder.UnitBallReduction
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_bound_lt_one_of_isRestricted {f : MvPowerSeries (Fin m) P} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (hlt : ∀ I, ‖coeff I f‖ < 1) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ I, ‖coeff I f‖ ≤ t := by
  obtain ⟨S, hS⟩ := (hr (1/2) (by norm_num)).exists_finset
  by_cases hne : S.Nonempty
  · obtain ⟨I0, -, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hne
    refine ⟨max (1/2) ‖coeff I0 f‖, by positivity, max_lt (by norm_num) (hlt I0), fun I => ?_⟩
    by_cases hI : 1/2 ≤ ‖coeff I f‖
    · exact le_max_of_le_right (hmax I ((hS I).2 hI))
    · exact le_max_of_le_left (le_of_lt (not_le.1 hI))
  · refine ⟨1/2, by norm_num, by norm_num, fun I => ?_⟩
    by_contra hI
    exact hne ⟨I, (hS I).2 (le_of_lt (not_le.1 hI))⟩

lemma supNorm_lt_one_of_reduction_eq_zero {f : MvPowerSeries (Fin m) P} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hi : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs f)
    (h0 : Desingularization.NilpotentDerivations.Reduction.reduction f = 0) : Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  obtain ⟨t, ht0, ht1, ht⟩ := exists_bound_lt_one_of_isRestricted hr ((Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff hi).1 h0)
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ht0 ht) ht1

lemma supNorm_le_one_of_hasIntegralCoeffs {f : MvPowerSeries (Fin m) P} (hi : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hi

lemma exists_mvPolynomial_eq_reduction_of_isRestricted {f : MvPowerSeries (Fin m) P} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hi : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs f) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P), (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction f := by
  classical
  obtain ⟨S, hS⟩ := (hr 1 one_pos).exists_finset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I (Desingularization.NilpotentDerivations.Reduction.reduction f)), ?_⟩
  ext J
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hJ
  · rfl
  · rw [Desingularization.NilpotentDerivations.Reduction.coeff_reduction hi]
    symm
    rw [Desingularization.NilpotentDerivations.Reduction.residue_eq_zero_iff]
    exact lt_of_not_ge fun h => hJ ((hS J).2 h)

lemma reduction_eval₂ {τ : Type*} (Q : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) :
    Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f Q) =
      MvPolynomial.eval₂ ((C : Desingularization.NilpotentDerivations.Reduction.residueField P →+* MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)).comp (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)))
        (fun i => Desingularization.NilpotentDerivations.Reduction.reduction (f i)) Q := by
  have e1 : MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f Q =
      map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (MvPolynomial.eval₂ C (fun i => Desingularization.NilpotentDerivations.Reduction.liftToUnitBall (f i)) Q) := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a; simp
    · funext i; exact (Desingularization.NilpotentDerivations.Reduction.map_subtype_liftToUnitBall (hf i)).symm
  rw [e1, Desingularization.NilpotentDerivations.Reduction.reduction_map_subtype, MvPolynomial.eval₂_comp_left]
  congr 1
  ext a; simp

lemma hasIntegralCoeffs_eval₂ {τ : Type*} (Q : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) :
    Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f Q) := by
  have e1 : MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f Q =
      map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (MvPolynomial.eval₂ C (fun i => Desingularization.NilpotentDerivations.Reduction.liftToUnitBall (f i)) Q) := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a; simp
    · funext i; exact (Desingularization.NilpotentDerivations.Reduction.map_subtype_liftToUnitBall (hf i)).symm
  rw [e1]; exact Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_map_subtype _

def residueSubfield (K' : Subfield P) : Subfield (Desingularization.NilpotentDerivations.Reduction.residueField P) where
  carrier := {z | ∃ c : Desingularization.NilpotentDerivations.Reduction.unitBall P, (c : P) ∈ K' ∧ IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) c = z}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, K'.mul_mem ha hb, map_mul _ _ _⟩
  one_mem' := ⟨1, K'.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, K'.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, K'.zero_mem, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, K'.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) a = 0
    · exact ⟨0, K'.zero_mem, by rw [h0, inv_zero, map_zero]⟩
    · have h1 : ‖(a : P)‖ = 1 := (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff a).1 h0
      have ha0 : (a : P) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      let b : Desingularization.NilpotentDerivations.Reduction.unitBall P := ⟨(a : P)⁻¹, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (by rw [norm_inv, h1, inv_one])⟩
      have hab : a * b = 1 := Subtype.ext (by simp [b, ha0])
      refine ⟨b, K'.inv_mem ha, ?_⟩
      have := congrArg (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) hab
      rw [map_mul, map_one] at this
      exact (eq_inv_of_mul_eq_one_right this)

lemma mem_residueSubfield {K' : Subfield P} {z : Desingularization.NilpotentDerivations.Reduction.residueField P} :
    z ∈ residueSubfield K' ↔ ∃ c : Desingularization.NilpotentDerivations.Reduction.unitBall P, (c : P) ∈ K' ∧ IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) c = z := Iff.rfl

lemma residue_mem_residueSubfield {K' : Subfield P} (c : Desingularization.NilpotentDerivations.Reduction.unitBall P) (hc : (c : P) ∈ K') :
    IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) c ∈ residueSubfield K' := ⟨c, hc, rfl⟩

lemma exists_unitBall_lift_of_residueSubfield {τ : Type*} (K' : Subfield P) (Q : MvPolynomial τ (residueSubfield K')) :
    ∃ Q' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P), (∀ I, ((Q'.coeff I : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) ∈ K') ∧
      MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) Q' = MvPolynomial.map (residueSubfield K').subtype Q := by
  classical
  choose L hL using fun z : residueSubfield K' => (mem_residueSubfield.1 z.2)
  refine ⟨∑ I ∈ Q.support, MvPolynomial.monomial I (L (Q.coeff I)), fun I => ?_, ?_⟩
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (hL _).1
    · exact K'.zero_mem
  · ext I
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · exact (hL _).2
    · rw [MvPolynomial.notMem_support_iff.1 hI]; simp

lemma exists_unitBall_lift_and_reduction {τ : Type*} (K' : Subfield P) (G : MvPolynomial τ P)
    (hG : ∀ I, G.coeff I ∈ K' ∧ ‖G.coeff I‖ ≤ 1) :
    ∃ (G' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (G₀ : MvPolynomial τ (residueSubfield K')),
      MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' = G ∧
      MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' = MvPolynomial.map (residueSubfield K').subtype G₀ := by
  classical
  set G' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P) :=
    ∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hG I).2⟩ with hG'
  have hc : ∀ I, ((G'.coeff I : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = G.coeff I := by
    intro I
    rw [hG', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI]; rfl
  have hmap : MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' = G := by
    ext I; rw [MvPolynomial.coeff_map]; exact hc I
  have hr : MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' ∈
      Set.range (MvPolynomial.map (residueSubfield K').subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    rw [MvPolynomial.coeff_map]
    refine ⟨⟨_, residue_mem_residueSubfield (G'.coeff I) ?_⟩, rfl⟩
    rw [hc]; exact (hG I).1
  obtain ⟨G₀, hG₀⟩ := hr
  exact ⟨G', G₀, hmap, hG₀.symm⟩

lemma hasBoundedCoeffs_eval₂ {τ : Type*} (G : MvPolynomial τ P) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a
  | add a b ha hb => rw [MvPolynomial.eval₂_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ha hb
  | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ha (hf i)

lemma norm_coeff_le_supNorm_eval₂_of_reduction_indep (K' : Subfield P) (hK' : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) {r : ℕ}
    (f : Fin r → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i))
    (hind : AlgebraicIndependent (residueSubfield K') (fun i => Desingularization.NilpotentDerivations.Reduction.reduction (f i)))
    (G : MvPolynomial (Fin r) P) (hG : ∀ I, G.coeff I ∈ K') (I : Fin r →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.eval₂ C f G) := by
  classical
  have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) :=
    hasBoundedCoeffs_eval₂ G f fun i => ⟨1, hf i⟩
  by_cases hGI : G.coeff I = 0
  · rw [hGI, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun J => ‖G.coeff J‖)
    ⟨I, MvPolynomial.mem_support_iff.2 hGI⟩
  have hc0 : 0 < ‖G.coeff I0‖ := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hI0)
  obtain ⟨l, hlK, hl⟩ := hK' (‖G.coeff I0‖)⁻¹ (by positivity)
  set G1 := MvPolynomial.C l * G with hG1def
  have hcoeff : ∀ J, G1.coeff J = l * G.coeff J := fun J => MvPolynomial.coeff_C_mul _ _ _
  have hG1 : ∀ J, G1.coeff J ∈ K' ∧ ‖G1.coeff J‖ ≤ 1 := by
    intro J
    rw [hcoeff]
    refine ⟨K'.mul_mem hlK (hG J), ?_⟩
    rw [norm_mul, hl]
    by_cases hJ : J ∈ G.support
    · rw [inv_mul_le_iff₀ hc0, mul_one]; exact hmax J hJ
    · rw [MvPolynomial.notMem_support_iff.1 hJ, norm_zero, mul_zero]; exact zero_le_one
  obtain ⟨G', G0, hmap, hred⟩ := exists_unitBall_lift_and_reduction K' G1 hG1
  have e1 : MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G1 =
      MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f G' := by
    rw [← hmap, MvPolynomial.eval₂_map]
  have e2 : Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G1) =
      MvPolynomial.aeval (fun i => Desingularization.NilpotentDerivations.Reduction.reduction (f i)) G0 := by
    rw [e1, reduction_eval₂ G' f hf, ← MvPolynomial.eval₂_map, hred, MvPolynomial.eval₂_map,
      MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext fun a => by rw [MvPowerSeries.algebraMap_apply]; rfl
  have hG0 : G0 ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff I0) hred
    rw [h0, map_zero, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_map] at this
    have h1 : ‖((G'.coeff I0 : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P)‖ = 1 := by
      have := congrArg (MvPolynomial.coeff I0) hmap
      rw [MvPolynomial.coeff_map] at this
      rw [show ((G'.coeff I0 : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = G1.coeff I0 from this, hcoeff, norm_mul, hl,
        inv_mul_cancel₀ hc0.ne']
    exact (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff _).2 h1 this
  have hne : Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G1) ≠ 0 := by
    rw [e2]
    intro h0
    exact hG0 ((injective_iff_map_eq_zero _).1 hind G0 h0)
  have hint : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G1) := by
    rw [e1]; exact hasIntegralCoeffs_eval₂ G' f hf
  obtain ⟨J, hJ⟩ := (Desingularization.NilpotentDerivations.Reduction.reduction_ne_zero_iff hint).1 hne
  have e3 : MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G1 =
      C l * MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G := by
    rw [hG1def, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [e3, MvPowerSeries.coeff_C_mul, norm_mul, hl] at hJ
  have h4 : ‖coeff J (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G)‖ = ‖G.coeff I0‖ := by
    field_simp at hJ; linarith
  calc ‖G.coeff I‖ ≤ ‖G.coeff I0‖ := hmax I (MvPolynomial.mem_support_iff.2 hGI)
    _ = _ := h4.symm
    _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbdd J

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
