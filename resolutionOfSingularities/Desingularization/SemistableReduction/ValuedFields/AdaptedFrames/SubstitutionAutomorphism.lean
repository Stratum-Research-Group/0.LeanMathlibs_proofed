import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockJacobian
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {σ τ : Type} {R : Type u} [CommRing R]

lemma coeff_subst_eq_of_lt [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ R} (h0 : ∀ i, constantCoeff (a i) = 0)
    {f g : MvPowerSeries σ R} {d : ℕ} (hfg : ∀ J : σ →₀ ℕ, J.degree ≤ d → coeff J f = coeff J g)
    (I : τ →₀ ℕ) (hI : I.degree ≤ d) : coeff I (subst a f) = coeff I (subst a g) := by
  have ht : truncTotal (d + 1) f = truncTotal (d + 1) g := by
    ext J
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with hJ
    · exact hfg J (by omega)
    · rfl
  have h1 := truncTotal_subst (k := d + 1) (f := f) h0
  have h2 := truncTotal_subst (k := d + 1) (f := g) h0
  rw [ht, ← h2] at h1
  have := congrArg (MvPolynomial.coeff I) h1
  rwa [coeff_truncTotal _ (by omega), coeff_truncTotal _ (by omega)] at this

end

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {p n : ℕ}

lemma eq_X_of_subst_eq_self {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : IsValuationCompatible p η Φ) (hp : 1 < p)
    (σ' : Fin n → MvPowerSeries (Fin n) P) (h0 : ∀ m, constantCoeff (σ' m) = 0)
    (hfix : ∀ h, subst σ' (Φ h) = Φ h) (m : Fin n) : σ' m = X m := by
  have hs : HasSubst σ' := hasSubst_of_constantCoeff_zero h0
  ext I
  obtain ⟨r, h, a, -, hbox⟩ := hΦ.gen I.degree m 2 one_lt_two
  set F : MvPowerSeries (Fin n) P := ∑ s, a s • Φ (h s) with hF
  have hsF : subst σ' F = F := by
    rw [hF, ← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom, hfix]
  have hlow : ∀ J : Fin n →₀ ℕ, J.degree ≤ I.degree → coeff J (X m : MvPowerSeries (Fin n) P) = coeff J F := by
    intro J hJ
    refine (hbox J fun m' => ?_).symm
    have h1 : J m' ≤ J.degree := by
      rw [Finsupp.degree_apply]
      by_cases hm : m' ∈ J.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      · rw [Finsupp.notMem_support_iff.1 hm]; exact Nat.zero_le _
    exact lt_of_le_of_lt (h1.trans hJ) (Nat.lt_pow_self hp)
  have := coeff_subst_eq_of_lt h0 hlow I le_rfl
  rw [subst_X hs, hsF] at this
  rw [this, hlow I le_rfl]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n : ℕ}

lemma norm_jacobian_eq_one {a b : Fin n → series n P} (ha : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (a m) ∧ constantCoeff (a m) = 0)
    (hb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (b m) ∧ constantCoeff (b m) = 0) (hab : ∀ m, subst b (a m) = X m) :
    ‖constantCoeff (jacobian b)‖ = 1 := by
  have haA : SeriesComposition.IsAdmissible 0 a := fun m => ⟨(ha m).1, by rw [(ha m).2, norm_zero]⟩
  have hbA : SeriesComposition.IsAdmissible 0 b := fun m => ⟨(hb m).1, by rw [(hb m).2, norm_zero]⟩
  have hj := SeriesComposition.jacobian_comp hbA haA le_rfl zero_lt_one
  have h2 : ∀ m, comparison b (a m) = X m := fun m => by
    rw [SeriesComposition.comp_eq_subst (fun l => (hb l).2), hab]
  rw [funext h2, SeriesComposition.jacobian_X] at hj
  have hc := congrArg constantCoeff hj
  rw [map_one, map_mul] at hc
  have n1 : ‖constantCoeff (comparison b (jacobian a))‖ ≤ 1 :=
    SeriesComposition.norm_constantCoeff_le_of_isIntegral (SeriesComposition.mem_filtration_zero_iff.1
      (SeriesComposition.mem_filtration_comp hbA le_rfl zero_le_one zero_le_one
        (SeriesComposition.mem_filtration_zero_iff.2 (SeriesComposition.isIntegral_jacobian fun m => (ha m).1))))
  have n2 : ‖constantCoeff (jacobian b)‖ ≤ 1 :=
    SeriesComposition.norm_constantCoeff_le_of_isIntegral (SeriesComposition.isIntegral_jacobian fun m => (hb m).1)
  have hn := congrArg norm hc
  rw [norm_one, norm_mul] at hn
  nlinarith [norm_nonneg (constantCoeff (comparison b (jacobian a))), norm_nonneg (constantCoeff (jacobian b))]

lemma isAutomorphism_of_comp {a b : Fin n → series n P} (ha : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (a m) ∧ constantCoeff (a m) = 0)
    (hb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (b m) ∧ constantCoeff (b m) = 0) (hab : ∀ m, subst b (a m) = X m) : IsAutomorphism b :=
  ⟨fun m => ⟨(hb m).1, by rw [(hb m).2, norm_zero]; exact zero_lt_one⟩, norm_jacobian_eq_one ha hb hab⟩

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
