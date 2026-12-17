import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralReduction
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AlgebraicIndependence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type*}

theorem reduction_aeval {ι : Type*} (F : ι → MvPowerSeries σ Q) (hF : ∀ a, IntegralSubring (F a))
    (G' : MvPolynomial ι (valuationSubring Q)) :
    IntegralSubring (MvPolynomial.aeval F (MvPolynomial.map (valuationSubring Q).subtype G')) ∧
      reduction (MvPolynomial.aeval F (MvPolynomial.map (valuationSubring Q).subtype G')) =
        MvPolynomial.aeval (fun a => reduction (F a)) (MvPolynomial.map (IsLocalRing.residue (valuationSubring Q)) G') := by
  have e : MvPolynomial.aeval F (MvPolynomial.map (valuationSubring Q).subtype G') =
      map (valuationSubring Q).subtype (MvPolynomial.aeval (fun a => lift (F a)) G') := by
    rw [map_aeval]
    congr 2
    funext a
    exact (map_lift (hF a)).symm
  rw [e]
  refine ⟨isInteger_map _, ?_⟩
  rw [reduction_map, map_aeval]
  rfl

theorem mem_range_map_sub {ι : Type*} (G : MvPolynomial ι Q) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G' : MvPolynomial ι (valuationSubring Q), MvPolynomial.map (valuationSubring Q).subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map (valuationSubring Q).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, mem_integers.2 (hG I)⟩, rfl⟩
  exact this

theorem reduction_subst {n m : ℕ} (τ : Fin n → MvPowerSeries (Fin m) Q) (hτ : ∀ l, IntegralSubring (τ l))
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin n) Q) (hf : IntegralSubring f) :
    IntegralSubring (subst τ f) ∧ reduction (subst τ f) = subst (fun l => reduction (τ l)) (reduction f) := by
  have h0 : ∀ l, constantCoeff (lift (τ l)) = 0 := by
    intro l
    have := congrArg constantCoeff (map_lift (hτ l))
    rw [constantCoeff_map, hτ0 l] at this
    exact Subtype.ext this
  have hs : HasSubst (fun l => lift (τ l)) := hasSubst_of_constantCoeff_zero h0
  have e : subst τ f = map (valuationSubring Q).subtype (subst (fun l => lift (τ l)) (lift f)) := by
    rw [map_subst hs, map_lift hf]
    congr 1
    funext l
    exact (map_lift (hτ l)).symm
  rw [e]
  refine ⟨isInteger_map _, ?_⟩
  rw [reduction_map, map_subst hs]
  rfl

theorem hasSubst_reduction {n m : ℕ} (τ : Fin n → MvPowerSeries (Fin m) Q) (hτ : ∀ l, IntegralSubring (τ l))
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) : HasSubst (fun l => reduction (τ l)) := by
  apply hasSubst_of_constantCoeff_zero
  intro l
  have := congrArg constantCoeff (map_lift (hτ l))
  rw [constantCoeff_map, hτ0 l] at this
  have h0 : constantCoeff (lift (τ l)) = 0 := Subtype.ext this
  rw [reduction, constantCoeff_map, h0, map_zero]

theorem isInteger_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (hf : ∀ a ∈ s, IntegralSubring (f a)) :
    IntegralSubring (∑ a ∈ s, f a) ∧ reduction (∑ a ∈ s, f a) = ∑ a ∈ s, reduction (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun I => by simp, ?_⟩
    have : reduction (0 : MvPowerSeries σ Q) = 0 := by
      rw [show (0 : MvPowerSeries σ Q) = map (valuationSubring Q).subtype 0 from (map_zero _).symm, reduction_map, map_zero]
    simpa using this
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨isIntegral_add h1 h2.1, by rw [reduction_add h1 h2.1, h2.2]⟩

theorem isInteger_pow (f : MvPowerSeries σ Q) (hf : IntegralSubring f) (n : ℕ) :
    IntegralSubring (f ^ n) ∧ reduction (f ^ n) = reduction f ^ n := by
  have e : f ^ n = map (valuationSubring Q).subtype (lift f ^ n) := by rw [map_pow, map_lift hf]
  rw [e]
  refine ⟨isInteger_map _, ?_⟩
  rw [reduction_map, map_pow]
  rfl

theorem norm_pow_sub_pow_lt {a b : Q} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ 1 * ‖a ^ n - b ^ n‖ :=
            mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
    · rw [norm_mul, norm_pow]
      calc ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (hf : ∀ a ∈ s, ‖f a‖ < 1) :
    ‖∑ a ∈ s, f a‖ < 1 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨a, ha, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h f
    exact hle.trans_lt (hf a ha)

theorem norm_of_algebraicIndependent {ι : Type*} (hall : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c : Q, ‖c‖ = ρ)
    (F : ι → MvPowerSeries σ Q) (hF : ∀ l, IntegralSubring (F l))
    (hind : AlgebraicIndependent (extensionField Q) (fun l => reduction (F l))) (G : MvPolynomial ι Q) (I : ι →₀ ℕ) :
    ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval F G)‖ := by
  classical
  by_cases hG : G.coeff I = 0
  · exact ⟨0, by rw [hG, norm_zero]; exact norm_nonneg _⟩
  obtain ⟨J₀, hJ₀, hmax⟩ := Finset.exists_max_image G.support (fun J => ‖G.coeff J‖)
    ⟨I, MvPolynomial.mem_support_iff.2 hG⟩
  set M := ‖G.coeff J₀‖ with hM
  have hMpos : 0 < M := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hJ₀)
  obtain ⟨c, hc⟩ := hall M⁻¹ (inv_nonneg.2 hMpos.le)
  set G₁ := MvPolynomial.C c * G with hG₁
  have hcoef : ∀ J, ‖G₁.coeff J‖ ≤ 1 := by
    intro J
    rw [hG₁, MvPolynomial.coeff_C_mul, norm_mul, hc]
    by_cases hJ : J ∈ G.support
    · calc M⁻¹ * ‖G.coeff J‖ ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hmax J hJ) (inv_nonneg.2 hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    · rw [MvPolynomial.notMem_support_iff.1 hJ, norm_zero, mul_zero]; exact zero_le_one
  obtain ⟨G', hG'⟩ := mem_range_map_sub G₁ hcoef
  have hne : MvPolynomial.map (IsLocalRing.residue (valuationSubring Q)) G' ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff J₀) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
    have h1 : ‖((MvPolynomial.coeff J₀ G' : valuationSubring Q) : Q)‖ = 1 := by
      have e := congrArg (MvPolynomial.coeff J₀) hG'
      rw [MvPolynomial.coeff_map] at e
      change ((MvPolynomial.coeff J₀ G' : valuationSubring Q) : Q) = _ at e
      rw [e, hG₁, MvPolynomial.coeff_C_mul, norm_mul, hc, ← hM]
      exact inv_mul_cancel₀ hMpos.ne'
    exact (residue_ne_zero_iff _).2 h1 this
  have hred := reduction_aeval F hF G'
  rw [hG'] at hred
  have hne2 : reduction (MvPolynomial.aeval F G₁) ≠ 0 := by
    rw [hred.2]
    intro h0
    exact hne ((algebraicIndependent_iff.1 hind) _ h0)
  obtain ⟨I', hI'⟩ := (reduction_ne_zero_iff hred.1).1 hne2
  refine ⟨I', ?_⟩
  have e : MvPolynomial.aeval F G₁ = C c * MvPolynomial.aeval F G := by
    rw [hG₁, map_mul, MvPolynomial.aeval_C]; rfl
  rw [e, coeff_C_mul, norm_mul, hc] at hI'
  have : ‖coeff I' (MvPolynomial.aeval F G)‖ = M := ((inv_mul_eq_one₀ hMpos.ne').1 hI').symm
  rw [this]
  exact hmax I (MvPolynomial.mem_support_iff.2 hG)

theorem algebraicIndependent_of_norm {ι : Type*} (F : ι → MvPowerSeries σ Q) (hF : ∀ l, IntegralSubring (F l))
    (h : ∀ (G : MvPolynomial ι Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval F G)‖) :
    AlgebraicIndependent (extensionField Q) (fun l => reduction (F l)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨P', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) P
  obtain ⟨J, hJ⟩ := MvPolynomial.ne_zero_iff.1 hne
  rw [MvPolynomial.coeff_map] at hJ
  have h1 := (residue_ne_zero_iff _).1 hJ
  have hred := reduction_aeval F hF P'
  rw [← hred.2] at hP
  have hlt := (reduction_eq_zero_iff hred.1).1 hP
  obtain ⟨I', hI'⟩ := h (MvPolynomial.map (valuationSubring Q).subtype P') J
  rw [MvPolynomial.coeff_map] at hI'
  change ‖((MvPolynomial.coeff J P' : valuationSubring Q) : Q)‖ ≤ _ at hI'
  rw [h1] at hI'
  exact absurd (hlt I') (not_lt.2 hI')

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift
