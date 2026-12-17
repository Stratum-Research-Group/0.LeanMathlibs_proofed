import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.TeichmullerApproximation

namespace Desingularization.LogResolution.ExistenceOfResolution
namespace TeichmullerApproximation

open WittVector

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

theorem exists_eq_teichmuller_coeff_zero_add_p_mul (z : WittVector p R) :
    ∃ w : WittVector p R, z = teichmuller p (z.coeff 0) + (p : WittVector p R) * w := by
  set y := z - teichmuller p (z.coeff 0) with hy
  have hy0 : y.coeff 0 = 0 := by
    have h := (constantCoeff (p := p) (R := R)).map_sub z (teichmuller p (z.coeff 0))
    simp only [constantCoeff_apply, teichmuller_coeff_zero, sub_self] at h
    rw [hy]; exact h
  set y' : WittVector p R := WittVector.mk p (fun n => y.coeff (n + 1))
  have hV : verschiebung y' = y := by
    ext n
    cases n with
    | zero => rw [verschiebung_coeff_zero, hy0]
    | succ n => rw [verschiebung_coeff_succ]
  obtain ⟨w, hw⟩ := (frobenius_bijective p R).surjective y'
  refine ⟨w, ?_⟩
  have h2 := verschiebung_frobenius w
  rw [hw, hV] at h2
  rw [mul_comm, ← h2, hy]; ring

noncomputable def wittTeichmullerDecomposition : TeichmullerDecomposition (WittVector p R) R where
  p := (p : WittVector p R)
  red := constantCoeff
  teich := fun b => teichmuller p b
  d := fun z => (exists_eq_teichmuller_coeff_zero_add_p_mul p z).choose
  red_teich := fun b => by simp [teichmuller_coeff_zero]
  decomp := fun z => by simpa using (exists_eq_teichmuller_coeff_zero_add_p_mul p z).choose_spec

end

structure ValuationRingNorm (K : Type*) [CommRing K] where
  v : K → ℝ
  nonneg : ∀ x, 0 ≤ v x
  le_one : ∀ x, v x ≤ 1
  mul : ∀ x y, v (x * y) = v x * v y
  add : ∀ x y, v (x + y) ≤ max (v x) (v y)
  neg : ∀ x, v (-x) = v x
  dvd : ∀ x y, v y ≤ v x → x ∣ y

section
variable {K : Type*} [CommRing K] [IsDomain K] [CharP K p] [PerfectRing K p] (V : ValuationRingNorm K)

noncomputable def wittDigitNorm (z : WittVector p K) : ℝ :=
  sInf (V.v '' {a | teichmuller p a ∣ z})

variable {p V}

theorem nonempty_norm_image_teichmuller_dvd (z : WittVector p K) : (V.v '' {a | teichmuller p a ∣ z}).Nonempty :=
  ⟨V.v 1, 1, by simp, rfl⟩

theorem bddBelow_norm_image_teichmuller_dvd (z : WittVector p K) : BddBelow (V.v '' {a | teichmuller p a ∣ z}) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact V.nonneg a⟩

theorem wittDigitNorm_le_of_teichmuller_dvd {z : WittVector p K} {a : K} (h : teichmuller p a ∣ z) : wittDigitNorm p V z ≤ V.v a :=
  csInf_le (bddBelow_norm_image_teichmuller_dvd z) ⟨a, h, rfl⟩

theorem le_wittDigitNorm {z : WittVector p K} {t : ℝ} (h : ∀ a, teichmuller p a ∣ z → t ≤ V.v a) :
    t ≤ wittDigitNorm p V z :=
  le_csInf (nonempty_norm_image_teichmuller_dvd z) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

theorem wittDigitNorm_nonneg (z : WittVector p K) : 0 ≤ wittDigitNorm p V z := le_wittDigitNorm fun a _ => V.nonneg a

theorem le_mul_wittDigitNorm {z : WittVector p K} {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, teichmuller p a ∣ z → t ≤ c * V.v a) : t ≤ c * wittDigitNorm p V z := by
  rcases hc.eq_or_lt with h0 | hpos
  · have := h 1 (by simp); rw [← h0] at this ⊢; simpa using this
  · have : t / c ≤ wittDigitNorm p V z := le_wittDigitNorm fun a ha => by
      rw [div_le_iff₀ hpos, mul_comm]; exact h a ha
    rwa [div_le_iff₀ hpos, mul_comm] at this

theorem teichmuller_dvd_teichmuller_of_norm_le {x y : K} (h : V.v y ≤ V.v x) : teichmuller p x ∣ teichmuller p y := by
  obtain ⟨c, rfl⟩ := V.dvd x y h
  exact ⟨teichmuller p c, map_mul _ _ _⟩

theorem dvd_of_teichmuller_dvd_teichmuller {a b : K} (h : teichmuller p a ∣ teichmuller p b) : a ∣ b := by
  have := map_dvd (constantCoeff (p := p) (R := K)) h
  simpa [teichmuller_coeff_zero] using this

theorem teichmuller_dvd_of_eq_teichmuller_add_p_mul {z w : WittVector p K} {a : K} (ha : teichmuller p a ∣ z)
    (hz : z = teichmuller p (z.coeff 0) + (p : WittVector p K) * w) : teichmuller p a ∣ w := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨w', hw'⟩ := exists_eq_teichmuller_coeff_zero_add_p_mul p s
  have h0 : (teichmuller p a * s).coeff 0 = a * s.coeff 0 := by
    have := (constantCoeff (p := p) (R := K)).map_mul (teichmuller p a) s
    simpa [teichmuller_coeff_zero] using this
  rw [h0, map_mul] at hz
  have hpw : (p : WittVector p K) * w = (p : WittVector p K) * (teichmuller p a * w') := by
    have e1 : teichmuller p a * s = teichmuller p a * (teichmuller p (s.coeff 0) + (p : WittVector p K) * w') :=
      congrArg _ hw'
    linear_combination e1 - hz
  exact ⟨w', mul_left_cancel₀ (p_nonzero p K) hpw⟩

theorem le_max_wittDigitNorm {z : WittVector p K} {t c : ℝ} (h : ∀ a, teichmuller p a ∣ z → t ≤ max (V.v a) c) :
    t ≤ max (wittDigitNorm p V z) c := by
  by_cases htc : t ≤ c
  · exact htc.trans (le_max_right _ _)
  · have htc' : c < t := not_le.mp htc
    refine le_trans (le_wittDigitNorm fun a ha => ?_) (le_max_left _ _)
    rcases le_max_iff.mp (h a ha) with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.mpr htc')

theorem wittDigitNorm_add_le_max (x y : WittVector p K) : wittDigitNorm p V (x + y) ≤ max (wittDigitNorm p V x) (wittDigitNorm p V y) := by
  apply le_max_wittDigitNorm; intro a ha
  rw [max_comm]; apply le_max_wittDigitNorm; intro b hb
  rcases le_total (V.v a) (V.v b) with hab | hab
  · exact (wittDigitNorm_le_of_teichmuller_dvd (dvd_add (dvd_trans (teichmuller_dvd_teichmuller_of_norm_le hab) ha) hb)).trans (le_max_left _ _)
  · exact (wittDigitNorm_le_of_teichmuller_dvd (dvd_add ha (dvd_trans (teichmuller_dvd_teichmuller_of_norm_le hab) hb))).trans (le_max_right _ _)

theorem wittDigitNorm_mul_le (x y : WittVector p K) : wittDigitNorm p V (x * y) ≤ wittDigitNorm p V x * wittDigitNorm p V y := by
  apply le_mul_wittDigitNorm (wittDigitNorm_nonneg x); intro b hb
  rw [mul_comm (wittDigitNorm p V x)]
  apply le_mul_wittDigitNorm (V.nonneg b); intro a ha
  have : teichmuller p (a * b) ∣ x * y := by rw [map_mul]; exact mul_dvd_mul ha hb
  exact (wittDigitNorm_le_of_teichmuller_dvd this).trans (by rw [V.mul, mul_comm])

theorem wittDigitNorm_neg (x : WittVector p K) : wittDigitNorm p V (-x) = wittDigitNorm p V x := by
  simp only [wittDigitNorm, dvd_neg]

theorem wittDigitNorm_teichmuller (b : K) : wittDigitNorm p V (teichmuller p b) = V.v b := by
  apply le_antisymm (wittDigitNorm_le_of_teichmuller_dvd dvd_rfl)
  apply le_wittDigitNorm; intro a ha
  obtain ⟨c, rfl⟩ := dvd_of_teichmuller_dvd_teichmuller ha
  rw [V.mul]; exact mul_le_of_le_one_right (V.nonneg a) (V.le_one c)

theorem norm_coeff_zero_le_wittDigitNorm (z : WittVector p K) : V.v (z.coeff 0) ≤ wittDigitNorm p V z := by
  apply le_wittDigitNorm; intro a ha
  have := map_dvd (constantCoeff (p := p) (R := K)) ha
  simp only [constantCoeff_apply, teichmuller_coeff_zero] at this
  obtain ⟨c, hc⟩ := this
  rw [hc, V.mul]; exact mul_le_of_le_one_right (V.nonneg a) (V.le_one c)

theorem wittDigitNorm_le_one (z : WittVector p K) : wittDigitNorm p V z ≤ 1 :=
  (wittDigitNorm_le_of_teichmuller_dvd (a := 1) (by simp)).trans (V.le_one 1)

end

section
universe uK uO
variable {Bb : Type*} [CommRing Bb] [CharP Bb p] [PerfectRing Bb p]
variable {K : Type uK} [CommRing K] [IsDomain K] [CharP K p] [PerfectRing K p]

noncomputable def comapWittVectorNorms (V : ValuationRingNorm K) (φ : Bb →+* K) : TeichmullerNorms (wittTeichmullerDecomposition p (R := Bb)) where
  nA := fun z => wittDigitNorm p V (map φ z)
  nB := fun b => V.v (φ b)
  nA_nonneg := fun z => wittDigitNorm_nonneg _
  nA_add := fun x y => by simp only [map_add]; exact wittDigitNorm_add_le_max _ _
  nA_neg := fun x => by simp only [map_neg]; exact wittDigitNorm_neg _
  nA_mul := fun x y => by simp only [map_mul]; exact wittDigitNorm_mul_le _ _
  nA_teich := fun b => by simp only [wittTeichmullerDecomposition, map_teichmuller]; exact wittDigitNorm_teichmuller _
  nB_red := fun z => by
    simp only [wittTeichmullerDecomposition, constantCoeff_apply]
    rw [← map_coeff]; exact norm_coeff_zero_le_wittDigitNorm _
  nA_d := fun z => by
    apply le_wittDigitNorm; intro a ha
    apply wittDigitNorm_le_of_teichmuller_dvd
    apply teichmuller_dvd_of_eq_teichmuller_add_p_mul ha
    have h := congrArg (map φ) ((wittTeichmullerDecomposition p (R := Bb)).decomp z)
    simp only [wittTeichmullerDecomposition, constantCoeff_apply, map_add, map_mul, map_teichmuller, map_natCast] at h
    rw [map_coeff]; exact h
  nB_add := fun x y => by simp only [map_add]; exact V.add _ _
  nB_neg := fun x => by simp only [map_neg]; exact V.neg _

end

end TeichmullerApproximation
end Desingularization.LogResolution.ExistenceOfResolution
