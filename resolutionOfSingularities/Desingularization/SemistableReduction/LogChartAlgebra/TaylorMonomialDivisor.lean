import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace RestrictedCoeffs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def restrictCoeffs (O : Subalgebra k K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (O : Set K) F) :
    MvPowerSeries σ O := fun d => ⟨coeff d F, h d⟩

theorem map_restrictCoeffs (O : Subalgebra k K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (O : Set K) F) :
    MvPowerSeries.map (algebraMap O K) (restrictCoeffs O F h) = F := by
  ext d; rw [coeff_map]; rfl

theorem hasCoeffsIn_map_algebraMap (O : Subalgebra k K) {σ : Type} (F : MvPowerSeries σ O) :
    HasCoeffsIn (O : Set K) (MvPowerSeries.map (algebraMap O K) F) := by
  intro d; rw [coeff_map]; exact (coeff d F).2

theorem hasCoeffsIn_mul (O : Subalgebra k K) {σ : Type} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (O : Set K) F) (hG : HasCoeffsIn (O : Set K) G) : HasCoeffsIn (O : Set K) (F * G) := by
  rw [← map_restrictCoeffs O F hF, ← map_restrictCoeffs O G hG, ← map_mul]; exact hasCoeffsIn_map_algebraMap O _

theorem hasCoeffsIn_pow (O : Subalgebra k K) {σ : Type} {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (O : Set K) F) (n : ℕ) : HasCoeffsIn (O : Set K) (F ^ n) := by
  rw [← map_restrictCoeffs O F hF, ← map_pow]; exact hasCoeffsIn_map_algebraMap O _

theorem exists_isUnit_coeff_mul_of_coeff_eq_one (O : Subalgebra k K) [IsLocalRing O] {σ : Type} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (O : Set K) F) (hG : HasCoeffsIn (O : Set K) G) {dF dG : σ →₀ ℕ}
    (h1 : coeff dF F = 1) (h2 : coeff dG G = 1) :
    ∃ e, ∃ h : coeff e (F * G) ∈ O, IsUnit (⟨coeff e (F * G), h⟩ : O) := by
  have hne : MvPowerSeries.map (IsLocalRing.residue O) (restrictCoeffs O F hF * restrictCoeffs O G hG) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have := congrArg (coeff dF) h0
      rw [coeff_map, map_zero] at this
      have h1' : coeff dF (restrictCoeffs O F hF) = 1 := Subtype.ext h1
      rw [h1', map_one] at this
      exact one_ne_zero this
    · intro h0
      have := congrArg (coeff dG) h0
      rw [coeff_map, map_zero] at this
      have h2' : coeff dG (restrictCoeffs O G hG) = 1 := Subtype.ext h2
      rw [h2', map_one] at this
      exact one_ne_zero this
  obtain ⟨e, he⟩ : ∃ e, coeff e (MvPowerSeries.map (IsLocalRing.residue O)
      (restrictCoeffs O F hF * restrictCoeffs O G hG)) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hne (MvPowerSeries.ext fun e => by rw [hc e, map_zero])
  have hval : ((coeff e (restrictCoeffs O F hF * restrictCoeffs O G hG) : O) : K) = coeff e (F * G) := by
    have := congrArg (coeff e)
      (map_mul (MvPowerSeries.map (algebraMap O K)) (restrictCoeffs O F hF) (restrictCoeffs O G hG))
    rw [map_restrictCoeffs, map_restrictCoeffs, coeff_map] at this
    exact this
  refine ⟨e, hval ▸ (coeff e (restrictCoeffs O F hF * restrictCoeffs O G hG)).2, ?_⟩
  have hu : IsUnit (coeff e (restrictCoeffs O F hF * restrictCoeffs O G hG)) := by
    rw [coeff_map] at he
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp he
  convert hu using 1
  exact Subtype.ext hval.symm

theorem exists_coeff_ne_zero_forall_coeff_mem_mul (hB : SubalgebraSpectrumProperties k) {R O : Subalgebra k K} [IsNoetherianRing R] (hO : IsValuationSubalgebra O) (hRO : R ≤ O)
    {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (hc : constantCoeff F ≠ 0) :
    ∃ d0, coeff d0 F ≠ 0 ∧ ∀ d, ∃ o ∈ O, coeff d F = o * coeff d0 F := by
  obtain ⟨T, hTS, hTf, hT⟩ := hB.fin_span (A := R) (S := Set.range fun d => coeff d F) inferInstance
    (by rintro _ ⟨d, rfl⟩; exact hF d)
  have hsub : ∀ x ∈ Desingularization.LogRegularModels.spanIn R T, x ∈ Desingularization.LogRegularModels.spanIn O T := by
    intro x hx
    have hx' : x ∈ Submodule.span R T := hx
    show x ∈ Submodule.span O T
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r y _ hy => ?_) hx'
    have : (r • y : K) = (⟨(r : K), hRO r.2⟩ : O) • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hy
  have h0 : constantCoeff F ∈ Desingularization.LogRegularModels.spanIn R T := by
    rw [hT]; exact Submodule.subset_span ⟨0, coeff_zero_eq_constantCoeff_apply F⟩
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · exfalso; rw [h] at h0; apply hc
      simpa [Desingularization.LogRegularModels.spanIn] using h0
    · exact h
  obtain ⟨α, hαT, hα⟩ := (hB.val hO).2.2 T hTf hTne
  obtain ⟨d0, rfl⟩ := hTS hαT
  have key : ∀ d, ∃ o ∈ O, coeff d F = o * coeff d0 F := by
    intro d
    have h1 : coeff d F ∈ Desingularization.LogRegularModels.spanIn O T := hsub _ (by rw [hT]; exact Submodule.subset_span ⟨d, rfl⟩)
    rw [hα] at h1
    obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨o, o.2, by rw [← ho, Subalgebra.smul_def, smul_eq_mul]⟩
  refine ⟨d0, ?_, key⟩
  intro hz
  obtain ⟨o, -, ho⟩ := key 0
  apply hc; rw [← coeff_zero_eq_constantCoeff_apply, ho, hz, mul_zero]

theorem coeff_div_mem_of_mul_eq_C_mul (hB : SubalgebraSpectrumProperties k) {R O : Subalgebra k K} [IsNoetherianRing R] (hO : IsValuationSubalgebra O) (hRO : R ≤ O)
    {σ : Type} {a b V : MvPowerSeries σ K} {m m' : K} (ha : HasCoeffsIn (R : Set K) a)
    (hb : HasCoeffsIn (R : Set K) b) (hV : HasCoeffsIn (R : Set K) V) (ham : constantCoeff a = m)
    (hbm : constantCoeff b = m') (hm : m ≠ 0) (hm' : m' ≠ 0) (hab : a * b = C (m * m') * V) :
    ∀ d, coeff d a / m ∈ O := by
  have : IsLocalRing O := hB.loc_iff.mp (hB.val hO).1
  obtain ⟨da, hα0, hα⟩ := exists_coeff_ne_zero_forall_coeff_mem_mul hB hO hRO ha (by rw [ham]; exact hm)
  obtain ⟨db, hβ0, hβ⟩ := exists_coeff_ne_zero_forall_coeff_mem_mul hB hO hRO hb (by rw [hbm]; exact hm')
  have hA : HasCoeffsIn (O : Set K) (C (coeff da a)⁻¹ * a) := by
    intro d; obtain ⟨o, ho, he⟩ := hα d
    rw [coeff_C_mul, he, mul_comm o, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]; exact ho
  have hB' : HasCoeffsIn (O : Set K) (C (coeff db b)⁻¹ * b) := by
    intro d; obtain ⟨o, ho, he⟩ := hβ d
    rw [coeff_C_mul, he, mul_comm o, ← mul_assoc, inv_mul_cancel₀ hβ0, one_mul]; exact ho
  obtain ⟨e, he, hu⟩ := exists_isUnit_coeff_mul_of_coeff_eq_one O hA hB' (dF := da) (dG := db)
    (by rw [coeff_C_mul, inv_mul_cancel₀ hα0]) (by rw [coeff_C_mul, inv_mul_cancel₀ hβ0])
  obtain ⟨o1, ho1, h1⟩ := hα 0
  obtain ⟨o2, ho2, h2⟩ := hβ 0
  have hm1 : m = o1 * coeff da a := by rw [← ham, ← coeff_zero_eq_constantCoeff_apply]; exact h1
  have hm2 : m' = o2 * coeff db b := by rw [← hbm, ← coeff_zero_eq_constantCoeff_apply]; exact h2
  have hprod : coeff e (C (coeff da a)⁻¹ * a * (C (coeff db b)⁻¹ * b)) = o1 * (o2 * coeff e V) := by
    have : C (coeff da a)⁻¹ * a * (C (coeff db b)⁻¹ * b) =
        C ((coeff da a)⁻¹ * (coeff db b)⁻¹ * (m * m')) * V := by
      rw [show C (coeff da a)⁻¹ * a * (C (coeff db b)⁻¹ * b) =
        C (coeff da a)⁻¹ * C (coeff db b)⁻¹ * (a * b) by ring, hab]
      simp only [map_mul]; ring
    rw [this, coeff_C_mul, hm1, hm2]; field_simp
  have hu' : IsUnit ((⟨o1, ho1⟩ : O) * ((⟨o2, ho2⟩ : O) * ⟨coeff e V, hRO (hV e)⟩)) := by
    convert hu using 1
    apply Subtype.ext
    exact hprod.symm
  have hU1 := (hB.isU_iff (⟨o1, ho1⟩ : O)).mpr (isUnit_of_mul_isUnit_left hu')
  intro d
  obtain ⟨o, ho, hd⟩ := hα d
  rw [hd, hm1, mul_div_mul_right _ _ hα0, div_eq_mul_inv]
  exact O.mul_mem ho hU1.2.2

end RestrictedCoeffs

theorem taylorPreservesMonomialDivisor_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : NormalEqInfLocalizationsHeightOne.{u}) :
    TaylorPreservesMonomialDivisor k := by
  intro K _ _ R hR σ _ τ g m hτ0 hτR hgR hg0 hgτ hmR hm0 hgm
  obtain ⟨-, hRn, -, hRnoeth, -⟩ := hB.pt hR
  have := hRnoeth
  obtain ⟨n, hn⟩ := hgm.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have hrm : (r : K) * m = g ^ n := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  have hr0 : (r : K) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrm; exact pow_ne_zero n hg0 hrm.symm
  have hUR : HasCoeffsIn (R : Set K) (C g⁻¹ * τ g) := by
    intro d; obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hgτ d)
    rw [coeff_C_mul, ← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm (s : K) g, ← mul_assoc,
      inv_mul_cancel₀ hg0, one_mul]
    exact s.2
  have hτg : τ g = C g * (C g⁻¹ * τ g) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  have e1 : m * (r : K) = g ^ n := by rw [mul_comm]; exact hrm
  have hab : τ m * τ (r : K) = C (m * (r : K)) * (C g⁻¹ * τ g) ^ n := by
    rw [e1, ← map_mul τ, e1, map_pow]
    conv_lhs => rw [hτg]
    rw [mul_pow, ← map_pow]
  have hx : ∀ d, coeff d (τ m) / m ∈ R := by
    intro d
    apply hRn
    refine hB.normal_val.mpr fun O hO hRO => ?_
    exact RestrictedCoeffs.coeff_div_mem_of_mul_eq_C_mul hB hO hRO (hτR m hmR) (hτR _ r.2) (RestrictedCoeffs.hasCoeffsIn_pow R hUR n) (hτ0 m) (hτ0 _)
      hm0 hr0 hab d
  intro d
  show _ ∈ Submodule.span R {m}
  refine Submodule.mem_span_singleton.mpr ⟨⟨_, hx d⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact div_mul_cancel₀ _ hm0

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
