import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationAtlas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AffineSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

def ltOneIdeal (R : Subring K) (hR : R ≤ v.integer) : Ideal R where
  carrier := {r | v (r : K) < 1}
  add_mem' := by
    intro a b ha hb
    show v ((a : K) + b) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
  zero_mem' := by show v ((0 : R) : K) < 1; simp
  smul_mem' := by
    intro c x hx
    show v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le ((v.mem_integer_iff _).1 (hR c.2))) hx

theorem mem_ltOneIdeal_iff (R : Subring K) (hR : R ≤ v.integer) (r : R) : r ∈ ltOneIdeal v R hR ↔ v (r : K) < 1 := Iff.rfl

theorem ltOneIdeal_isPrime (R : Subring K) (hR : R ≤ v.integer) : (ltOneIdeal v R hR).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_ltOneIdeal_iff]; simp
  · intro a b hab
    rw [mem_ltOneIdeal_iff, Subring.coe_mul, map_mul] at hab
    rw [mem_ltOneIdeal_iff, mem_ltOneIdeal_iff]
    by_contra h
    push Not at h
    have : (1 : ℝ≥0) ≤ v (a : K) * v (b : K) := one_mul (1 : ℝ≥0) ▸ mul_le_mul' h.1 h.2
    exact absurd hab (not_lt.2 this)

theorem extendedMaximalIdeal_eq_map_ltOneIdeal (R : Subring K) (hR : R ≤ v.integer) (e : ℕ) : extendedMaximalIdeal v R e = Ideal.map C (ltOneIdeal v R hR) := by
  apply le_antisymm
  · rw [extendedMaximalIdeal, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact Ideal.mem_map_of_mem _ hr
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact Ideal.subset_span ⟨r, hr, rfl⟩

theorem extendedMaximalIdeal_isPrime (R : Subring K) (hR : R ≤ v.integer) (e : ℕ) : (extendedMaximalIdeal v R e).IsPrime := by
  have := ltOneIdeal_isPrime v R hR
  have h := MvPolynomial.ker_map (σ := Fin e) (Ideal.Quotient.mk (ltOneIdeal v R hR))
  rw [Ideal.mk_ker] at h
  rw [extendedMaximalIdeal_eq_map_ltOneIdeal v R hR e, ← h]
  exact RingHom.ker_isPrime _

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ e : ℕ, IsIntegrallyClosed (MvPolynomial (Fin e) R)
  | 0 => IsIntegrallyClosed.of_equiv (isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | e + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin R e
    exact IsIntegrallyClosed.of_equiv (finSuccEquiv R e).symm.toRingEquiv

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ValuationAtlas k K v)

theorem norm_eq_of_norm_sub_lt [IsUltrametricDist F] {x y : F} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := y) (y := x - y) h.ne'
  rw [add_sub_cancel] at this
  rw [this, max_eq_left h.le]

theorem nnnorm_eq_one_of_norm_eq_one {x : F} (h : ‖x‖ = 1) : ‖x‖₊ = 1 := by
  rw [← NNReal.coe_eq_one, coe_nnnorm]; exact h

theorem norm_eq_one_of_valuation_eq_one {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {u : K} (hu : u ∈ 𝒜.R j)
    (hv : v u = 1) : ‖π ⟨u, hu⟩‖ = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hv
  have hi := 𝒜.inv_mem j u hu hv
  have h1 : π ⟨u, hu⟩ * π ⟨u⁻¹, hi⟩ = 1 := by
    rw [← map_mul, ← map_one π]; congr 1; exact Subtype.ext (by simp [hu0])
  have a := (hπ.2.1 ⟨u, hu⟩).1
  have b := (hπ.2.1 ⟨u⁻¹, hi⟩).1
  have h2 : ‖π ⟨u, hu⟩‖ * ‖π ⟨u⁻¹, hi⟩‖ = 1 := by rw [← norm_mul, h1, norm_one]
  have := norm_nonneg (π ⟨u⁻¹, hi⟩)
  have := mul_le_mul_of_nonneg_left b (norm_nonneg (π ⟨u, hu⟩))
  exact le_antisymm a (by nlinarith)

theorem exists_nnnorm_prod_pow_eq_valuation {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) (s : Finset K) (n : K → ℕ)
    (hs : ∀ y ∈ s, y ∈ 𝒜.X j) :
    ∃ h : (∏ y ∈ s, y ^ n y) ∈ 𝒜.R j, ‖π ⟨_, h⟩‖₊ = v (∏ y ∈ s, y ^ n y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp only [Finset.prod_empty]; rw [show (⟨1, _⟩ : 𝒜.R j) = 1 from rfl, map_one, nnnorm_one, map_one]⟩
  | insert y s hy ih =>
    obtain ⟨h1, h2⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
    have hyX := hs y (Finset.mem_insert_self y s)
    have hyR := (𝒜.X_mem j y hyX).1
    simp only [Finset.prod_insert hy]
    refine ⟨(𝒜.R j).mul_mem ((𝒜.R j).pow_mem hyR _) h1, ?_⟩
    have e : (⟨y ^ n y * ∏ z ∈ s, z ^ n z, (𝒜.R j).mul_mem ((𝒜.R j).pow_mem hyR _) h1⟩ : 𝒜.R j)
        = ⟨y, hyR⟩ ^ n y * ⟨_, h1⟩ := Subtype.ext (by simp)
    rw [e, map_mul, map_pow, nnnorm_mul, nnnorm_pow, h2, hπ.2.2 y hyX, map_mul, map_pow]

theorem nnnorm_eq_valuation_of_eq_mul_prod_pow {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {f : K} (hf : f ∈ 𝒜.R j) {γ : k} (hγ : γ ≠ 0) {u : K}
    (hu : u ∈ 𝒜.R j) (hv : v u = 1) (a : K → ℤ) (hfa : f = algebraMap k K γ * u * ∏ y ∈ 𝒜.X j, y ^ a y) :
    ‖π ⟨f, hf⟩‖₊ = v f := by
  classical
  obtain ⟨gn, gd, hn1, hd1, hgd, hg⟩ : ∃ gn gd : k, v (algebraMap k K gn) ≤ 1 ∧ v (algebraMap k K gd) ≤ 1 ∧
      algebraMap k K gd ≠ 0 ∧ algebraMap k K gd * algebraMap k K γ = algebraMap k K gn := by
    by_cases h : v (algebraMap k K γ) ≤ 1
    · exact ⟨γ, 1, h, by simp, by simp, by simp⟩
    · have h' : v (algebraMap k K γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨1, γ⁻¹, by simp, h', by simpa using hγ, by simp [hγ]⟩
  have hcn : ∀ (c : k) (hc : v (algebraMap k K c) ≤ 1), ‖π ⟨_, 𝒜.k_mem j c hc⟩‖₊ = v (algebraMap k K c) :=
    fun c hc => by rw [(hπ.1 c).2 hc, (hπ.1 c).1]
  obtain ⟨hp, hpn⟩ := exists_nnnorm_prod_pow_eq_valuation 𝒜 hπ (𝒜.X j) (fun y => (a y).toNat) (fun y hy => hy)
  obtain ⟨hq, hqn⟩ := exists_nnnorm_prod_pow_eq_valuation 𝒜 hπ (𝒜.X j) (fun y => (-a y).toNat) (fun y hy => hy)
  have hq0 : v (∏ y ∈ 𝒜.X j, y ^ (-a y).toNat) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact Finset.prod_ne_zero_iff.2 fun y hy => pow_ne_zero _ (𝒜.X_mem j y hy).2
  have key : algebraMap k K gd * f * ∏ y ∈ 𝒜.X j, y ^ (-a y).toNat =
      algebraMap k K gn * u * ∏ y ∈ 𝒜.X j, y ^ (a y).toNat := by
    rw [hfa, ← hg, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    congr 3
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy0 := (𝒜.X_mem j y hy).2
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hy0]
    congr 1
    omega
  have hu1 := nnnorm_eq_one_of_norm_eq_one (norm_eq_one_of_valuation_eq_one 𝒜 hπ hu hv)
  have e1 : π ⟨_, 𝒜.k_mem j gd hd1⟩ * π ⟨f, hf⟩ * π ⟨_, hq⟩ = π ⟨_, 𝒜.k_mem j gn hn1⟩ * π ⟨u, hu⟩ * π ⟨_, hp⟩ := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; exact Subtype.ext key
  have e2 := congrArg (fun x : F => ‖x‖₊) e1
  rw [nnnorm_mul, nnnorm_mul, nnnorm_mul, nnnorm_mul, hqn, hpn, hu1, mul_one, hcn gd hd1, hcn gn hn1] at e2
  have e3 : v (algebraMap k K gd) * v f * v (∏ y ∈ 𝒜.X j, y ^ (-a y).toNat) =
      v (algebraMap k K gn) * v u * v (∏ y ∈ 𝒜.X j, y ^ (a y).toNat) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, key]
  rw [hv, mul_one] at e3
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff v).2 hgd) (mul_right_cancel₀ hq0 (e2.trans e3.symm))

theorem comp_inclusion_mem_centredPoints {i j : 𝒜.ι} (h : 𝒜.le i j) {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) :
    π.comp (Subring.inclusion (𝒜.le_R i j h)) ∈ 𝒜.centredPoints F i := by
  refine ⟨fun c => ⟨(hπ.1 c).1, fun hc => (hπ.1 c).2 hc⟩, fun f => hπ.2.1 _, fun x hx => ?_⟩
  obtain ⟨γ, hγ, u, hu, hv, a, hxa⟩ := 𝒜.le_X i j h x hx
  exact nnnorm_eq_valuation_of_eq_mul_prod_pow 𝒜 hπ _ hγ hu hv a hxa

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ValuationAtlas k K v)

theorem isAdmissiblePoint_evalPoint_of_norm_le_one [IsUltrametricDist F] (R : Subring K) {e : ℕ} (Q : R →+* F)
    (hQ : ∀ r, ‖Q r‖ ≤ 1 ∧ (v (r : K) < 1 → ‖Q r‖ < 1)) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1) :
    IsAdmissiblePoint (extendedMaximalIdeal v R e) (evalPoint Q s) := by
  have h1 : ∀ a, ‖evalPoint Q s a‖ ≤ 1 := HenselSolutions.norm_eval₂_le_one Q (fun r => (hQ r).1) s hs
  refine ⟨h1, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    rw [evalPoint, eval₂Hom_C]; exact (hQ r).2 hr
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (h1 a) (norm_nonneg _) hx

theorem isAdmissiblePoint_evalPoint_of_mem_centredPoints [IsUltrametricDist F] {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {e : ℕ}
    (σ : Fin e → F) (hσ : ∀ l, ‖σ l‖ ≤ 1) : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R j) e) (evalPoint π σ) :=
  isAdmissiblePoint_evalPoint_of_norm_le_one (𝒜.R j) π (hπ.2.1) σ hσ

theorem restrictPoint_mem_centredPoints {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (j : 𝒜.ι) : restrictPoint P (𝒜.R j) ∈ 𝒜.centredPoints F j := by
  refine ⟨fun c => ⟨by rw [← P.commutes c]; exact hP _, fun _ => P.commutes c⟩, fun f => ⟨?_, fun h => ?_⟩, fun x hx => hP x⟩
  · have : ‖P (f : K)‖₊ ≤ 1 := (hP f).trans_le ((v.mem_integer_iff _).1 (𝒜.R_le j f.2))
    exact_mod_cast this
  · have : ‖P (f : K)‖₊ < 1 := (hP f).trans_lt h
    exact_mod_cast this

theorem norm_restrictPoint_le_one {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (R : Subring K) (hR : R ≤ v.integer) (r : R) :
    ‖restrictPoint P R r‖ ≤ 1 := by
  have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le ((v.mem_integer_iff _).1 (hR r.2))
  exact_mod_cast this

theorem injective_evalPoint_mul_of_isGaussPoint {P : K →ₐ[k] F} {e : ℕ} {s : Fin e → F} (hs : IsGaussPoint (restrictPoint P v.integer) s)
    (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    Function.Injective (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let ν' : v.integer := ⟨ν, 𝒜.R_le j ν.2⟩
  have hq : evalPoint (restrictPoint P v.integer) s (scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)) = 0 := by
    have h1 := congrArg (fun g => g (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p))
      (HenselSolutions.evalPoint_comp_scaleVars (restrictPoint P v.integer) s ν')
    have h2 := congrArg (fun g => g p) (HenselSolutions.evalPoint_comp_map (restrictPoint P v.integer) (fun l => (restrictPoint P v.integer) ν' * s l)
      (Subring.inclusion (𝒜.R_le j)))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
    rw [h1, h2]
    exact hp
  ext d
  have hg := hs.2 (scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)) d
  rw [hq, norm_zero] at hg
  have h0 : restrictPoint P v.integer ((scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)).coeff d) = 0 :=
    norm_le_zero_iff.1 hg
  rw [MultivariateHensel.coeff_scaleVars, coeff_map] at h0
  have h3 : P ((ν : K) ^ d.degree * ((p.coeff d : 𝒜.R j) : K)) = 0 := by
    simpa [restrictPoint, ν'] using h0
  rw [map_eq_zero_iff P (fun a b h => (P : K →+* F).injective h)] at h3
  have h4 : coeff d p = 0 := by simpa [hν] using h3
  rw [h4, MvPolynomial.coeff_zero_apply]

theorem eq_of_comp_inclusion_eq {i j : 𝒜.ι} (h : 𝒜.le i j) {π π' : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j)
    (he : π.comp (Subring.inclusion (𝒜.le_R i j h)) = π'.comp (Subring.inclusion (𝒜.le_R i j h))) :
    π = π' := by
  ext f
  obtain ⟨b, hb, hfb, γ, hγ, u, hu, hv, a, hba⟩ := 𝒜.den i j h f f.2
  have hbj : b ∈ 𝒜.R j := 𝒜.le_R i j h hb
  have hn := nnnorm_eq_valuation_of_eq_mul_prod_pow 𝒜 hπ hbj hγ hu hv a hba
  have hb0 : b ≠ 0 := by
    rw [hba]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (by rintro rfl; simp at hv))
      (Finset.prod_ne_zero_iff.2 fun y hy => zpow_ne_zero _ (𝒜.X_mem j y hy).2)
  have hπb : π ⟨b, hbj⟩ ≠ 0 := by
    intro h0; rw [h0, nnnorm_zero] at hn; exact hb0 ((v.zero_iff).1 hn.symm)
  have e1 := congrArg (fun g => g ⟨(f : K) * b, hfb⟩) he
  have e2 := congrArg (fun g => g ⟨b, hb⟩) he
  simp only [RingHom.comp_apply] at e1 e2
  have m1 : (Subring.inclusion (𝒜.le_R i j h) ⟨(f : K) * b, hfb⟩) = f * ⟨b, hbj⟩ := Subtype.ext rfl
  have m2 : (Subring.inclusion (𝒜.le_R i j h) ⟨b, hb⟩) = ⟨b, hbj⟩ := Subtype.ext rfl
  rw [m1, map_mul, map_mul] at e1
  rw [m2] at e2
  rw [← e2] at e1
  exact mul_right_cancel₀ hπb e1

theorem isIsometricPoint_act [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {e : ℕ} (ℓ : EntireLetter k v F e)
    {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ l, ‖s l‖ ≤ 1) : IsIsometricPoint v (ℓ.act P s) := by
  intro f
  by_cases hf : f = 0
  · subst hf; simp
  obtain ⟨c, hc, g, hg, hact⟩ := ℓ.hf f hf
  rw [hact P s hP hs, nnnorm_mul, hP f]
  have hR := henselianFunction_properties.2.1 (MvPolynomial (Fin e) v.integer) F (extendedMaximalIdeal v v.integer e)
  have hadm := HenselSolutions.isAdmissiblePoint_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs
  have hn := (hR.2.2.2.2.1 g _ hg _ hadm).1
  have hc1 : ‖evalPoint (restrictPoint P v.integer) s (C c)‖ = 1 := by
    rw [evalPoint, eval₂Hom_C]
    have : ‖restrictPoint P v.integer c‖₊ = 1 := (hP c).trans hc
    have := congrArg (fun r : ℝ≥0 => (r : ℝ)) this
    simpa using this
  rw [nnnorm_eq_one_of_norm_eq_one ((norm_eq_of_norm_sub_lt (hn.trans_eq hc1.symm)).trans hc1), mul_one]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ValuationAtlas k K v)

theorem isAdmissiblePoint_and_injective_evalPoint_mul [IsUltrametricDist F] {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {e : ℕ} {s : Fin e → F}
    (hs : IsGaussPoint (restrictPoint P v.integer) s) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R j) e) (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) ∧
      Function.Injective (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  refine ⟨isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_, injective_evalPoint_mul_of_isGaussPoint 𝒜 hs j ν hν⟩
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hs.1 l)

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer
