import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.HenselianFunctions.OverconvergentEvaluation
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PBasisGenerators
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

def valuationLtOneIdeal (R : Subring K) (hR : R ≤ v.integer) : Ideal R where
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

theorem mem_valuationLtOneIdeal_iff (R : Subring K) (hR : R ≤ v.integer) (r : R) : r ∈ valuationLtOneIdeal v R hR ↔ v (r : K) < 1 := Iff.rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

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

theorem nnnorm_eq_valuation_of_eq_unit_mul_monomial {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {f : K} (hf : f ∈ 𝒜.R j) {u : K}
    (hu : u ∈ 𝒜.R j) (hv : v u = 1) (a : K → ℤ) (hfa : f = u * ∏ y ∈ 𝒜.X j, y ^ a y) :
    ‖π ⟨f, hf⟩‖₊ = v f := by
  classical
  obtain ⟨hp, hpn⟩ := exists_nnnorm_prod_pow_eq_valuation 𝒜 hπ (𝒜.X j) (fun y => (a y).toNat) (fun y hy => hy)
  obtain ⟨hq, hqn⟩ := exists_nnnorm_prod_pow_eq_valuation 𝒜 hπ (𝒜.X j) (fun y => (-a y).toNat) (fun y hy => hy)
  have hq0 : v (∏ y ∈ 𝒜.X j, y ^ (-a y).toNat) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact Finset.prod_ne_zero_iff.2 fun y hy => pow_ne_zero _ (𝒜.X_mem j y hy).2
  have key : f * ∏ y ∈ 𝒜.X j, y ^ (-a y).toNat = u * ∏ y ∈ 𝒜.X j, y ^ (a y).toNat := by
    rw [hfa, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy0 := (𝒜.X_mem j y hy).2
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hy0]
    congr 1
    omega
  have hu1 := nnnorm_eq_one_of_norm_eq_one (norm_eq_one_of_valuation_eq_one 𝒜 hπ hu hv)
  have e1 : π ⟨f, hf⟩ * π ⟨_, hq⟩ = π ⟨u, hu⟩ * π ⟨_, hp⟩ := by
    rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext key
  have e2 := congrArg (fun x : F => ‖x‖₊) e1
  rw [nnnorm_mul, nnnorm_mul, hqn, hpn, hu1, one_mul] at e2
  have e3 : v f * v (∏ y ∈ 𝒜.X j, y ^ (-a y).toNat) = v u * v (∏ y ∈ 𝒜.X j, y ^ (a y).toNat) := by
    rw [← map_mul, ← map_mul, key]
  rw [hv, one_mul] at e3
  exact mul_right_cancel₀ hq0 (e2.trans e3.symm)

theorem comp_inclusion_mem_centredPoints {i j : 𝒜.ι} (h : 𝒜.le i j) {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) :
    π.comp (Subring.inclusion (𝒜.le_R i j h)) ∈ 𝒜.centredPoints F i := by
  refine ⟨fun c => hπ.1 c, fun f => hπ.2.1 _, fun x hx => ?_⟩
  obtain ⟨u, hu, hv, a, hxa⟩ := 𝒜.le_X i j h x hx
  exact nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ _ hu hv a hxa

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

theorem isAdmissible_evalPoint_of_norm_le_one [IsUltrametricDist F] (R : Subring K) {e : ℕ} (Q : R →+* F)
    (hQ : ∀ r, ‖Q r‖ ≤ 1 ∧ (v (r : K) < 1 → ‖Q r‖ < 1)) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) (Desingularization.HenselianFunctions.evalPoint Q s) := by
  have h1 : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint Q s a‖ ≤ 1 := Desingularization.HenselianFunctions.Overconvergence.norm_eval₂_le_one Q (fun r => (hQ r).1) s hs
  refine ⟨h1, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; exact (hQ r).2 hr
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (h1 a) (norm_nonneg _) hx

theorem isAdmissible_evalPoint_of_mem_centredPoints [IsUltrametricDist F] {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {e : ℕ}
    (σ : Fin e → F) (hσ : ∀ l, ‖σ l‖ ≤ 1) : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (Desingularization.HenselianFunctions.evalPoint π σ) :=
  isAdmissible_evalPoint_of_norm_le_one (𝒜.R j) π (hπ.2.1) σ hσ

theorem restrictPoint_mem_centredPoints {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (j : 𝒜.ι) : restrictPoint P (𝒜.R j) ∈ 𝒜.centredPoints F j := by
  refine ⟨fun c => P.commutes c, fun f => ⟨?_, fun h => ?_⟩, fun x hx => hP x⟩
  · have : ‖P (f : K)‖₊ ≤ 1 := (hP f).trans_le ((v.mem_integer_iff _).1 (𝒜.R_le j f.2))
    exact_mod_cast this
  · have : ‖P (f : K)‖₊ < 1 := (hP f).trans_lt h
    exact_mod_cast this

theorem norm_restrictPoint_le_one {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (R : Subring K) (hR : R ≤ v.integer) (r : R) :
    ‖restrictPoint P R r‖ ≤ 1 := by
  have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le ((v.mem_integer_iff _).1 (hR r.2))
  exact_mod_cast this

theorem injective_evalPoint_mul_gaussPoint {P : K →ₐ[k] F} {e : ℕ} {s : Fin e → F} (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s)
    (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    Function.Injective (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let ν' : v.integer := ⟨ν, 𝒜.R_le j ν.2⟩
  have hq : Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s (Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)) = 0 := by
    have h1 := congrArg (fun g => g (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p))
      (Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars (restrictPoint P v.integer) s ν')
    have h2 := congrArg (fun g => g p) (Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map (restrictPoint P v.integer) (fun l => (restrictPoint P v.integer) ν' * s l)
      (Subring.inclusion (𝒜.R_le j)))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
    rw [h1, h2]
    exact hp
  ext d
  have hg := hs.2 (Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)) d
  rw [hq, norm_zero] at hg
  have h0 : restrictPoint P v.integer ((Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion (𝒜.R_le j)) p)).coeff d) = 0 :=
    norm_le_zero_iff.1 hg
  rw [Desingularization.HenselianFunctions.HenselLemma.coeff_scaleVars, coeff_map] at h0
  have h3 : P ((ν : K) ^ d.degree * ((p.coeff d : 𝒜.R j) : K)) = 0 := by
    simpa [restrictPoint, ν'] using h0
  rw [map_eq_zero_iff P (fun a b h => (P : K →+* F).injective h)] at h3
  have h4 : coeff d p = 0 := by simpa [hν] using h3
  rw [h4, MvPolynomial.coeff_zero_apply]

theorem centredPoints_ext_of_le {i j : 𝒜.ι} (h : 𝒜.le i j) {π π' : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j)
    (he : π.comp (Subring.inclusion (𝒜.le_R i j h)) = π'.comp (Subring.inclusion (𝒜.le_R i j h))) :
    π = π' := by
  ext f
  obtain ⟨b, hb, hfb, u, hu, hv, a, hba⟩ := 𝒜.den i j h f f.2
  have hbj : b ∈ 𝒜.R j := 𝒜.le_R i j h hb
  have hn := nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ hbj hu hv a hba
  have hb0 : b ≠ 0 := by
    rw [hba]
    exact mul_ne_zero (by rintro rfl; simp at hv)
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

theorem isIsometricPoint_act [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {e : ℕ} (ℓ : ParametrizedPointMap k v F e)
    {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ l, ‖s l‖ ≤ 1) : IsIsometricPoint v (ℓ.act P s) := by
  intro f
  by_cases hf : f = 0
  · subst hf; simp
  obtain ⟨c, hc, g, hg, hact⟩ := ℓ.hf f hf
  rw [hact P s hP hs, nnnorm_mul, hP f]
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e)
  have hadm := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs
  have hn := (hR.2.2.2.2.1 g _ hg _ hadm).1
  have hc1 : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s (C c)‖ = 1 := by
    rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]
    have : ‖restrictPoint P v.integer c‖₊ = 1 := (hP c).trans hc
    have := congrArg (fun r : ℝ≥0 => (r : ℝ)) this
    simpa using this
  rw [nnnorm_eq_one_of_norm_eq_one ((norm_eq_of_norm_sub_lt (hn.trans_eq hc1.symm)).trans hc1), mul_one]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

theorem isAdmissible_and_injective_evalPoint_mul_gaussPoint [IsUltrametricDist F] {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {e : ℕ} {s : Fin e → F}
    (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) ∧
      Function.Injective (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  refine ⟨isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_, injective_evalPoint_mul_gaussPoint 𝒜 hs j ν hν⟩
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hs.1 l)

omit [NormedField F] [Algebra k F] in
theorem exists_ne_zero_mul_mem_chartRing (i : 𝒜.ι) (f : K) : ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ f * b ∈ 𝒜.R i := by
  classical
  have key : ∀ g : K, g ≠ 0 → v g ≤ 1 → ∃ b ∈ 𝒜.R i, b ≠ 0 ∧ g * b ∈ 𝒜.R i := fun g hg hv => by
    obtain ⟨j, hij, hj⟩ := 𝒜.elu i {g} (by simpa using hg.symm)
    obtain ⟨b, hb, hgb, u, -, hu, a, hba⟩ := 𝒜.den i j hij g ((hj g (Finset.mem_singleton_self g)).1 hv)
    refine ⟨b, hb, ?_, hgb⟩
    rw [hba]
    exact mul_ne_zero (by rintro rfl; simp at hu)
      (Finset.prod_ne_zero_iff.2 fun y hy => zpow_ne_zero _ (𝒜.X_mem j y hy).2)
  by_cases hf : f = 0
  · exact ⟨1, one_mem _, one_ne_zero, by rw [hf, zero_mul]; exact zero_mem _⟩
  rcases le_total (v f) 1 with h | h
  · exact key f hf h
  · obtain ⟨b, hb, hb0, hfb⟩ := key f⁻¹ (inv_ne_zero hf) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    refine ⟨f⁻¹ * b, hfb, mul_ne_zero (inv_ne_zero hf) hb0, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]; exact hb

omit [NormedField F] [Algebra k F] in
theorem exists_prime_isThickPBasisRing_chartRing : ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∀ j, Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p v (𝒜.R j) (𝒜.t j) := by
  obtain ⟨p, hp, hc, hq⟩ := PBasis.exists_charP_of_isFFiniteSubfield 𝒜.gr_fgr
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, hc, fun j => ?_⟩
  have h1 := 𝒜.pb j
  have h2 := 𝒜.thick
  rw [hq] at h1 h2
  exact ⟨h2, PBasis.isPBasis_of_isPIndependent_of_pSpansWithin p (𝒜.R j) (𝒜.t j) (exists_ne_zero_mul_mem_chartRing 𝒜 j) h1.1 h1.2, h1.2, 𝒜.t_mem j, 𝒜.R_le j, 𝒜.noetherian j⟩

omit [NormedField F] [Algebra k F] in
theorem groundField_le_chartRing (j : 𝒜.ι) : 𝒜.gr.toSubring ≤ 𝒜.R j := fun c hc => 𝒜.gr_mem j c hc

theorem eq_of_isPresentedFunction_of_eq_at_gaussPoint [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {e : ℕ}
    {s : Fin e → F} (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) {g : Subring (𝒜.R j)}
    {f f' : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} (hf : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f)
    (hf' : IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f')
    (h0 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) = f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l)) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → f π = f' π := by
  obtain ⟨p, hp, hc, hT⟩ := exists_prime_isThickPBasisRing_chartRing 𝒜
  haveI : Fact p.Prime := ⟨hp⟩
  exact IsPresentedFunction.eq_of_eq_at_gaussPoint p (hT j) (P : K →+* F) hP s ν hν ((v.mem_integer_iff _).1 (𝒜.R_le j ν.2)) hs hf hf' h0

end
end Desingularization.LogResolution.PushedBall.PointExtension
