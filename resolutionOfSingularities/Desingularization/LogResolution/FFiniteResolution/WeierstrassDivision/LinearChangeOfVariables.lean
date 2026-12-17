import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
universe u

open MvPowerSeries Filter Topology

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
namespace SubstSeries.RegularInLastVariable

section

variable {Ω : Type u} [NontriviallyNormedField Ω]

noncomputable def monomialValue {ι : Type*} [Fintype ι] (y : ι → Ω) (n : ι →₀ ℕ) : Ω := ∏ i, y i ^ n i

lemma monomialValue_zero {ι : Type*} [Fintype ι] (y : ι → Ω) : monomialValue y 0 = 1 := by simp [monomialValue]

lemma monomialValue_add {ι : Type*} [Fintype ι] (y : ι → Ω) (n n' : ι →₀ ℕ) :
    monomialValue y (n + n') = monomialValue y n * monomialValue y n' := by
  simp [monomialValue, pow_add, Finset.prod_mul_distrib]

lemma norm_monomialValue_le_pow_degree {ι : Type*} [Fintype ι] (y : ι → Ω) {ρ : ℝ} (_hρ : 0 ≤ ρ) (hy : ∀ i, ‖y i‖ ≤ ρ)
    (n : ι →₀ ℕ) : ‖monomialValue y n‖ ≤ ρ ^ Finsupp.degree n := by
  rw [monomialValue, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

lemma exists_norm_le_lt_one {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, ‖y i‖ ≤ ρ := by
  refine ⟨((Finset.univ.sup fun i => ‖y i‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, fun i => ?_⟩
  · have : (Finset.univ.sup fun i => ‖y i‖₊) < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]
      intro i _
      have := hy i
      exact_mod_cast this
    exact_mod_cast this
  · exact_mod_cast Finset.le_sup (f := fun i => ‖y i‖₊) (Finset.mem_univ i)

lemma tendsto_cofinite_zero_of_norm_le_pow {X : Type*} (F : X → Ω) (d : X → ℕ)
    (hfin : ∀ N, {x | F x ≠ 0 ∧ d x ≤ N}.Finite)
    {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ x, ‖F x‖ ≤ C * ρ ^ d x) :
    Tendsto F cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * ρ ^ N < ε := by
    have : Tendsto (fun N : ℕ => C * ρ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul C
    exact (this.eventually (gt_mem_nhds hε)).exists
  rw [eventually_cofinite]
  refine (hfin N).subset (fun x hx => ?_)
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hx ⊢
  have hne : F x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  refine ⟨hne, ?_⟩
  by_contra hlt
  push Not at hlt
  have hp : ρ ^ d x ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ.le hlt.le
  have hx2 := h x
  have hC : 0 ≤ C := by
    by_contra hc
    push Not at hc
    nlinarith [pow_nonneg hρ0 (d x), norm_nonneg (F x)]
  nlinarith [mul_le_mul_of_nonneg_left hp hC]

variable {F₁ : Subfield Ω}

lemma norm_coe_le_one (hF : IsCoefficientField F₁) (x : F₁) : ‖(x : Ω)‖ ≤ 1 := by
  by_cases h : (x : Ω) = 0
  · simp [h]
  · exact (hF.1 x x.2 h).le

lemma coeff_mk {σ R : Type*} [Semiring R] (f : (σ →₀ ℕ) → R) (p : σ →₀ ℕ) :
    coeff p (f : MvPowerSeries σ R) = f p := rfl

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

lemma summable_mul_monomialValue_of_norm_le {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (c : (ι →₀ ℕ) → Ω) {C : ℝ} (hc : ∀ n, ‖c n‖ ≤ C) : Summable (fun n => c n * monomialValue y n) := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_cofinite_zero_of_norm_le_pow _ Finsupp.degree (fun N => (Finsupp.finite_of_degree_le N).subset
    (fun x hx => hx.2)) h0 h1 (C := C) (fun n => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc n) (norm_monomialValue_le_pow_degree y h0 hle n) (norm_nonneg _) ((norm_nonneg _).trans (hc n))

variable (F₁ : Subfield Ω)

noncomputable def substInl {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    MvPowerSeries (Fin a) Ω :=
  fun m => ∑' n : ι →₀ ℕ, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * monomialValue y n

lemma coeff_substInl {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (G : MvPowerSeries (ι ⊕ Fin a) F₁)
    (m : Fin a →₀ ℕ) : coeff m (substInl F₁ y G) =
      ∑' n : ι →₀ ℕ, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * monomialValue y n := rfl

lemma substPoint_eq_substInl {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁) :
    substPoint F₁ y G = substInl F₁ y G := rfl

variable {F₁}

noncomputable def reindexInl {ι κ : Type*} {a : ℕ} (e : ι ≃ κ) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    MvPowerSeries (κ ⊕ Fin a) F₁ :=
  fun p => coeff (Finsupp.equivMapDomain (Equiv.sumCongr e.symm (Equiv.refl _)) p) G

lemma memIntegralSubstSeries_substInl {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : MemIntegralSubstSeries F₁ (substInl F₁ y G) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, y ∘ e.symm,
    reindexInl e G,
    fun i => hy _, ?_⟩
  ext m
  rw [substPoint_eq_substInl, coeff_substInl, coeff_substInl, ← (Finsupp.equivCongrLeft e).tsum_eq]
  congr 1
  ext n
  congr 1
  · unfold reindexInl
    rw [coeff_mk]
    congr 3
    ext x
    cases x <;> simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  · simp only [monomialValue, Function.comp_apply, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
    exact (e.symm.prod_comp (fun i => y i ^ n i)).symm

end

section

noncomputable def prodLinearFormsPow {R : Type*} [CommSemiring R] {a : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (d : Fin a →₀ ℕ) : MvPolynomial (Fin a) R :=
  ∏ i, (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d i

lemma isHomogeneous_prodLinearFormsPow {R : Type*} [CommSemiring R] {a : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (d : Fin a →₀ ℕ) : (prodLinearFormsPow A d).IsHomogeneous d.degree := by
  rw [Finsupp.degree_eq_sum]
  have := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i => (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d i) (fun i => 1 * d i)
    (fun i _ => (MvPolynomial.IsHomogeneous.sum _ _ 1
      (fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _)).pow (d i))
  simpa [prodLinearFormsPow] using this

lemma prodLinearFormsPow_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {a : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (d : Fin a →₀ ℕ) :
    prodLinearFormsPow (A.map f) d = MvPolynomial.map f (prodLinearFormsPow A d) := by
  simp [prodLinearFormsPow, map_prod, map_pow, map_sum]

lemma coeff_prodLinearFormsPow_eq_zero_of_degree_ne {R : Type*} [CommSemiring R] {a : ℕ} (A : Matrix (Fin a) (Fin a) R)
    {d n : Fin a →₀ ℕ} (h : d.degree ≠ n.degree) : MvPolynomial.coeff n (prodLinearFormsPow A d) = 0 :=
  (isHomogeneous_prodLinearFormsPow A d).coeff_eq_zero (Ne.symm h)

noncomputable def degreeLE {a : ℕ} (N : ℕ) : Finset (Fin a →₀ ℕ) := (Finsupp.finite_of_degree_le N).toFinset

lemma mem_degreeLE {a : ℕ} {N : ℕ} {d : Fin a →₀ ℕ} : d ∈ degreeLE N ↔ d.degree ≤ N := by
  simp [degreeLE]

variable {Ω : Type u} [NontriviallyNormedField Ω]

lemma coe_prodLinearFormsPow {a : ℕ} (A : Matrix (Fin a) (Fin a) Ω) (d : Fin a →₀ ℕ) :
    ((prodLinearFormsPow A d : MvPolynomial (Fin a) Ω) : MvPowerSeries (Fin a) Ω) =
      d.prod fun s e => (∑ j, MvPowerSeries.C (A s j) * MvPowerSeries.X j : MvPowerSeries (Fin a) Ω) ^ e := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), prodLinearFormsPow,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp [map_prod, map_pow, map_sum, map_mul]

lemma coeff_linearSubst {a : ℕ} (A : Matrix (Fin a) (Fin a) Ω) (f : MvPowerSeries (Fin a) Ω)
    (n : Fin a →₀ ℕ) :
    coeff n (linearSubst A f) = ∑ d ∈ degreeLE n.degree, coeff d f * MvPolynomial.coeff n (prodLinearFormsPow A d) := by
  classical
  rw [linearSubst, coe_substAlgHom,
    coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp)]
  simp_rw [← coe_prodLinearFormsPow, MvPolynomial.coeff_coe, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := degreeLE n.degree)]
  intro d hd
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, mem_degreeLE]
  by_contra h
  exact hd (by rw [coeff_prodLinearFormsPow_eq_zero_of_degree_ne A (by omega), mul_zero])

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  {F₁ : Subfield Ω}

lemma prodLinearFormsPow_map_subtype {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁) (d : Fin a →₀ ℕ) :
    prodLinearFormsPow (A.map (↑) : Matrix (Fin a) (Fin a) Ω) d = MvPolynomial.map F₁.subtype (prodLinearFormsPow A d) := by
  rw [← prodLinearFormsPow_map]; rfl

lemma norm_coeff_prodLinearFormsPow_le_one (hF : IsCoefficientField F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (d n : Fin a →₀ ℕ) :
    ‖MvPolynomial.coeff n (prodLinearFormsPow (A.map (↑) : Matrix (Fin a) (Fin a) Ω) d)‖ ≤ 1 := by
  rw [prodLinearFormsPow_map_subtype, MvPolynomial.coeff_map]
  exact norm_coe_le_one hF _

noncomputable def linearChangeInr {ι : Type*} {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) : MvPowerSeries (ι ⊕ Fin a) F₁ :=
  fun p => ∑ d ∈ degreeLE (Finsupp.sumFinsuppEquivProdFinsupp p).2.degree,
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp p).1, d)) G *
      MvPolynomial.coeff (Finsupp.sumFinsuppEquivProdFinsupp p).2 (prodLinearFormsPow A d)

lemma coeff_linearChangeInr {ι : Type*} {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁) (G : MvPowerSeries (ι ⊕ Fin a) F₁)
    (ν : ι →₀ ℕ) (m : Fin a →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (ν, m)) (linearChangeInr A G) =
      ∑ d ∈ degreeLE m.degree, coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (ν, d)) G *
        MvPolynomial.coeff m (prodLinearFormsPow A d) := by
  unfold linearChangeInr
  rw [coeff_mk, Equiv.apply_symm_apply]

lemma linearSubst_substInl (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (A : Matrix (Fin a) (Fin a) F₁) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    linearSubst (A.map (↑)) (substInl F₁ y G) = substInl F₁ y (linearChangeInr A G) := by
  ext m
  rw [coeff_linearSubst, coeff_substInl]
  simp_rw [coeff_substInl, coeff_linearChangeInr, prodLinearFormsPow_map_subtype, MvPolynomial.coeff_map, Subfield.subtype_apply]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun d _ => ?_)]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← tsum_mul_right]
    congr 1
    ext n
    ring
  · simp_rw [mul_assoc]
    have := summable_mul_monomialValue_of_norm_le y hy
      (fun n => ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, d)) G : F₁) : Ω) *
        ((MvPolynomial.coeff m (prodLinearFormsPow A d) : F₁) : Ω)) (C := 1)
      (fun n => by rw [norm_mul]; exact mul_le_one₀ (norm_coe_le_one hF _) (norm_nonneg _) (norm_coe_le_one hF _))
    refine this.congr (fun n => ?_)
    ring

lemma eval_eq_tsum_monomialValue {a : ℕ} (f : MvPowerSeries (Fin a) Ω) (z : Fin a → Ω) :
    eval f z = ∑' m, coeff m f * monomialValue z m := rfl

lemma eval_linearSubst (hF : IsCoefficientField F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (f : MvPowerSeries (Fin a) Ω) {C : ℝ} (hC : ∀ m, ‖coeff m f‖ ≤ C) (z : Fin a → Ω) (hz : z ∈ OpenUnitPolydisc a) :
    eval (linearSubst (A.map (↑)) f) z = eval f (fun i => ∑ j, (A i j : Ω) * z j) := by
  classical
  set A' : Matrix (Fin a) (Fin a) Ω := A.map (↑)
  set F : (Fin a →₀ ℕ) × (Fin a →₀ ℕ) → Ω :=
    fun x => coeff x.1 f * MvPolynomial.coeff x.2 (prodLinearFormsPow A' x.1) * monomialValue z x.2 with hFdef
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one z hz
  have hsum : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine tendsto_cofinite_zero_of_norm_le_pow F (fun x => x.2.degree) (fun N =>
      ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        (fun x hx => ?_)) h0 h1 (C := C) (fun x => ?_)
    · simp only [Set.mem_ofPred_eq, Set.mem_prod] at hx ⊢
      refine ⟨?_, hx.2⟩
      by_contra hlt
      apply hx.1
      simp only [hFdef]
      rw [coeff_prodLinearFormsPow_eq_zero_of_degree_ne A' (by omega), mul_zero, zero_mul]
    · simp only [hFdef, norm_mul]
      have := norm_coeff_prodLinearFormsPow_le_one (Ω := Ω) hF A x.1 x.2
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      calc ‖coeff x.1 f‖ * ‖MvPolynomial.coeff x.2 (prodLinearFormsPow A' x.1)‖ * ‖monomialValue z x.2‖
          ≤ C * 1 * ρ ^ x.2.degree :=
            mul_le_mul (mul_le_mul (hC _) this (norm_nonneg _) hC0) (norm_monomialValue_le_pow_degree z h0 hle _)
              (norm_nonneg _) (by positivity)
        _ = C * ρ ^ x.2.degree := by ring
  have hL : eval (linearSubst A' f) z = ∑' n, ∑' d, F (d, n) := by
    rw [eval_eq_tsum_monomialValue]
    congr 1
    ext n
    rw [coeff_linearSubst, tsum_eq_sum (s := degreeLE n.degree), Finset.sum_mul]
    intro d hd
    rw [mem_degreeLE] at hd
    simp only [hFdef]
    rw [coeff_prodLinearFormsPow_eq_zero_of_degree_ne A' (by omega), mul_zero, zero_mul]
  have hR : eval f (fun i => ∑ j, (A i j : Ω) * z j) = ∑' d, ∑' n, F (d, n) := by
    rw [eval_eq_tsum_monomialValue]
    congr 1
    ext d
    have hm : monomialValue (fun i => ∑ j, (A i j : Ω) * z j) d = MvPolynomial.eval z (prodLinearFormsPow A' d) := by
      simp [monomialValue, prodLinearFormsPow, A', map_prod, map_pow, map_sum]
    rw [hm, MvPolynomial.eval_eq', Finset.mul_sum, tsum_eq_sum (s := (prodLinearFormsPow A' d).support)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [hFdef, monomialValue]
      ring
    · intro n hn
      rw [MvPolynomial.notMem_support_iff] at hn
      simp only [hFdef]
      rw [hn, mul_zero, zero_mul]
  rw [hL, hR]
  exact hsum.tsum_comm (f := fun d n => F (d, n))

lemma memIntegralSubstSeries_linearSubst (hF : IsCoefficientField F₁) {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁)
    (f : MvPowerSeries (Fin a) Ω) (hf : MemIntegralSubstSeries F₁ f) : MemIntegralSubstSeries F₁ (linearSubst (A.map (↑)) f) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hf
  rw [substPoint_eq_substInl, linearSubst_substInl hF y hy]
  exact memIntegralSubstSeries_substInl y hy _

lemma norm_coeff_substInl_le_one (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (G : MvPowerSeries (ι ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖coeff m (substInl F₁ y G)‖ ≤ 1 := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  rw [coeff_substInl]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun n => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (norm_coe_le_one hF _) (norm_nonneg _)
    ((norm_monomialValue_le_pow_degree y h0 hle n).trans (pow_le_one₀ h0 h1.le))

end

end SubstSeries.RegularInLastVariable

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.RegularInLastVariable in
theorem linearSubstPreserves_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : LinearSubstPreserves F₁ := by
  intro a A _ f
  refine ⟨?_, memIntegralSubstSeries_linearSubst hF A f, ?_⟩
  · rintro ⟨c, g, hg, rfl⟩
    exact ⟨c, _, memIntegralSubstSeries_linearSubst hF A g hg, by rw [map_smul]⟩
  · rintro z hz ⟨c, g, ⟨k, y, G, hy, rfl⟩, rfl⟩
    refine eval_linearSubst hF A _ (C := ‖c‖) (fun m => ?_) z hz
    rw [MvPowerSeries.coeff_smul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_coeff_substInl_le_one hF y hy G m)

namespace SubstSeries.RegularInLastVariable

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  {F₁ : Subfield Ω}

noncomputable def evalInlZero {ι : Type*} {a : ℕ} (G : MvPowerSeries (ι ⊕ Fin a) F₁) : MvPowerSeries (Fin a) F₁ :=
  fun m => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, m)) G

lemma norm_coeff_substInl_sub_evalInlZero_le (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hle : ∀ i, ‖y i‖ ≤ ρ)
    (G : MvPowerSeries (ι ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    ‖coeff m (substInl F₁ y G) - ((coeff m (evalInlZero G) : F₁) : Ω)‖ ≤ ρ := by
  classical
  rw [coeff_substInl]
  set f := fun n => ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) * monomialValue y n
  have hs : Summable f := summable_mul_monomialValue_of_norm_le y hy _ (C := 1) (fun n => norm_coe_le_one hF _)
  have hsplit : ∑' n, f n = f 0 + ∑' n, (if n = 0 then 0 else f n) := hs.tsum_eq_add_tsum_ite 0
  have hf0 : f 0 = ((coeff m (evalInlZero G) : F₁) : Ω) := by
    simp only [f, monomialValue_zero, mul_one]
    rfl
  rw [hsplit, hf0, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 (fun n => ?_)
  split_ifs with hn
  · simpa using h0
  · simp only [f, norm_mul]
    have hd : Finsupp.degree n ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one hF _)).trans
      ((norm_monomialValue_le_pow_degree y h0 hle n).trans (pow_le_of_le_one h0 h1 hd))

lemma reducesTo_substInl_evalInlZero (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (G : MvPowerSeries (ι ⊕ Fin a) F₁) : ReducesTo F₁ (substInl F₁ y G) (evalInlZero G) := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  intro m
  rw [mapCoeffField, coeff_map]
  exact (norm_coeff_substInl_sub_evalInlZero_le hF y hy h0 h1.le hle G m).trans_lt h1

noncomputable def evalSeries {ι : Type*} [Fintype ι] (y : ι → Ω) (P : MvPowerSeries ι F₁) : Ω :=
  ∑' n, ((coeff n P : F₁) : Ω) * monomialValue y n

lemma summable_prod_mul_monomialValue {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (w : κ → Ω) (hw : ∀ i, ‖w i‖ < 1) (c : (ι →₀ ℕ) → Ω) (c' : (κ →₀ ℕ) → Ω)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hc' : ∀ n, ‖c' n‖ ≤ 1) :
    Summable fun x : (ι →₀ ℕ) × (κ →₀ ℕ) => (c x.1 * monomialValue y x.1) * (c' x.2 * monomialValue w x.2) := by
  obtain ⟨ρ, h0, h1, hle⟩ := exists_norm_le_lt_one y hy
  obtain ⟨ρ', h0', h1', hle'⟩ := exists_norm_le_lt_one w hw
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_cofinite_zero_of_norm_le_pow _ (fun x => x.1.degree + x.2.degree) (fun N =>
    ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
      (fun x hx => ?_)) (le_max_of_le_left h0) (max_lt h1 h1') (C := 1) (fun x => ?_)
  · simp only [Set.mem_ofPred_eq, Set.mem_prod] at hx ⊢
    exact ⟨by omega, by omega⟩
  · rw [norm_mul, norm_mul, norm_mul, one_mul, pow_add]
    exact mul_le_mul
      ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans
        (norm_monomialValue_le_pow_degree y (le_max_of_le_left h0) (fun i => (hle i).trans (le_max_left _ _)) _))
      ((mul_le_of_le_one_left (norm_nonneg _) (hc' _)).trans
        (norm_monomialValue_le_pow_degree w (le_max_of_le_left h0) (fun i => (hle' i).trans (le_max_right _ _)) _))
      (by positivity) (by positivity)

lemma summable_coeff_mul_monomialValue (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (P : MvPowerSeries ι F₁) : Summable fun n => ((coeff n P : F₁) : Ω) * monomialValue y n :=
  summable_mul_monomialValue_of_norm_le y hy _ (C := 1) (fun n => norm_coe_le_one hF _)

lemma evalSeries_mul (hF : IsCoefficientField F₁) {ι : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (P Q : MvPowerSeries ι F₁) : evalSeries y (P * Q) = evalSeries y P * evalSeries y Q := by
  classical
  have hprod : Summable fun x : (ι →₀ ℕ) × (ι →₀ ℕ) =>
      (((coeff x.1 P : F₁) : Ω) * monomialValue y x.1) * (((coeff x.2 Q : F₁) : Ω) * monomialValue y x.2) :=
    summable_prod_mul_monomialValue y hy y hy (fun n => ((coeff n P : F₁) : Ω)) (fun n => ((coeff n Q : F₁) : Ω))
      (fun n => norm_coe_le_one hF _) (fun n => norm_coe_le_one hF _)
  have hs := (summable_coeff_mul_monomialValue hF y hy P).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_coeff_mul_monomialValue hF y hy Q) hprod
  unfold evalSeries
  rw [hs]
  congr 1
  ext n
  rw [coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, monomialValue_add]
  ring

lemma evalSeries_sum (hF : IsCoefficientField F₁) {ι α : Type*} [Fintype ι] (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1)
    (s : Finset α) (P : α → MvPowerSeries ι F₁) : evalSeries y (∑ j ∈ s, P j) = ∑ j ∈ s, evalSeries y (P j) := by
  unfold evalSeries
  simp_rw [map_sum]
  push_cast
  simp_rw [Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun j _ => summable_coeff_mul_monomialValue hF y hy (P j))

lemma tsum_coeff_mul_monomialValue_eq_eval₂ {κ : Type*} [Fintype κ] (w : κ → Ω) (p : MvPolynomial κ F₁) :
    ∑' ξ, ((MvPolynomial.coeff ξ p : F₁) : Ω) * monomialValue w ξ = MvPolynomial.eval₂ F₁.subtype w p := by
  classical
  rw [MvPolynomial.eval₂_eq', tsum_eq_sum (s := p.support)]
  · rfl
  · intro ξ hξ
    rw [MvPolynomial.notMem_support_iff.mp hξ]
    simp

lemma exists_finset_mem_ideal_span_range {R α : Type*} [CommRing R] [IsNoetherianRing R] (g : α → R) :
    ∃ T : Finset α, ∀ m, g m ∈ Ideal.span (Set.range fun j : T => g j) := by
  classical
  obtain ⟨J, ⟨T, hT⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr inferInstance
    {J | ∃ T : Finset α, J = Ideal.span (Set.range fun j : T => g j)} ⟨_, ∅, rfl⟩
  refine ⟨T, fun m => ?_⟩
  by_contra hm
  refine hmax (Ideal.span (Set.range fun j : (insert m T : Finset α) => g j)) ⟨insert m T, rfl⟩ ?_
  rw [hT]
  refine lt_of_le_of_ne (Ideal.span_mono ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, rfl⟩
  · intro heq
    apply hm
    rw [hT] at hmax
    rw [heq]
    exact Ideal.subset_span ⟨⟨m, Finset.mem_insert_self m T⟩, rfl⟩

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  {F₁ : Subfield Ω}

noncomputable def coeffInr {ι : Type*} {a : ℕ} (G : MvPowerSeries (ι ⊕ Fin a) F₁) (m : Fin a →₀ ℕ) :
    MvPowerSeries ι F₁ :=
  fun ν => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (ν, m)) G

lemma coeff_substInl_eq_evalSeries_coeffInr {ι : Type*} [Fintype ι] {a : ℕ} (y : ι → Ω) (G : MvPowerSeries (ι ⊕ Fin a) F₁)
    (m : Fin a →₀ ℕ) : coeff m (substInl F₁ y G) = evalSeries y (coeffInr G m) := rfl

noncomputable def normalizedSeries {ι J : Type*} [Fintype J] {a : ℕ} (b : (Fin a →₀ ℕ) → J → MvPowerSeries ι F₁)
    (lam : J → F₁) : MvPowerSeries ((ι ⊕ J) ⊕ Fin a) F₁ :=
  fun p => ∑ j, coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).1
      (b (Finsupp.sumFinsuppEquivProdFinsupp p).2 j) *
    MvPolynomial.coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp p).1).2
      (MvPolynomial.C (lam j) + MvPolynomial.X j)

lemma coeff_substInl_normalizedSeries (hF : IsCoefficientField F₁) {ι J : Type*} [Fintype ι] [Fintype J] {a : ℕ}
    (y : ι → Ω) (hy : ∀ i, ‖y i‖ < 1) (w : J → Ω) (hw : ∀ j, ‖w j‖ < 1)
    (b : (Fin a →₀ ℕ) → J → MvPowerSeries ι F₁) (lam : J → F₁) (m : Fin a →₀ ℕ) :
    coeff m (substInl F₁ (Sum.elim y w) (normalizedSeries b lam)) = ∑ j, evalSeries y (b m j) * ((lam j : Ω) + w j) := by
  classical
  rw [coeff_substInl, ← (Finsupp.sumFinsuppEquivProdFinsupp (α := ι) (β := J) (γ := ℕ)).symm.tsum_eq]
  have hterm : ∀ x : (ι →₀ ℕ) × (J →₀ ℕ),
      ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.sumFinsuppEquivProdFinsupp.symm x, m))
        (normalizedSeries b lam) : F₁) : Ω) * monomialValue (Sum.elim y w) (Finsupp.sumFinsuppEquivProdFinsupp.symm x) =
      ∑ j, (((coeff x.1 (b m j) : F₁) : Ω) * monomialValue y x.1) *
        (((MvPolynomial.coeff x.2 (MvPolynomial.C (lam j) + MvPolynomial.X j) : F₁) : Ω) * monomialValue w x.2) := by
    intro x
    have hmono : monomialValue (Sum.elim y w) (Finsupp.sumFinsuppEquivProdFinsupp.symm x) =
        monomialValue y x.1 * monomialValue w x.2 := by
      simp [monomialValue, Fintype.prod_sum_type, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
        Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    unfold normalizedSeries
    rw [coeff_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hmono]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hB : ∀ j, Summable fun ξ : J →₀ ℕ =>
      ((MvPolynomial.coeff ξ (MvPolynomial.C (lam j) + MvPolynomial.X j) : F₁) : Ω) * monomialValue w ξ :=
    fun j => summable_mul_monomialValue_of_norm_le w hw _ (C := 1) (fun n => norm_coe_le_one hF _)
  have hP : ∀ j, Summable fun x : (ι →₀ ℕ) × (J →₀ ℕ) =>
      (((coeff x.1 (b m j) : F₁) : Ω) * monomialValue y x.1) *
        (((MvPolynomial.coeff x.2 (MvPolynomial.C (lam j) + MvPolynomial.X j) : F₁) : Ω) * monomialValue w x.2) :=
    fun j => summable_prod_mul_monomialValue y hy w hw (fun n => ((coeff n (b m j) : F₁) : Ω))
      (fun n => ((MvPolynomial.coeff n (MvPolynomial.C (lam j) + MvPolynomial.X j) : F₁) : Ω))
      (fun n => norm_coe_le_one hF _) (fun n => norm_coe_le_one hF _)
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun j _ => hP j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← (summable_coeff_mul_monomialValue hF y hy (b m j)).tsum_mul_tsum (hB j) (hP j), tsum_coeff_mul_monomialValue_eq_eval₂]
  simp [evalSeries]

lemma exists_smul_substInl_evalInlZero_ne_zero (hF : IsCoefficientField F₁) {ι : Type} [Fintype ι] {a : ℕ} (y : ι → Ω)
    (hy : ∀ i, ‖y i‖ < 1) (G : MvPowerSeries (ι ⊕ Fin a) F₁) (hG : substInl F₁ y G ≠ 0) :
    ∃ (μ : Ω) (κ : Type) (_ : Fintype κ) (y' : κ → Ω) (G' : MvPowerSeries (κ ⊕ Fin a) F₁),
      μ ≠ 0 ∧ (∀ i, ‖y' i‖ < 1) ∧ substInl F₁ y G = μ • substInl F₁ y' G' ∧ evalInlZero G' ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_mem_ideal_span_range (coeffInr G)
  have hrep : ∀ m, ∃ b : T → MvPowerSeries ι F₁, coeffInr G m = ∑ j, b j * coeffInr G j := by
    intro m
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hT m)
    exact ⟨c, by rw [← hc]; simp [smul_eq_mul]⟩
  choose b hb using hrep
  have hev : ∀ m, evalSeries y (coeffInr G m) = ∑ j, evalSeries y (b m j) * evalSeries y (coeffInr G j) := by
    intro m
    rw [hb m, evalSeries_sum hF y hy]
    simp_rw [evalSeries_mul hF y hy]
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hG
    ext m
    rw [coeff_substInl_eq_evalSeries_coeffInr, hev m, map_zero]
    subst hne
    simp
  obtain ⟨j₀, hj₀, hmax⟩ := T.exists_max_image (fun m => ‖evalSeries y (coeffInr G m)‖) hTne
  set μ := evalSeries y (coeffInr G j₀) with hμdef
  have hμ : μ ≠ 0 := by
    intro h0
    apply hG
    ext m
    rw [coeff_substInl_eq_evalSeries_coeffInr, hev m, map_zero]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have := hmax j.1 j.2
    rw [h0, norm_zero] at this
    rw [norm_le_zero_iff.mp this, mul_zero]
  set u : T → Ω := fun j => evalSeries y (coeffInr G j) / μ with hudef
  have hu : ∀ j, ‖u j‖ ≤ 1 := fun j => by
    simp only [u, norm_div]
    exact div_le_one_of_le₀ (hmax j.1 j.2) (norm_nonneg _)
  choose lam hlamF hlam using fun j => hF.2 (u j) (hu j)
  set w : T → Ω := fun j => u j - lam j with hwdef
  have hw : ∀ j, ‖w j‖ < 1 := fun j => hlam j
  have hy' : ∀ i, ‖Sum.elim y w i‖ < 1 := by
    rintro (i | j)
    · exact hy i
    · exact hw j
  have hc : ∀ m, coeff m (substInl F₁ (Sum.elim y w) (normalizedSeries b (fun j => ⟨lam j, hlamF j⟩))) =
      evalSeries y (coeffInr G m) / μ := by
    intro m
    rw [coeff_substInl_normalizedSeries hF y hy w hw b _ m, hev m, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [w, u]
    ring
  refine ⟨μ, ι ⊕ T, inferInstance, Sum.elim y w, normalizedSeries b (fun j => ⟨lam j, hlamF j⟩), hμ, hy', ?_, ?_⟩
  · ext m
    rw [MvPowerSeries.coeff_smul, hc, coeff_substInl_eq_evalSeries_coeffInr]
    field_simp
  · intro h0
    have hc1 : coeff j₀ (substInl F₁ (Sum.elim y w) (normalizedSeries b (fun j => ⟨lam j, hlamF j⟩))) = 1 := by
      rw [hc j₀]
      exact div_self hμ
    have := reducesTo_substInl_evalInlZero hF _ hy' (normalizedSeries b (fun j => ⟨lam j, hlamF j⟩)) j₀
    rw [h0, hc1, map_zero, coeff_zero, sub_zero, norm_one] at this
    exact lt_irrefl _ this

end

section

lemma norm_add_pow_sub_pow_lt_one {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] {x w : Ω}
    (hx : ‖x‖ ≤ 1) (hw : ‖w‖ < 1) (n : ℕ) : ‖(x + w) ^ n - x ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxw : ‖x + w‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hw.le)
    have h : (x + w) ^ (n + 1) - x ^ (n + 1) = (x + w) * ((x + w) ^ n - x ^ n) + w * x ^ n := by ring
    rw [h]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hxw) ih
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)) hw

lemma infinite_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : Infinite F₁ := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  haveI := Fintype.ofFinite F₁
  set q := Fintype.card F₁ with hqdef
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ q - (Polynomial.X + Polynomial.C 1) : Polynomial Ω) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]; exact_mod_cast (show q ≠ 0 by omega)
      · rw [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]; exact_mod_cast hq)
  have hθ' : θ ^ q = θ + 1 := by
    have := hθ.eq_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C] at this
    exact sub_eq_zero.mp this
  have hθn : ‖θ‖ ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : ‖θ + 1‖ ≤ ‖θ‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_one]; exact h.le))
    have h2 : ‖θ‖ < ‖θ‖ ^ q := by simpa using pow_lt_pow_right₀ h hq
    rw [← norm_pow, hθ'] at h2
    linarith
  obtain ⟨c, hcF, hc⟩ := hF.2 θ hθn
  have hcq : c ^ q = c := by
    have := FiniteField.pow_card (⟨c, hcF⟩ : F₁)
    have h2 := congrArg (fun x : F₁ => (x : Ω)) this
    simpa using h2
  have hc1 : ‖c‖ ≤ 1 := norm_coe_le_one hF ⟨c, hcF⟩
  have key : (1 : Ω) = ((c + (θ - c)) ^ q - c ^ q) + -(θ - c) := by
    rw [hcq, add_sub_cancel, hθ']
    ring
  have hlt : ‖(1 : Ω)‖ < 1 := by
    rw [key]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (norm_add_pow_sub_pow_lt_one hc1 hc q) (by rw [norm_neg]; exact hc))
  simp at hlt

noncomputable def aevalLastVar {K : Type*} [Field K] (a : ℕ) : MvPolynomial (Fin (a + 1)) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval fun k => if k = Fin.last a then Polynomial.X else 0

lemma coeff_aevalLastVar {K : Type*} [Field K] {a : ℕ} (p : MvPolynomial (Fin (a + 1)) K) (j : ℕ) :
    (aevalLastVar a p).coeff j = MvPolynomial.coeff (Finsupp.single (Fin.last a) j) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [MvPolynomial.coeff_monomial, aevalLastVar, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    by_cases hu : ∀ k, k ≠ Fin.last a → u k = 0
    · have hu' : u = Finsupp.single (Fin.last a) (u (Fin.last a)) := by
        ext k
        by_cases hk : k = Fin.last a
        · subst hk; simp
        · rw [hu k hk]; simp [Finsupp.single_apply, Ne.symm hk]
      rw [Fintype.prod_eq_single (Fin.last a) (fun k hk => by rw [hu k hk, pow_zero])]
      simp only [↓reduceIte, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = u (Fin.last a)
      · rw [if_pos hj, if_pos]
        rw [hj]
        exact hu'
      · rw [if_neg hj, if_neg]
        intro h
        apply hj
        rw [h]
        simp
    · push Not at hu
      obtain ⟨k, hk, huk⟩ := hu
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg hk, zero_pow huk]), mul_zero,
        Polynomial.coeff_zero, if_neg]
      intro h
      apply huk
      rw [h]
      simp [Finsupp.single_apply, Ne.symm hk]
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]

lemma aevalLastVar_prodLinearFormsPow {K : Type*} [Field K] {a : ℕ} (A : Matrix (Fin (a + 1)) (Fin (a + 1)) K)
    (d : Fin (a + 1) →₀ ℕ) :
    aevalLastVar a (prodLinearFormsPow A d) = Polynomial.C (∏ i, A i (Fin.last a) ^ d i) * Polynomial.X ^ d.degree := by
  classical
  have h : ∀ i, aevalLastVar a (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) =
      Polynomial.C (A i (Fin.last a)) * Polynomial.X := by
    intro i
    simp only [aevalLastVar, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq]
    rw [Fintype.sum_eq_single (Fin.last a)]
    · simp
    · intro j hj
      simp [hj]
  rw [prodLinearFormsPow, map_prod]
  simp_rw [map_pow, h, mul_pow, ← Polynomial.C_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, ← map_prod]

lemma coeff_single_last_prodLinearFormsPow {K : Type*} [Field K] {a : ℕ} (A : Matrix (Fin (a + 1)) (Fin (a + 1)) K)
    (d : Fin (a + 1) →₀ ℕ) (j : ℕ) :
    MvPolynomial.coeff (Finsupp.single (Fin.last a) j) (prodLinearFormsPow A d) =
      if j = d.degree then ∏ i, A i (Fin.last a) ^ d i else 0 := by
  rw [← coeff_aevalLastVar, aevalLastVar_prodLinearFormsPow, Polynomial.coeff_C_mul_X_pow]

noncomputable def linearChangeSeries {K : Type*} [Field K] {a : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (H : MvPowerSeries (Fin a) K) : MvPowerSeries (Fin a) K :=
  fun n => ∑ d ∈ degreeLE n.degree, coeff d H * MvPolynomial.coeff n (prodLinearFormsPow A d)

lemma exists_isRegularInLastVar_linearChangeSeries {K : Type u} [Field K] [Infinite K] {a : ℕ} (H : MvPowerSeries (Fin (a + 1)) K)
    (hH : H ≠ 0) : ∃ A : Matrix (Fin (a + 1)) (Fin (a + 1)) K, IsUnit A ∧ ∃ D, IsRegularInLastVar (linearChangeSeries A H) D := by
  classical
  have hex : ∃ D, ∃ m : Fin (a + 1) →₀ ℕ, m.degree = D ∧ coeff m H ≠ 0 := by
    by_contra h
    push Not at h
    apply hH
    ext m
    simpa using h _ m rfl
  set D₀ := Nat.find hex with hD₀
  obtain ⟨m₀, hm₀d, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ m : Fin (a + 1) →₀ ℕ, m.degree < D₀ → coeff m H = 0 := by
    intro m hm
    by_contra hne
    exact Nat.find_min hex hm ⟨m, rfl, hne⟩
  set S := (degreeLE D₀ : Finset (Fin (a + 1) →₀ ℕ)).filter (fun d => d.degree = D₀) with hS
  set P : MvPolynomial (Fin (a + 1)) K := ∑ d ∈ S, MvPolynomial.monomial d (coeff d H) with hPdef
  have hP : P ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.coeff m₀ P = coeff m₀ H := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      rw [if_pos]
      rw [hS, Finset.mem_filter, mem_degreeLE]
      exact ⟨le_of_eq hm₀d, hm₀d⟩
    rw [h0, MvPolynomial.coeff_zero_apply] at h1
    exact hm₀ h1.symm
  have hQ : P * MvPolynomial.X (Fin.last a) ≠ 0 := mul_ne_zero hP (MvPolynomial.X_ne_zero _)
  obtain ⟨v, hv⟩ : ∃ v : Fin (a + 1) → K, MvPolynomial.eval v (P * MvPolynomial.X (Fin.last a)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext (fun x => by simp [h x]))
  rw [map_mul, MvPolynomial.eval_X] at hv
  have hvP : MvPolynomial.eval v P ≠ 0 := left_ne_zero_of_mul hv
  have hvl : v (Fin.last a) ≠ 0 := right_ne_zero_of_mul hv
  set A : Matrix (Fin (a + 1)) (Fin (a + 1)) K :=
    Matrix.of fun i j => if j = Fin.last a then v i else if i = j then 1 else 0 with hAdef
  have hAl : ∀ i, A i (Fin.last a) = v i := fun i => by simp [A]
  refine ⟨A, ?_, D₀, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · rw [Fintype.prod_eq_single (Fin.last a)]
      · rw [hAl]; exact isUnit_iff_ne_zero.mpr hvl
      · intro i hi
        simp [A, hi]
    · intro i j hij
      have hij' : j < i := hij
      have hj : j ≠ Fin.last a := ne_of_lt (lt_of_lt_of_le hij' (Fin.le_last i))
      have hne : i ≠ j := ne_of_gt hij'
      simp [A, hj, hne]
  · have hcoef : ∀ j, coeff (Finsupp.single (Fin.last a) j) (linearChangeSeries A H) =
        ∑ d ∈ degreeLE j, coeff d H * (if j = d.degree then ∏ i, v i ^ d i else 0) := by
      intro j
      unfold linearChangeSeries
      rw [coeff_mk, Finsupp.degree_single]
      simp_rw [coeff_single_last_prodLinearFormsPow, hAl]
    have hevalP : MvPolynomial.eval v P =
        ∑ d ∈ degreeLE D₀, coeff d H * (if D₀ = d.degree then ∏ i, v i ^ d i else 0) := by
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      by_cases h : d.degree = D₀
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    constructor
    · rw [hcoef, ← hevalP]
      exact hvP
    · intro j hj
      rw [hcoef]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      split_ifs with h
      · rw [hmin d (by omega), zero_mul]
      · rw [mul_zero]

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
  {F₁ : Subfield Ω}

lemma evalInlZero_linearChangeInr {ι : Type*} {a : ℕ} (A : Matrix (Fin a) (Fin a) F₁) (G : MvPowerSeries (ι ⊕ Fin a) F₁) :
    evalInlZero (linearChangeInr A G) = linearChangeSeries A (evalInlZero G) := by
  refine MvPowerSeries.ext (fun n => ?_)
  unfold linearChangeSeries
  rw [coeff_mk]
  exact coeff_linearChangeInr A G 0 n

end

end SubstSeries.RegularInLastVariable

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.RegularInLastVariable in
theorem weierstrassPreparation_of_isCoefficientField {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [IsAlgClosed Ω] {F₁ : Subfield Ω} (hF : IsCoefficientField F₁) : WeierstrassPreparation F₁ := by
  intro a f hf hf0
  obtain ⟨c₀, g, ⟨k, y, G, hy, rfl⟩, rfl⟩ := hf
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    exact hf0 (zero_smul _ _)
  have hg : substInl F₁ y G ≠ 0 := by
    intro h
    apply hf0
    rw [substPoint_eq_substInl, h, smul_zero]
  obtain ⟨μ, κ, _, y', G', hμ, hy', heq, hred⟩ := exists_smul_substInl_evalInlZero_ne_zero hF y hy G hg
  have := infinite_of_isCoefficientField hF
  obtain ⟨A, hA, D, hreg⟩ := exists_isRegularInLastVar_linearChangeSeries (evalInlZero G') hred
  have hkey : (c₀ * μ)⁻¹ • linearSubst (A.map (↑)) (c₀ • substPoint F₁ y G) = substInl F₁ y' (linearChangeInr A G') := by
    rw [substPoint_eq_substInl, heq, map_smul, map_smul, linearSubst_substInl hF y' hy' A G', smul_smul, smul_smul,
      show (c₀ * μ)⁻¹ * c₀ * μ = 1 by field_simp, one_smul]
  refine ⟨(c₀ * μ)⁻¹, A, linearChangeSeries A (evalInlZero G'), D, inv_ne_zero (mul_ne_zero hc₀ hμ), hA, ?_, ?_, hreg⟩
  · rw [hkey]
    exact memIntegralSubstSeries_substInl y' hy' _
  · rw [hkey, ← evalInlZero_linearChangeInr]
    exact reducesTo_substInl_evalInlZero hF y' hy' _

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
