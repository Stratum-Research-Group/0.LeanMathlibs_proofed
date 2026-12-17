import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
def MonomialOverCube {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {ι : Type}
    [Fintype ι] (v : ι → K') (π : IdealSheaf k K) (π' : IdealSheaf k K') (R : Subalgebra k K) (R' : Subalgebra k K') : Prop :=
  (∀ f ∈ R', ∃ a ∈ Algebra.adjoin k (i '' (R : Set K) ∪ {x | x ∈ R' ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : ι → ℤ,
      x = i (n / n') * ∏ b, v b ^ l b}),
    ∃ b ∈ Algebra.adjoin k (i '' (R : Set K) ∪ {x | x ∈ R' ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : ι → ℤ,
      x = i (n / n') * ∏ b, v b ^ l b}), b⁻¹ ∈ R' ∧ f = a / b) ∧
  ∀ m ∈ monomials π' R', ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, ∃ l : ι → ℤ, IsUnitIn R' (m / (i (n / n') * ∏ b, v b ^ l b))

namespace RationalScaling
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

theorem exists_lift_of_coeffsMem {R₀ : Subalgebra k K} {P : MvPolynomial σ K} (hP : CoeffsMem R₀ P) :
    ∃ P₀ : MvPolynomial σ R₀, ∀ d, ((P₀.coeff d : R₀) : K) = P.coeff d := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, hP d⟩, fun d => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 h).symm

theorem embDomain_equivMapDomain (e : σ' ≃ σ) (d : σ' →₀ ℕ) : Finsupp.embDomain e.symm.toEmbedding (Finsupp.equivMapDomain e d) = d := by
  ext a
  have := Finsupp.embDomain_apply_self e.symm.toEmbedding (Finsupp.equivMapDomain e d) (e a)
  simpa using this

theorem of_coeff_eq_pow_degree_mul_ringHom {R₀ R₁ : Subalgebra k K} {R' : Subalgebra k K'} (h10 : R₁ ≤ R₀) (ρ : R₀ →+* K')
    (hρ : ∀ f (hf : f ∈ R₁), ρ ⟨f, h10 hf⟩ ∈ R') (e : σ' ≃ σ) {t : K'} (ht : t ∈ R') {F : MvPowerSeries σ K}
    {F' : MvPowerSeries σ' K'} (hF : IsRationalModulo (R₁ : Set K) 0 F)
    (hFF : ∀ d, ∃ h : coeff (Finsupp.equivMapDomain e d) F ∈ R₀, coeff d F' = t ^ Finsupp.degree d * ρ ⟨_, h⟩) :
    IsRationalModulo (R' : Set K') 0 F' := by
  classical
  obtain ⟨h, P, a1, a2, a3, a4⟩ := isRationalModulo_zero_iff.1 hF
  obtain ⟨h₀, hh⟩ := exists_lift_of_coeffsMem (R₀ := R₀) (P := h) fun d => h10 (a1 d)
  obtain ⟨P₀, hP⟩ := exists_lift_of_coeffsMem (R₀ := R₀) (P := P) fun d => h10 (a2 d)
  have hmem : ∀ d, coeff d F ∈ R₀ := fun d => by
    obtain ⟨h, -⟩ := hFF (Finsupp.equivMapDomain e.symm d)
    rwa [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at h
  let F₀ : MvPowerSeries σ R₀ := fun d => ⟨coeff d F, hmem d⟩
  have e0 : (h₀ : MvPowerSeries σ R₀) * F₀ = P₀ := by
    ext d
    have := congrArg (coeff d) a4
    rw [coeff_mul, MvPolynomial.coeff_coe] at this
    rw [coeff_mul, MvPolynomial.coeff_coe, hP, ← this]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [MvPolynomial.coeff_coe, hh]; rfl
  let Ψ : MvPowerSeries σ R₀ →+* MvPowerSeries σ' K' :=
    (rescale fun _ => t).comp ((rename e.symm.toEmbedding).toRingHom.comp (MvPowerSeries.map ρ))
  have hΨ : ∀ G d, coeff d (Ψ G) = t ^ Finsupp.degree d * ρ (coeff (Finsupp.equivMapDomain e d) G) := by
    intro G d
    show coeff d (rescale (fun _ => t) (rename e.symm.toEmbedding (MvPowerSeries.map ρ G))) = _
    rw [coeff_rescale]
    conv_lhs => rw [← embDomain_equivMapDomain e d, coeff_embDomain_rename, embDomain_equivMapDomain e d, coeff_map]
    congr 1
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  have hpoly : ∀ Q₀ : MvPolynomial σ R₀, (∀ d, ((Q₀.coeff d : R₀) : K) ∈ R₁) →
      ∃ Q' : MvPolynomial σ' K', CoeffsMem R' Q' ∧ (Q' : MvPowerSeries σ' K') = Ψ Q₀ := by
    intro Q₀ hQ
    have hc : ∀ d, (∑ x ∈ Q₀.support, MvPolynomial.monomial (Finsupp.equivMapDomain e.symm x)
        (t ^ Finsupp.degree (Finsupp.equivMapDomain e.symm x) * ρ (Q₀.coeff x))).coeff d =
        t ^ Finsupp.degree d * ρ (Q₀.coeff (Finsupp.equivMapDomain e d)) := by
      intro d
      have hd : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e d) = d := by
        rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (Finsupp.equivMapDomain e d)]
      · rw [MvPolynomial.coeff_monomial, if_pos hd, hd]
      · intro x _ hx
        rw [MvPolynomial.coeff_monomial, if_neg]
        rintro rfl
        exact hx (by rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl])
      · intro hx
        rw [MvPolynomial.notMem_support_iff.1 hx]; simp
    refine ⟨∑ x ∈ Q₀.support, MvPolynomial.monomial (Finsupp.equivMapDomain e.symm x)
        (t ^ Finsupp.degree (Finsupp.equivMapDomain e.symm x) * ρ (Q₀.coeff x)), fun d => ?_,
      MvPowerSeries.ext fun d => ?_⟩
    · rw [hc]; exact mul_mem (pow_mem ht _) (hρ _ (hQ _))
    · rw [MvPolynomial.coeff_coe, hc, hΨ, MvPolynomial.coeff_coe]
  obtain ⟨h', b1, b2⟩ := hpoly h₀ fun d => by rw [hh]; exact a1 d
  obtain ⟨P', c1, c2⟩ := hpoly P₀ fun d => by rw [hP]; exact a2 d
  have hF' : F' = Ψ F₀ := MvPowerSeries.ext fun d => by
    obtain ⟨h, e⟩ := hFF d
    rw [e, hΨ]; rfl
  refine isRationalModulo_zero_iff.2 ⟨h', P', b1, c1, ?_, by rw [b2, c2, hF', ← map_mul, e0]⟩
  have h1 : h₀.coeff 0 = 1 := Subtype.ext ((hh 0).trans a3)
  rw [← MvPolynomial.coeff_coe, b2, hΨ, Finsupp.equivMapDomain_zero, MvPolynomial.coeff_coe, h1]; simp

theorem of_coeff_eq_pow_degree_mul_algHom (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hi : ∀ f ∈ R, i f ∈ R') (e : σ' ≃ σ) {t : K'}
    (ht : t ∈ R') {F : MvPowerSeries σ K} {F' : MvPowerSeries σ' K'} (hF : IsRationalModulo (R : Set K) 0 F)
    (hFF : ∀ d, coeff d F' = t ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) F)) :
    IsRationalModulo (R' : Set K') 0 F' :=
  of_coeff_eq_pow_degree_mul_ringHom (R₀ := ⊤) le_top (i.toRingHom.comp (⊤ : Subalgebra k K).val.toRingHom) hi e ht hF fun d => ⟨trivial, hFF d⟩

theorem ScalesRational.zpow {R : Subalgebra k K} (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {a : K} (ha : ScalesRational R τ a) (n : ℤ) : ScalesRational R τ (a ^ n) := by
  have hn : ∀ m : ℕ, ScalesRational R τ (a ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact ScalesRational.one τ
    | succ m ih => rw [pow_succ]; exact ih.mul τ ha
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact hn m
  · rw [zpow_neg, zpow_natCast]; exact (hn m).inv τ hτ

theorem ScalesRational.prod_zpow {R : Subalgebra k K} (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {ι : Type} [Fintype ι] {v : ι → K}
    (hv : ∀ b, ScalesRational R τ (v b)) (l : ι → ℤ) : ScalesRational R τ (∏ b, v b ^ l b) :=
  Finset.prod_induction _ (ScalesRational R τ) (fun _ _ ha hb => ha.mul τ hb) (ScalesRational.one τ) fun b _ => (hv b).zpow τ hτ _

theorem isRationalAt_of_isTaylorMap {R : Subalgebra k K} {π : IdealSheaf k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} (τ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d)) (hτ : LogCharts.IsTaylorMap (k := k) e y W 1 τ)
    (h : IsPGenerating R ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W))
    (hm : ∀ m ∈ monomials π R, ∃ a, IsUnitIn R (m / LogCharts.laurentMonomial e a)) : IsRationalAt π R τ := by
  have he : ∀ a, ScalesRational R τ (LogCharts.laurentMonomial e a) := fun a => by
    have : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by simp [LogCharts.laurentMonomial]
    rw [this]
    refine ScalesRational.prod_zpow τ hτ.1 (fun i => ⟨(e i).ne_zero, ?_⟩) a
    rw [hτ.2.1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (e i).ne_zero, map_one, one_mul, one_mul]
    exact add one (x_isRationalModulo _)
  refine ⟨IsPGenerating.of_subset_powExpCharClosure h (fun x hx => hx.1) fun x hx => mem_powExpCharClosure_of_mem (Set.mem_setOf.2 (And.intro (h.2.1 hx) ?_)),
    fun m hmm => ?_⟩
  · have hxR := h.2.1 hx
    rcases hx with (⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact (he a).isRationalModulo_of_mem hxR
    · rw [hτ.2.2.1, map_one, one_mul]; exact add (c_of_mem hxR) (x_isRationalModulo _)
    · rw [hτ.2.2.2, map_one, one_mul]; exact add (c_of_mem hxR) (x_isRationalModulo _)
  · obtain ⟨a, ha⟩ := hm m hmm
    exact ⟨_, ha, (he a).2⟩

theorem isRationalAt_of_monomialOverCube (i : K →ₐ[k] K') {ι : Type} [Fintype ι] {v : ι → K'} {π : IdealSheaf k K} {π' : IdealSheaf k K'}
    {R : Subalgebra k K} {R' : Subalgebra k K'} (hi : ∀ f ∈ R, i f ∈ R') {τ : K → MvPowerSeries σ K} (τ' : PowerSeriesHom k K' σ')
    (hτ' : IsConstantCoeffSection τ') (e : σ' ≃ σ) {t : K'} (ht : t ∈ R')
    (hτ : ∀ f d, coeff d (τ' (i f)) = t ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ f)))
    (hv : ∀ b, ScalesRational R' τ' (v b)) (h : IsRationalAt π R τ) (hM : MonomialOverCube i v π π' R R') : IsRationalAt π' R' τ' := by
  have hp : 1 < ringExpChar K' := by
    rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', ← Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact h.1.1
  have h1 : ∀ x ∈ R, i x ∈ powExpCharClosure R' {f | f ∈ R' ∧ IsRationalModulo (R' : Set K') 0 (τ' f)} := fun x hx =>
    map_mem_powExpCharClosure i hi (fun z (hz : z ∈ {f : K | f ∈ R ∧ IsRationalModulo R 0 (τ f)}) => mem_powExpCharClosure_of_mem (Set.mem_setOf.2 (And.intro (hi z hz.1) (of_coeff_eq_pow_degree_mul_algHom i hi e ht hz.2 (hτ z)))))
      (h.1.2.2 x hx)
  have hu : ∀ {a}, IsUnitIn R a → IsUnitIn R' (i a) := fun ha =>
    ⟨hi _ ha.1, (map_ne_zero i).2 ha.2.1, by rw [← map_inv₀]; exact hi _ ha.2.2⟩
  have h2 : ∀ n ∈ monomials π R, ∃ a, IsUnitIn R (n / a) ∧ ScalesRational R' τ' (i a) := fun n hn => by
    obtain ⟨a, ha, ha'⟩ := h.2 n hn
    refine ⟨a, ha, (map_ne_zero i).2 (scalesRational_of_isUnitIn_div ha ha').1, of_coeff_eq_pow_degree_mul_algHom i hi e ht ha' fun d => ?_⟩
    rw [coeff_C_mul, coeff_C_mul, hτ, map_mul, map_inv₀]; ring
  have key : ∀ n ∈ monomials π R, ∀ n' ∈ monomials π R, ∀ l : ι → ℤ, ∃ u m', IsUnitIn R u ∧ ScalesRational R' τ' m' ∧
      i (n / n') * ∏ b, v b ^ l b = i u * m' := by
    intro n hn n' hn' l
    obtain ⟨a, ha, sa⟩ := h2 n hn
    obtain ⟨b, hb, sb⟩ := h2 n' hn'
    refine ⟨n / a * (n' / b)⁻¹, i a / i b * ∏ b, v b ^ l b, isUnitIn_mul ha (isUnitIn_inv hb),
      (sa.div τ' hτ' sb).mul τ' (ScalesRational.prod_zpow τ' hτ' hv l), ?_⟩
    have := sa.1; have := sb.1; have := (map_ne_zero i).2 hn'.2.1
    simp only [map_mul, map_div₀, map_inv₀]; field_simp
  refine ⟨isPGenerating_of_adjoin_generators hp (fun c => Or.inl ⟨_, R.algebraMap_mem c, i.commutes c⟩) ?_ hM.1, fun m hm => ?_⟩
  · rintro x (⟨x, hx, rfl⟩ | ⟨hxR, n, hn, n', hn', l, rfl⟩)
    · exact h1 x hx
    · obtain ⟨u, m', hu', hs, e'⟩ := key n hn n' hn' l
      rw [e'] at hxR ⊢
      have hm' : m' ∈ R' := by
        have := mul_mem (hu hu').2.2 hxR
        rwa [← mul_assoc, inv_mul_cancel₀ (hu hu').2.1, one_mul] at this
      exact mul_mem (h1 _ hu'.1) (mem_powExpCharClosure_of_mem (Set.mem_setOf.2 (And.intro hm' (hs.isRationalModulo_of_mem hm'))))
  · obtain ⟨n, hn, n', hn', l, hx⟩ := hM.2 m hm
    obtain ⟨u, m', hu', hs, e'⟩ := key n hn n' hn' l
    refine ⟨m', ?_, hs.2⟩
    rw [e'] at hx
    have e2 : m / m' = m / (i u * m') * i u := by
      have := hs.1; have := (hu hu').2.1; field_simp
    rw [e2]; exact isUnitIn_mul hx (hu hu')
end RationalScaling
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
