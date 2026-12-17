import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.Slicing.SliceQuotientHenselization

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Cardinal

section GenA

theorem algebraicIndependent_option_elim_of_mem_ker {k A L : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] [CommRing L]
    [Algebra k L] (φ : A →ₐ[k] L) {q : A} (hq0 : q ≠ 0) (hq : φ q = 0) {ι : Type*} (x : ι → A)
    (hx : AlgebraicIndependent k (φ ∘ x)) : AlgebraicIndependent k (fun o : Option ι => o.elim q x) := by
  classical
  have hx' : AlgebraicIndependent k x := hx.of_comp φ
  rw [AlgebraicIndependent.option_iff]
  refine ⟨hx', ?_⟩
  set S := Algebra.adjoin k (Set.range x)

  have hinj : ∀ s : S, φ s = 0 → s = 0 := by
    intro s hs
    have hs' : (s : A) ∈ (MvPolynomial.aeval (R := k) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval k x]; exact s.2
    obtain ⟨p, hp⟩ := hs'
    have h1 : MvPolynomial.aeval (φ ∘ x) p = 0 := by
      have e : MvPolynomial.aeval (φ ∘ x) p = φ (MvPolynomial.aeval x p) :=
        (MvPolynomial.comp_aeval_apply (f := x) φ p).symm
      rw [e]
      have hp' : MvPolynomial.aeval x p = (s : A) := hp
      rw [hp']; exact hs
    have h2 : p = 0 := (algebraicIndependent_iff.1 hx) p h1
    apply Subtype.ext
    rw [← hp, h2, map_zero]; rfl
  intro halg
  obtain ⟨f, hf0, hfq⟩ := halg
  obtain ⟨g, hfg, hgX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  simp only [map_zero, sub_zero] at hfg hgX
  have hgq : Polynomial.aeval q g = 0 := by
    rw [hfg, map_mul, map_pow, Polynomial.aeval_X] at hfq
    exact (mul_eq_zero.1 hfq).resolve_left (pow_ne_zero _ hq0)
  have h0 : φ (g.coeff 0 : A) = 0 := by
    have := congrArg (φ : A →+* L) hgq
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this
    have e : (φ : A →+* L) q = 0 := hq
    rw [e, Polynomial.eval₂_at_zero] at this
    exact this
  have hc : g.coeff 0 = 0 := hinj _ h0
  exact hgX (Polynomial.X_dvd_iff.2 hc)

end GenA

section Inst

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem laurentMonomial_pow {ι : Type*} [Fintype ι] (z : ι → E) (c : ι → ℤ) (N : ℕ) : laurentMonomial z c ^ N = laurentMonomial z (N • c) := by
  unfold laurentMonomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← zpow_natCast, ← zpow_mul, Pi.smul_apply, nsmul_eq_mul, mul_comm]

theorem exists_A_ne_zero_sliceMapExtendByZero_eq_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∃ q : D.A, (q : E) ≠ 0 ∧ P.sliceMapExtendByZero jH q = 0 := by
  have hN : 0 < P.gradingExponent := hP.2.2.1.1
  have hzK : laurentMonomial (scaledBoundary P.chart P.boundaryScale) (P.gradingExponent • P.sliceExponent) ∈ D.K := (hP.2.2.1.2.2.2.2.1 _).2 (hP.2.2.1.2.1 P.sliceExponent)
  have hk1 : P.sliceCoefficient ∈ D.K := hP.2.2.2.2.2.1
  have hutK : P.sliceElement ^ P.gradingExponent ∈ D.K := by
    unfold SliceChoices.sliceElement
    rw [mul_pow, laurentMonomial_pow]
    exact mul_mem (pow_mem hk1 _) hzK
  have hutO : P.sliceElement ^ P.gradingExponent ∈ chartIntersectBase P.chart := ⟨pow_mem (ut_mem_R P hP) _, hutK⟩
  obtain ⟨f, g, hg0, hfg, -⟩ := hP.2.1.2.2.2.2.2.2.2 _ hutO
  have hf : (f : E) = g * P.sliceElement ^ P.gradingExponent := by rw [hfg, mul_div_cancel₀ _ hg0]
  refine ⟨f, ?_, ?_⟩
  · rw [hf]; exact mul_ne_zero hg0 (pow_ne_zero _ (ut_ne_zero P hP))
  · rw [hf, sliceMapExtendByZero_mul P jH (mem_R_of_mem_A P hP g.2) (pow_mem (ut_mem_R P hP) _), sliceMapExtendByZero_pow P jH (ut_mem_R P hP),
      sliceMapExtendByZero_ut_eq_zero P jH hj hP, zero_pow hN.ne', mul_zero]

theorem exists_eq_div_sliceMapExtendByZero_of_mem_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {x : EH} (hx : x ∈ P.sliceBaseRing jH) :
    ∃ f g : D.A, P.sliceMapExtendByZero jH g ≠ 0 ∧ x = P.sliceMapExtendByZero jH f / P.sliceMapExtendByZero jH g := by
  obtain ⟨a, ha, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hx
  obtain ⟨f, g, hg0, hfg, w, hw, b, hgw⟩ := hP.2.1.2.2.2.2.2.2.2 (a : E) ha
  have hgR : (g : E) ∈ P.chart.R := mem_R_of_mem_A P hP g.2
  have hxp : ∀ j, P.sliceMapExtendByZero jH ((P.chart.monomialParam j : P.chart.R) : E) ≠ 0 := fun j h0 => zb_ne_zero P jH hP hj (.inl j) (by
    show P.sliceMapExtendByZero jH (P.boundaryScale (.inl j) * ((P.chart.monomialParam j : P.chart.R) : E)) = 0
    rw [sliceMapExtendByZero_mul P jH (hP.2.2.2.1.1 _) (P.chart.monomialParam j).2, h0, mul_zero])
  have hxm : P.chart.monomial b ∈ P.chart.R := prod_mem fun j _ => pow_mem (P.chart.monomialParam j).2 _
  have hjg : P.sliceMapExtendByZero jH (g : E) ≠ 0 := by
    rw [hgw, sliceMapExtendByZero_mul P jH w.2 hxm, sliceMapExtendByZero_coe]
    refine mul_ne_zero (hw.map jH).ne_zero ?_
    unfold RationalChart.monomial
    rw [sliceMapExtendByZero_prod P jH _ _ (fun j _ => pow_mem (P.chart.monomialParam j).2 _)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [sliceMapExtendByZero_pow P jH (P.chart.monomialParam j).2]; exact pow_ne_zero _ (hxp j)
  refine ⟨f, g, hjg, ?_⟩
  rw [eq_div_iff hjg, ← sliceMapExtendByZero_coe, ← sliceMapExtendByZero_mul P jH a.2 hgR, hfg, div_mul_cancel₀ _ hg0]

theorem sliceMapExtendByZero_coe_A_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (a : D.A) : P.sliceMapExtendByZero jH a ∈ P.sliceField jH :=
  sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase P jH (mem_chartIntersectBase_of_mem_A P hP a.2)

theorem trdeg_sliceField_le {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    Algebra.trdeg k (P.sliceField jH) ≤ ((n - 1 : ℕ) : Cardinal) := by
  classical
  let sK : Set (P.sliceField jH) := {x | ∃ a : D.A, (x : EH) = P.sliceMapExtendByZero jH a}
  have hsK : ∀ a : D.A, (⟨P.sliceMapExtendByZero jH a, sliceMapExtendByZero_coe_A_mem_sliceField P jH hP a⟩ : P.sliceField jH) ∈ Algebra.adjoin k sK :=
    fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k sK) (P.sliceField jH) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH x.2
    obtain ⟨f1, g1, hg1, rfl⟩ := exists_eq_div_sliceMapExtendByZero_of_mem_sliceBaseRing P jH hP hj ha
    obtain ⟨f2, g2, hg2, rfl⟩ := exists_eq_div_sliceMapExtendByZero_of_mem_sliceBaseRing P jH hP hj hb
    have hf2 : P.sliceMapExtendByZero jH f2 ≠ 0 := fun h => hb0 (by rw [h, zero_div])
    let den : Algebra.adjoin k sK := ⟨_, mul_mem (hsK g1) (hsK f2)⟩
    let num : Algebra.adjoin k sK := ⟨_, mul_mem (hsK f1) (hsK g2)⟩
    have hden : den ≠ 0 := fun h => by
      have := congrArg (fun z : Algebra.adjoin k sK => ((z : P.sliceField jH) : EH)) h
      simp only [den] at this
      exact mul_ne_zero hg1 hf2 (by simpa using this)
    refine ⟨Polynomial.C den * Polynomial.X - Polynomial.C num, fun h => hden ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h
      simpa using this
    · apply Subtype.ext
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, den, num]
      show P.sliceMapExtendByZero jH g1 * P.sliceMapExtendByZero jH f2 * (x : EH) - P.sliceMapExtendByZero jH f1 * P.sliceMapExtendByZero jH g2 = 0
      rw [hx]
      field_simp
      ring
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := k) sK
  rw [← htb.cardinalMk_eq_trdeg]
  have hpick : ∀ i : t, ∃ a : D.A, ((i : P.sliceField jH) : EH) = P.sliceMapExtendByZero jH a := fun i => hts i.2
  choose x hx using hpick
  have hAR : D.A ≤ P.chart.R := fun a ha => mem_R_of_mem_A P hP ha
  let φ : D.A →ₐ[k] EH := jH.comp (Subalgebra.inclusion hAR)
  have hφ : φ ∘ x = (P.sliceField jH).val ∘ ((↑) : t → P.sliceField jH) := by
    funext i
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [hx i, sliceMapExtendByZero_apply_of_mem_R P jH (hAR (x i).2)]
    rfl
  have hind : AlgebraicIndependent k (φ ∘ x) := by
    rw [hφ]; exact htb.1.map' (P.sliceField jH).val.injective
  obtain ⟨q, hq0, hq⟩ := exists_A_ne_zero_sliceMapExtendByZero_eq_zero P jH hP hj
  have hqφ : φ q = 0 := by
    rw [← hq, sliceMapExtendByZero_apply_of_mem_R P jH (hAR q.2)]; rfl
  have hopt := algebraicIndependent_option_elim_of_mem_ker φ (fun h => hq0 (by rw [h]; rfl)) hqφ x hind
  have h1 : #(Option t) ≤ Algebra.trdeg k D.A := hopt.cardinalMk_le_trdeg
  have hAK : D.A ≤ D.K.toSubalgebra := fun a ha => hP.1.satisfiesConditionsWithoutDensity.A_subset_K ha
  have h2 : Algebra.trdeg k D.A ≤ Algebra.trdeg k D.K :=
    trdeg_le_of_injective (Subalgebra.inclusion hAK) (Subalgebra.inclusion_injective hAK)
  rw [hP.1.satisfiesConditionsWithoutDensity.trdeg_eq, Cardinal.mk_option] at *
  have h3 : #t + 1 ≤ (n : Cardinal) := h1.trans h2
  have hfin : #t < ℵ₀ := ((le_self_add).trans h3).trans_lt (Cardinal.natCast_lt_aleph0 (n := n))
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hm] at h3 ⊢
  have h4 : m + 1 ≤ n := by exact_mod_cast h3
  exact_mod_cast (by omega : m ≤ n - 1)

theorem trdeg_sliceAmbient_ge {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ((n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k EH := by
  classical
  have hC := hP.1.isOfRationalType.1
  obtain ⟨hκR, hHL, hy, hspan, hUP⟩ := hC.isHenselizationAtOrigin
  let p0v : ChartVars P.chart := .inr (.inr P.sliceCoordinate)
  let W := {v : ChartVars P.chart // v ≠ p0v}
  let B := MvPowerSeries W P.chart.κ
  letI : HenselianLocalRing B := Curves.Local.Derivations.mvPowerSeries_henselian W P.chart.κ
  have hX : ∀ w : W, (MvPowerSeries.X w : B) ∈ maximalIdeal B := by
    intro w
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := MvPowerSeries.isUnit_constantCoeff _ hu
    rw [MvPowerSeries.constantCoeff_X] at this
    exact not_isUnit_zero this
  let b : ChartVars P.chart → B := fun v => if h : v = p0v then 0 else MvPowerSeries.X ⟨v, h⟩
  have hb : ∀ v, b v ∈ maximalIdeal B := fun v => by
    simp only [b]; split_ifs
    · exact Ideal.zero_mem _
    · exact hX _
  obtain ⟨ψ, ⟨hψκ, hψv⟩, -⟩ := hUP B b hb
  have hψk : ∀ c : k, ψ (algebraMap k P.chart.R c) = algebraMap k B c := fun c => by
    have := hψκ ⟨algebraMap k E c, P.chart.κ.algebraMap_mem c⟩ (P.chart.R.algebraMap_mem c)
    convert this using 1
    · rfl
    · exact IsScalarTower.algebraMap_apply k P.chart.κ B c
  let ψk : P.chart.R →ₐ[k] B := { ψ with commutes' := hψk }
  let ttR : Fin P.chart.d → P.chart.R := fun j => ⟨P.chart.transcendenceBasis j, hκR _ (hC.transcendenceBasis_mem j)⟩
  let zR : W ⊕ Fin P.chart.d → P.chart.R := Sum.elim (fun w => P.chart.vars w.1) ttR
  let ttκ : Fin P.chart.d → P.chart.κ := fun j => ⟨P.chart.transcendenceBasis j, hC.transcendenceBasis_mem j⟩
  have hψz : ψk ∘ zR = Sum.elim (fun w => (MvPowerSeries.X w : B)) (algebraMap P.chart.κ B ∘ ttκ) := by
    funext v
    rcases v with w | j
    · show ψ (P.chart.vars w.1) = _
      rw [hψv]; simp [b, w.2]
    · show ψ ⟨P.chart.transcendenceBasis j, _⟩ = _
      exact hψκ (ttκ j) _
  have httκ : AlgebraicIndependent k ttκ := AlgebraicIndependent.of_comp P.chart.κ.val hC.transcendenceBasis_algebraicIndependent
  have hMp : AlgebraicIndependent k (Sum.elim (fun w => (MvPolynomial.X w : MvPolynomial W P.chart.κ))
      (algebraMap P.chart.κ (MvPolynomial W P.chart.κ) ∘ ttκ)) :=
    AlgebraicIndependent.sumElim_comp httκ (MvPolynomial.algebraicIndependent_X W P.chart.κ)
  let cf : MvPolynomial W P.chart.κ →ₐ[k] B :=
    (MvPolynomial.coeToMvPowerSeries.algHom P.chart.κ).restrictScalars k
  have hcf : Function.Injective cf := fun p q h => by
    have h' : (p : MvPowerSeries W P.chart.κ) = q := h
    exact MvPolynomial.coe_inj.1 h'
  have hB : AlgebraicIndependent k (Sum.elim (fun w => (MvPowerSeries.X w : B)) (algebraMap P.chart.κ B ∘ ttκ)) := by
    have := hMp.map' hcf
    convert this using 1
    funext v
    rcases v with w | j
    · simp [cf]
    · simp [cf]; rfl
  have hyind : AlgebraicIndependent k (jH ∘ zR) := by
    rw [algebraicIndependent_iff]
    intro p hp
    have h1 : jH (MvPolynomial.aeval zR p) = 0 := by
      rw [MvPolynomial.comp_aeval_apply (f := zR) jH p]; exact hp
    obtain ⟨w, hwR, hw⟩ := (hj.2.1 _).1 h1
    obtain ⟨w', -, hut⟩ := exists_isUnit_ut_eq_mul_u P hP
    have h2 : ψk (MvPolynomial.aeval zR p) = 0 := by
      have e : MvPolynomial.aeval zR p = ⟨P.sliceElement, ut_mem_R P hP⟩ * ⟨w, hwR⟩ := Subtype.ext hw
      rw [e, hut]
      show ψ (w' * P.chart.u P.sliceCoordinate * ⟨w, hwR⟩) = 0
      rw [map_mul, map_mul]
      have : ψ (P.chart.u P.sliceCoordinate) = 0 := by
        show ψ (P.chart.vars p0v) = 0
        rw [hψv]; simp [b]
      rw [this, mul_zero, zero_mul]
    rw [MvPolynomial.comp_aeval_apply (f := zR) ψk p] at h2
    have h3 : MvPolynomial.aeval (Sum.elim (fun w => (MvPowerSeries.X w : B)) (algebraMap P.chart.κ B ∘ ttκ)) p = 0 := by
      rw [← hψz]; exact h2
    exact (algebraicIndependent_iff.1 hB) p h3
  have hc := hyind.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_id'] at hc
  refine le_trans ?_ hc
  have hn : n = P.chart.r + D.numBoundary + P.chart.c + P.chart.d := by
    have h := hP.1.satisfiesConditionsWithoutDensity.trdeg_eq
    rw [hC.trdeg_eq] at h
    exact_mod_cast h.symm
  have hcW : Fintype.card W = P.chart.r + D.numBoundary + P.chart.c - 1 := by
    simp [W, Fintype.card_subtype_compl, ChartVars]
    omega
  have hc1 : 1 ≤ P.chart.c := Nat.one_le_iff_ne_zero.2 (fun h => by have := P.sliceCoordinate.2; omega)
  rw [Fintype.card_sum, hcW, Fintype.card_fin]
  exact_mod_cast (by omega : n - 1 ≤ P.chart.r + D.numBoundary + P.chart.c - 1 + P.chart.d)

theorem trdeg_sliceField_eq {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    Algebra.trdeg k (P.sliceField jH) = ((n - 1 : ℕ) : Cardinal) := by
  haveI : Algebra.IsAlgebraic (P.sliceField jH) EH := hj.2.2
  have h0 : Algebra.trdeg (P.sliceField jH) EH = 0 := trdeg_eq_zero
  have hadd := trdeg_add_eq (R := k) (S := P.sliceField jH) (A := EH)
  rw [h0, add_zero] at hadd
  exact le_antisymm (trdeg_sliceField_le P jH hP hj) (hadd ▸ trdeg_sliceAmbient_ge P jH hP hj)

end Inst

end Foliation.AllRanks.Local.Slicing
