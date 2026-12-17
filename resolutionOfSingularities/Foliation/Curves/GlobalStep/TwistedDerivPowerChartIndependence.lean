import Foliation.Curves.GlobalStep.TwistedDerivPowerComparison

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem exists_unit_ratio_of_spanIn_eq {R : Subalgebra k K} {T T' : K} (hT : T ≠ 0) (h : spanIn R {T'} = spanIn R {T}) :
    ∃ v ∈ R, ∃ w ∈ R, T' = v * T ∧ T = w * T' ∧ v * w = 1 := by
  have h1 : T' ∈ spanIn R {T} := h ▸ Submodule.subset_span rfl
  have h2 : T ∈ spanIn R {T'} := h ▸ Submodule.subset_span rfl
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 h2
  rw [Subalgebra.smul_def, smul_eq_mul] at hv hw
  refine ⟨v, v.2, w, w.2, hv.symm, hw.symm, ?_⟩
  have : T = w * v * T := by rw [mul_assoc, hv, hw]
  have := mul_right_cancel₀ hT (this.symm.trans (one_mul T).symm)
  rw [mul_comm]; exact this

theorem twistedDerivativePowSet_mem_icl_of_two_l1Charts (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {Iτ : IdealSheaf k K} (hIτ : IsCosupportedInNonGoodLocus D X V Iτ)
    {LY : Type u} [Field LY] [Algebra K LY] [Algebra k LY] [IsScalarTower k K LY]
    (chY : KummerChart D X W V LY) (iY : Fin chY.r) (hIY : ∀ R ∈ spec chY.A, Iτ R = spanIn R {chY.T iY})
    {LX : Type u} [Field LX] [Algebra K LX] [Algebra k LX] [IsScalarTower k K LX]
    (chX : KummerChart D X W V LX) (iX : Fin chX.r) (hIX : ∀ R ∈ spec chX.A, Iτ R = spanIn R {chX.T iX})
    (hm : chX.m = chY.m) {R : Subalgebra k K} (hRY : R ∈ spec chY.A)
    (hRX : R ∈ spec chX.A) {a : IdealSheaf k K} {rY rX : ℕ} (fY : Fin rY → K) (fX : Fin rX → K)
    (hfY : IsGeneratedOn chY.A a (Set.range fY)) (hfX : IsGeneratedOn chX.A a (Set.range fX)) :
    scaledIteratePowerSet D chX.l chX.G (chX.T iX) chX.m fX ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (scaledIteratePowerSet D chY.l chY.G (chY.T iY) chY.m fY)) := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hRV : R ∈ V := chY.spec_subset hRY
  have hRW : R ∈ W := hV.1.1 hRV
  have hGY := kummerChart_localEquation_ne_zero chY
  have hGX := kummerChart_localEquation_ne_zero chX
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩

  have hXR : IsDeltaLocalEquation D X W chY.m R chX.G := hm ▸ chX.isDeltaLocalEquation R hRX
  obtain ⟨hu1, hu2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW chY.m_pos hRW hXR (chY.isDeltaLocalEquation R hRY)
  set u := chX.G / chY.G with hu
  have hu0 : u ≠ 0 := div_ne_zero hGX hGY
  have huinv : u⁻¹ = chY.G / chX.G := by rw [hu, inv_div]

  set TY := chY.T iY with hTY
  set TX := chX.T iX with hTX
  have hTY0 : TY ≠ 0 := chY.T_ne_zero iY
  have hTX0 : TX ≠ 0 := chX.T_ne_zero iX
  obtain ⟨v, hvR, w, hwR, hvT, hwT, hvw⟩ := exists_unit_ratio_of_spanIn_eq (R := R) hTY0 (by rw [← hIX R hRX, hIY R hRY])
  have hTYR : TY ∈ R := by
    have : TY ∈ Iτ R := by rw [hIY R hRY]; exact Submodule.subset_span rfl
    exact ((ChartProperties.idealSheafAxioms k).at_pt hVV hIτ.1 hRV).1 this

  obtain ⟨c, hc, hcl⟩ := isLocalGeneratorAt_ratio_mem hW hRW (fun R₀ h1 h2 => chX.isGeneratorAt R hRX R₀ h1 h2)
    (fun R₀ h1 h2 => chY.isGeneratorAt R hRY R₀ h1 h2)

  have hcoef : ∀ i, ∃ cf : Fin rY → R, ∑ i', cf i' • fY i' = fX i := by
    intro i
    have h1 : fX i ∈ a R := by
      rw [hfX.2 R hRX]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [hfY.2 R hRY] at h1
    exact (Submodule.mem_span_range_iff_exists_fun R).1 h1
  choose cf hcf using hcoef
  let T0 : Set K := {u, u⁻¹, c, v, w, TY} ∪ Set.range (fun p : Fin rX × Fin rY => (cf p.1 p.2 : K))
  have hT0 : T0.Finite := (Set.toFinite _).union (Set.finite_range _)
  have hT0R : T0 ⊆ R := by
    rintro y (hy | ⟨p, rfl⟩)
    · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu1
      · rw [huinv]; exact hu2
      · exact hc
      · exact hvR
      · exact hwR
      · exact hTYR
    · exact (cf p.1 p.2).2
  obtain ⟨s, hs, hsU, hsT⟩ := hb.spread hRY hT0 hT0R
  obtain ⟨hAch, hAspec⟩ := hb.away_chart chY.isChart hs hsU.2.1
  set A := away chY.A s with hA
  have hRA : R ∈ spec A := by rw [hAspec]; exact ⟨hRY, hsU⟩
  have hAsub : spec A ⊆ spec chY.A := by rw [hAspec]; exact fun R' h => h.1
  have hAR : A ≤ R := chart_le_of_mem_spec hRA
  have huA : u ∈ A := hsT (Or.inl (Or.inl rfl))
  have huA' : u⁻¹ ∈ A := hsT (Or.inl (Or.inr (Or.inl rfl)))
  have hcA : c ∈ A := hsT (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hvA : v ∈ A := hsT (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hwA : w ∈ A := hsT (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hTYA : TY ∈ A := hsT (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hTXA : TX ∈ A := by rw [hvT]; exact A.mul_mem hvA hTYA
  have hcfA : ∀ i i', (cf i i' : K) ∈ A := fun i i' => hsT (Or.inr ⟨(i, i'), rfl⟩)
  have hchYA : chY.A ≤ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hIYA : ∀ R' ∈ spec A, Iτ R' = spanIn R' {TY} := fun R' h => hIY R' (hAsub h)
  have hIXA : ∀ R' ∈ spec A, Iτ R' = spanIn R' {TX} := by
    intro R' hR'
    rw [hIYA R' hR']
    have hAR' := chart_le_of_mem_spec hR'
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, hwT]
      have : w * TX = (⟨w, hAR' hwA⟩ : R') • TX := by rw [Subalgebra.smul_def, smul_eq_mul]
      rw [SetLike.mem_coe, this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff, hvT]
      have : v * TY = (⟨v, hAR' hvA⟩ : R') • TY := by rw [Subalgebra.smul_def, smul_eq_mul]
      rw [SetLike.mem_coe, this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

  obtain ⟨L3, _, _, _, _, ch3, hA3, hl3, hm3, hG3, e, he⟩ := hEx k K D X W V A hAch
    (fun R' h => chY.spec_subset (hAsub h)) chY.l (fun R' h => chY.isGeneratorAt R' (hAsub h)) chY.m chY.m_pos chY.G
    (fun R' h => chY.isDeltaLocalEquation R' (hAsub h)) 3 ![u, TY, TX] (fun i => by fin_cases i <;> simp [hu0, hTY0, hTX0])
    (fun E _ hE hnZ i => by
      have hAE := chart_le_of_mem_spec hE
      fin_cases i
      · exact ⟨hAE huA, hAE huA'⟩
      · exact generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW hV hIτ (chY.spec_subset (hAsub hE)) hnZ (hIYA E hE)
      · exact generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW hV hIτ (chY.spec_subset (hAsub hE)) hnZ (hIXA E hE))
  have hA'3 : ∀ x, x ∈ ch3.A' ↔ IsIntegral A x := by
    intro x; rw [kummerChart_mem_integralClosure_iff, hA3]
  have hintA : ∀ y ∈ A, algebraMap K L3 y ∈ ch3.A' := fun y hy =>
    imageInExtension_le_integralClosure hA'3 (mem_imageInExtension.2 ⟨y, hy, rfl⟩)
  have hroot : ∀ (t : L3) (y : K), y ∈ A → t ^ ch3.m = algebraMap K L3 y → t ∈ ch3.A' := by
    intro t y hy ht
    rw [hA'3]
    refine IsIntegral.of_pow ch3.m_pos ?_
    rw [ht, ← hA'3]; exact hintA y hy
  set tu := ch3.t (e 0) with htu
  set tY := ch3.t (e 1) with htYd
  set tX := ch3.t (e 2) with htXd
  have htum : tu ^ ch3.m = algebraMap K L3 u := by rw [htu, ch3.t_pow, he]; rfl
  have htYm : tY ^ ch3.m = algebraMap K L3 TY := by rw [htYd, ch3.t_pow, he]; rfl
  have htXm : tX ^ ch3.m = algebraMap K L3 TX := by rw [htXd, ch3.t_pow, he]; rfl
  have hne : ∀ (t : L3) (y : K), y ≠ 0 → t ^ ch3.m = algebraMap K L3 y → t ≠ 0 := by
    intro t y hy ht h0; rw [h0, zero_pow ch3.m_pos.ne'] at ht
    exact hy ((map_eq_zero_iff _ (algebraMap K L3).injective).1 ht.symm)
  have htu0 := hne tu u hu0 htum
  have htY0 := hne tY TY hTY0 htYm
  have htuinv : tu⁻¹ ∈ ch3.A' := hroot _ u⁻¹ huA' (by rw [inv_pow, htum, map_inv₀])
  have hratio : tX * tY⁻¹ ∈ ch3.A' := hroot _ v hvA (by
    rw [mul_pow, inv_pow, htXm, htYm, hvT, map_mul, mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hTY0), mul_one])
  have hη' : algebraMap K L3 c * tu⁻¹ ∈ ch3.A' := ch3.A'.mul_mem (hintA c hcA) htuinv
  have hη : algebraMap K L3 c * tu⁻¹ * (tX * tY⁻¹) ∈ ch3.A' := ch3.A'.mul_mem hη' hratio
  have hθ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch3
  have hδX : ∀ x ∈ ch3.A', ((algebraMap K L3 c * tu⁻¹) • ch3.δ) x ∈ ch3.A' := by
    intro x hx; rw [Derivation.smul_apply, smul_eq_mul]; exact ch3.A'.mul_mem hη' (hθ x hx)
  have hTYch3 : TY ∈ ch3.A := hA3 ▸ hTYA
  have hTXch3 : TX ∈ ch3.A := hA3 ▸ hTXA
  have hdtY : ch3.δ tY ∈ ch3.A' := kummerChart_derivation_root_mem h1 hX hW hV ch3 hIτ hTY0 hTYch3 (fun R' h => hIYA R' (hA3 ▸ h))
    (hroot _ TY hTYA htYm) htYm
  have hdtX0 : ch3.δ tX ∈ ch3.A' := kummerChart_derivation_root_mem h1 hX hW hV ch3 hIτ hTX0 hTXch3 (fun R' h => hIXA R' (hA3 ▸ h))
    (hroot _ TX hTXA htXm) htXm
  have hdtX : ((algebraMap K L3 c * tu⁻¹) • ch3.δ) tX ∈ ch3.A' := by
    rw [Derivation.smul_apply, smul_eq_mul]; exact ch3.A'.mul_mem hη' hdtX0
  have hrel : ∀ y, tX * ((algebraMap K L3 c * tu⁻¹) • ch3.δ) y =
      algebraMap K L3 c * tu⁻¹ * (tX * tY⁻¹) * (tY * ch3.δ y) := by
    intro y; rw [Derivation.smul_apply, smul_eq_mul]; field_simp
  have hg3 : ch3.g ≠ 0 := kummerChart_equationRoot_ne_zero ch3
  have hgX : (tu * ch3.g) ^ chY.m = algebraMap K L3 chX.G := by
    rw [mul_pow, ← hm3, htum, ch3.g_pow, hG3, ← map_mul, hu, div_mul_cancel₀ _ hGY]
  have hθXe : ∀ a : K, ((algebraMap K L3 c * tu⁻¹) • ch3.δ) (algebraMap K L3 a) =
      (tu * ch3.g)⁻¹ * algebraMap K L3 (chX.l * D a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, ch3.δ_eq, hl3, hcl, mul_inv]
    simp only [map_mul]; ring
  have hfX' : ∀ i, fX i ∈ spanIn A (Set.range fY) := by
    intro i
    rw [← hcf i]
    refine Submodule.sum_mem _ (fun i' _ => ?_)
    have : (cf i i') • fY i' = (⟨_, hcfA i i'⟩ : A) • fY i' := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  have hfYA : ∀ i, fY i ∈ A := fun i => hchYA (hfY.1 ⟨i, rfl⟩)
  have hgY : ch3.g ^ chY.m = algebraMap K L3 chY.G := by rw [← hm3, ch3.g_pow, hG3]
  have hθe : ∀ a : K, ch3.δ (algebraMap K L3 a) = ch3.g⁻¹ * algebraMap K L3 (chY.l * D a) := by
    intro a; rw [ch3.δ_eq, hl3]
  rw [hm]
  exact twistedDerivPowers_integral_of_sameField D hAch hAR hA'3 hθ hδX (hroot _ TY hTYA htYm) hdtY (hroot _ TX hTXA htXm) hdtX hη hrel
    chY.m_pos hGY hgY hθe (hm3 ▸ htYm) hGX hgX hθXe (hm3 ▸ htXm) fY hfYA fX hfX'

end
end Foliation.Curves.GlobalStep
