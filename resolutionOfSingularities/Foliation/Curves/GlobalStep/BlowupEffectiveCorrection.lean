import Foliation.Curves.GlobalStep.BlowupPrincipalPullback

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.PerfectBaseField k]

theorem mem_spanIn_of_mem_icl_of_principal {R : Subalgebra k K} (hN : IsNormal R) {J : Set K} {e : K} (he : e ≠ 0)
    (hJ : J ⊆ spanIn R {e}) (hicl : e ∈ Desingularization.LogRegularModels.integralClosureIdeal R J) : e ∈ spanIn R J := by
  have I := ChartProperties.integralClosureAxioms k
  set I0 : Set K := (fun x => x * e⁻¹) '' J
  have hI0R : I0 ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hJ hx)
    rw [← hr, Subalgebra.smul_def, smul_eq_mul]; show (r : K) * e * e⁻¹ ∈ R
    rw [mul_assoc, mul_inv_cancel₀ he, mul_one]; exact r.2
  have hscale : ∀ (O : Subalgebra k K) (S : Set K) (c : K) (x : K), x ∈ spanIn O S →
      x * c ∈ spanIn O ((fun y => y * c) '' S) := by
    intro O S c x hx
    have hx' : x ∈ Submodule.span O S := hx
    refine Submodule.span_induction (p := fun x _ => x * c ∈ spanIn O ((fun y => y * c) '' S))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (by rw [zero_mul]; exact Submodule.zero_mem _)
      (fun y z _ _ hy hz => by rw [add_mul]; exact Submodule.add_mem _ hy hz) (fun b y _ hy => ?_) hx'
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    have : (b : K) * (y * c) = b • (y * c) := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R I0 := by
    rw [I.val]
    intro O hO hRO
    have := hscale O J e⁻¹ e ((I.val.1 hicl) O hO hRO)
    rwa [mul_inv_cancel₀ he] at this
  obtain ⟨-, n, hn⟩ := I.sub hN hI0R h1
  rw [one_pow] at hn
  have := hscale R I0 e 1 hn
  rw [one_mul] at this
  have e2 : (fun y => y * e) '' I0 = J := by
    ext x; simp only [I0, Set.image_image, inv_mul_cancel_right₀ he, Set.image_id']
  rwa [e2] at this

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem prod_generators_div_mem_nbl_bracketInvariantIdeal (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} {a : IdealSheaf k K}
    (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K} (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ)
    {R'' : Subalgebra k K} (hR'' : R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀)) (e : ℕ → K) (n : K)
    (he : ∀ j ≤ k₀, e j ≠ 0 ∧ pullback V (aK j) R'' = spanIn R'' {e j}) (hn : n ≠ 0)
    (hnn : pullback V (bracketSumProdErase aK k₀) R'' = spanIn R'' {n}) :
    (∏ j ∈ Finset.range (k₀ + 1), e j) / n ∈ R'' := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨R, hR, hdom, hpt, -, hpull, -, -⟩ := nbl_bracketInvariantIdeal_pullback_principal hX hW hV ha hB k₀ hR''
  have hloc : IsLocalSubalgebra R'' := (hb.pt hpt).1
  obtain ⟨-, -, hnnI⟩ := isCosupportedInNonGoodLocus_bracketInvariantIdeal_isCosupportedIn hV ha hB k₀
  have hy : ∀ j, ∃ yj : K, j ≤ k₀ → yj ∈ aK j R ∧ ∃ u ∈ R'', e j = u * yj := by
    intro j
    by_cases hj : j ≤ k₀
    · obtain ⟨hej, hpj⟩ := he j hj
      rw [hpull _ (hB j).1] at hpj
      obtain ⟨t, ht, -, hts⟩ := hb.gen_of_princ hloc hej hpj
      refine ⟨t, fun _ => ⟨ht, ?_⟩⟩
      have : e j ∈ spanIn R'' {t} := by rw [← hts, hpj]; exact Submodule.subset_span rfl
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨u, u.2, by rw [← hu, Subalgebra.smul_def, smul_eq_mul]⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using hy
  choose hyI u hu hue using fun j (hj : j ≤ k₀) => hy j hj
  have hmem := mem_bracketSumProdErase aK k₀ y (fun j hj => hyI j hj) (le_refl k₀)
  rw [if_pos rfl, Finset.mul_prod_erase _ _ (Finset.self_mem_range_succ k₀)] at hmem
  have h2 : (∏ j ∈ Finset.range (k₀ + 1), y j) ∈ spanIn R'' {n} := by
    rw [← hnn, hpull _ hnnI]; exact Submodule.subset_span hmem
  obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 h2
  rw [Subalgebra.smul_def, smul_eq_mul] at hρ
  have hprod : (∏ j ∈ Finset.range (k₀ + 1), e j) =
      (∏ j ∈ (Finset.range (k₀ + 1)).attach, u j.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.2))) *
        ∏ j ∈ Finset.range (k₀ + 1), y j := by
    rw [← Finset.prod_attach (Finset.range (k₀ + 1)) y, ← Finset.prod_mul_distrib,
      ← Finset.prod_attach (Finset.range (k₀ + 1)) e]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact hue j.1 _
  rw [hprod, ← hρ, mul_div_assoc, mul_div_cancel_right₀ _ hn]
  refine R''.mul_mem (R''.prod_mem (fun j _ => hu _ _)) ρ.2

theorem principal_pull_on_nbl_bracketInvariantIdeal (hEx : KummerChartExists.{u}) (hSp : ChartsWithGeneratorCover.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {m : ℕ} (hm : 0 < m) (hG : ∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) {a : IdealSheaf k K}
    (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K} (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ)
    {R'' : Subalgebra k K} (hR'' : R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀)) : IsPrincipalAt (pullback V a) R'' := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have I := ChartProperties.integralClosureAxioms k
  obtain ⟨R, hR, hdom, hpt, hnorm, hpull, hprinc, -⟩ := nbl_bracketInvariantIdeal_pullback_principal hX hW hV ha hB k₀ hR''
  have hloc : IsLocalSubalgebra R'' := (hb.pt hpt).1
  rw [IsPrincipalAt, hpull a ha.1]
  obtain ⟨L, _, _, _, _, ch, hm', hRA⟩ := exists_kummerChart_of_mem hEx hSp hX hW hV hm hG hR
  obtain ⟨r, f, hf, -, -⟩ := exists_finite_isGeneratedOn_ne_zero ha.1 ch.isChart ch.spec_subset
  have haK := ((hB 0).2.2 L ch hm' r f hf).1 R hRA
  have hmp : ch.derivativePowSet f 0 = Set.range (fun i => f i ^ m) := by
    rw [kummerChart_derivativePowSet_eq_iteratePowerSet, hm']
    ext x
    constructor
    · rintro ⟨j, hj, i, rfl⟩; rw [Nat.le_zero.1 hj]; exact ⟨i, by simp [scaledIterate]⟩
    · rintro ⟨i, rfl⟩; exact ⟨0, le_rfl, i, by simp [scaledIterate]⟩
  rw [hmp] at haK
  set J := Set.range (fun i => f i ^ m) with hJ
  obtain ⟨e0, he0, he0s⟩ := hprinc 0 (Nat.zero_le _)
  have he0s' : spanIn R'' (aK 0 R) = spanIn R'' {e0} := congrArg (fun M : Submodule R'' K => (M : Set K)) he0s
  have hJe : J ⊆ spanIn R'' {e0} := by
    intro x hx
    rw [← he0s', haK]
    exact Submodule.subset_span (by rw [I.span.2.1]; exact I.span.2.2.1 (Submodule.subset_span hx))
  have hicl : e0 ∈ Desingularization.LogRegularModels.integralClosureIdeal R'' J := by
    have h1 : e0 ∈ spanIn R'' (aK 0 R) := by rw [he0s']; exact Submodule.subset_span rfl
    rw [haK, I.span.2.1] at h1
    rw [← I.span.1]
    exact Submodule.span_mono (I.mono hdom.1 (fun x hx => I.span.2.2.1 (Submodule.subset_span hx))) h1
  have hred := mem_spanIn_of_mem_icl_of_principal hnorm he0 hJe hicl
  have hJspan : spanIn R'' J = spanIn R'' {e0} := by
    apply Set.Subset.antisymm
    · unfold spanIn; exact Submodule.span_le.2 hJe
    · unfold spanIn; exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hred)
  obtain ⟨t, ⟨i1, rfl⟩, ht0, hts⟩ := hb.gen_of_princ hloc he0 hJspan
  have hfi1 : f i1 ≠ 0 := fun h => ht0 (by simp only [h, zero_pow hm.ne'])
  refine ⟨f i1, ?_⟩
  rw [hf.2 R hRA, spanIn_over_larger_of_spanIn hdom.1]
  apply Set.Subset.antisymm
  · unfold spanIn
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h1 : f i ^ m ∈ spanIn R'' J := Submodule.subset_span ⟨i, rfl⟩
    rw [hts] at h1
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at hρ
    have hq : (f i / f i1) ^ m = ρ := by
      rw [div_pow, ← hρ, mul_div_cancel_right₀ _ (pow_ne_zero _ hfi1)]
    have hint : IsIntegral R'' (f i / f i1) := by
      refine IsIntegral.of_pow hm ?_
      rw [hq]
      exact isIntegral_algebraMap (R := R'') (x := ρ)
    have hmem := hnorm _ hint
    have : f i = (⟨_, hmem⟩ : R'') • f i1 := by
      rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · unfold spanIn
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨i1, rfl⟩)

end
end Foliation.Curves.GlobalStep
