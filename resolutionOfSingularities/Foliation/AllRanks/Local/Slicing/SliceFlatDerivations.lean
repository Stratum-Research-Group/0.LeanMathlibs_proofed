import Foliation.AllRanks.Local.Slicing.AdjointDerivationLemmas

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} {cmp : P.chart.R →+* ChartCompletion P.chart}
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} {uth : ChartCompletion P.chart}

omit [CharZero k] in
theorem isCompletionDerivationExtension_add {θ₁ θ₂ : Derivation k E E} (h₁R : ∀ s ∈ P.chart.R, θ₁ s ∈ P.chart.R) (h₂R : ∀ s ∈ P.chart.R, θ₂ s ∈ P.chart.R)
    {W₁ W₂ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h₁ : IsCompletionDerivationExtension P.chart cmp θ₁ W₁) (h₂ : IsCompletionDerivationExtension P.chart cmp θ₂ W₂) :
    IsCompletionDerivationExtension P.chart cmp (θ₁ + θ₂) (W₁ + W₂) := by
  intro z h
  rw [Derivation.add_apply, h₁ z (h₁R _ z.2), h₂ z (h₂R _ z.2), ← map_add]
  congr 1

omit [CharZero k] in
theorem isCompletionDerivationExtension_smul (b : P.chart.R) {θ : Derivation k E E} (hR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R)
    {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hW : IsCompletionDerivationExtension P.chart cmp θ W) :
    IsCompletionDerivationExtension P.chart cmp (((b : P.chart.R) : E) • θ) (cmp b • W) := by
  intro z h
  rw [Derivation.smul_apply, smul_eq_mul, hW z (hR _ z.2), ← map_mul]
  congr 1

theorem isCompletionDerivationExtension_of_mem_sliceTangentDerivations_apply_ut_image_eq_zero (hP : P.IsAdmissible n ρ) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hW : IsCompletionDerivationExtension P.chart cmp θ W) : W uth = 0 := by
  obtain ⟨hutR, rfl⟩ := hu
  have h0 : θ P.sliceElement ∈ P.chart.R := by rw [hθ.2]; exact P.chart.R.zero_mem
  rw [hW _ h0]
  have e : (⟨θ P.sliceElement, h0⟩ : P.chart.R) = 0 := Subtype.ext hθ.2
  rw [e, map_zero]

theorem completedSliceTangentDerivations_apply_ut_image_eq_zero (hP : P.IsAdmissible n ρ) (hu : IsCompletionImage P.chart cmp P.sliceElement uth) {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hY : Y ∈ P.completedSliceTangentDerivations cmp) : Y uth = 0 := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨θ, hθ, hx⟩ := hx; exact isCompletionDerivationExtension_of_mem_sliceTangentDerivations_apply_ut_image_eq_zero P hP hu hθ hx
  | zero => rfl
  | add x y _ _ hx hy => rw [Derivation.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Derivation.smul_apply, hx, smul_zero]

omit [CharZero k] in
theorem derivation_sub_mem_span_of_apply_eq_zero {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hYu : Y uth = 0) {a b : ChartCompletion P.chart}
    (hab : a - b ∈ Ideal.span {uth}) : Y a - Y b ∈ Ideal.span {uth} := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hab
  rw [← map_sub, ← hw, Derivation.leibniz, hYu, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self uth)

omit [CharZero k] in
theorem apply_mem_ker_of_lie_eq_zero {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hY : ⁅Vh, Y⁆ = 0) {g : ChartCompletion P.chart} (hg : Vh g = 0) :
    Vh (Y g) = 0 := by
  have h := congrArg (fun W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart) => W g) hY
  simp only [Derivation.commutator_apply, hg, map_zero, sub_zero] at h
  exact h

section Facts

variable (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) (hu : IsCompletionImage P.chart cmp P.sliceElement uth)
include hP hc hVh hu

theorem completionFlow_eq_of_sub_mem_span {a b : ChartCompletion P.chart} (hab : a - b ∈ Ideal.span {uth}) : completionFlow Vh uth a = completionFlow Vh uth b := by
  obtain ⟨hadd, -, -, -, -, hker, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have e : a = (a - b) + b := by ring
  rw [e, hadd, (hker _).mpr hab, zero_add]

theorem completionFlow_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ChartCompletion P.chart) :
    completionFlow Vh uth (∑ i ∈ s, a i) = ∑ i ∈ s, completionFlow Vh uth (a i) := by
  classical
  obtain ⟨hadd, -, -, -, -, hker, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (hker 0).mpr (Ideal.zero_mem _)
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]

theorem eq_zero_of_mem_flowInvariantDerivations_of_apply_completionFlow_eq_zero {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hY : Y ∈ P.flowInvariantDerivations cmp Vh)
    (h0 : ∀ z : P.chart.R, Y (completionFlow Vh uth (cmp z)) = 0) : Y = 0 := by
  obtain ⟨-, -, hVΦ, -, -, -, hdense, htay, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have hum := completion_image_ut_mem_varsIdeal P hP hc hu
  have hYu : Y uth = 0 := completedSliceTangentDerivations_apply_ut_image_eq_zero P hP hu hY.1
  have hker0 : ∀ g, Vh g = 0 → Y g = 0 := by
    intro g hg
    apply eq_of_forall_sub_mem_varsIdeal_pow
    intro N
    rw [sub_zero]
    obtain ⟨z, hz⟩ := hdense g hg (N + 1)
    have h := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ Y _ N _ hz
    rw [map_sub, h0 z, zero_sub] at h
    have h2 := neg_mem h
    rwa [neg_neg] at h2
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]
  have ht := htay f N
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
  obtain ⟨w, hw⟩ := ht
  have hT : Y (∑ j ∈ Finset.range N, MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ *
      completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [_root_.mul_assoc, derivation_C_inv_factorial_mul Y, Derivation.leibniz, Derivation.leibniz_pow, hYu, hker0 _ (hVΦ _)]
    simp
  have e : Y f = Y (w * uth ^ N) := by
    rw [hw, map_sub, hT, sub_zero]
  rw [e, Derivation.leibniz, Derivation.leibniz_pow, hYu]
  simp only [smul_zero, MulZeroClass.mul_zero, smul_eq_mul, zero_add]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hum N)

theorem mem_flowInvariantDerivations_apply_completionFlow_of_congr_isCompletionDerivationExtension {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) {θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hθh : IsCompletionDerivationExtension P.chart cmp θ θh) {Y0 : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hY0 : Y0 ∈ P.flowInvariantDerivations cmp Vh)
    (hcong : ∀ f, Y0 f - θh f ∈ Ideal.span {uth}) (z : P.chart.R) (h : θ z ∈ P.chart.R) :
    Y0 (completionFlow Vh uth (cmp z)) = completionFlow Vh uth (cmp ⟨θ z, h⟩) := by
  obtain ⟨-, -, hVΦ, hsub, hid, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have hflat := apply_mem_ker_of_lie_eq_zero P hY0.2 (hVΦ (cmp z))
  have hθu := isCompletionDerivationExtension_of_mem_sliceTangentDerivations_apply_ut_image_eq_zero P hP hu hθ hθh
  calc Y0 (completionFlow Vh uth (cmp z)) = completionFlow Vh uth (Y0 (completionFlow Vh uth (cmp z))) := (hid _ hflat).symm
    _ = completionFlow Vh uth (θh (completionFlow Vh uth (cmp z))) := completionFlow_eq_of_sub_mem_span P hP hc hVh hu (hcong _)
    _ = completionFlow Vh uth (θh (cmp z)) := completionFlow_eq_of_sub_mem_span P hP hc hVh hu (derivation_sub_mem_span_of_apply_eq_zero P hθu (hsub _))
    _ = completionFlow Vh uth (cmp ⟨θ z, h⟩) := by rw [hθh z h]

end Facts

end

open Slicing in

theorem completionFlatDerivationsDescription {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    CompletedLogDerivationsSplit k Ω := by
  intro n ρ E _ _ D P hP _ cmp hc Vh hVh uth hu
  intro Φ
  obtain ⟨-, hmul, hVΦ, hsub, hid, -, -, -, hVu⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu

  have c1 : ∀ Y ∈ P.completedSliceTangentDerivations cmp, Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh) := by
    intro Y hY
    refine (Submodule.span_le.mpr ?_) hY
    rintro _ ⟨θ, hθ, hθh⟩
    exact (isCompletionDerivationExtension_of_mem_sliceTangentDerivations_mem_span_flat P hP hc hVh hu hθ hθh).1

  have c4' : ∀ Y ∈ P.flowInvariantDerivations cmp Vh, (∀ z : P.chart.R, Y (Φ (cmp z)) = 0) → Y = 0 := fun Y hY h0 =>
    eq_zero_of_mem_flowInvariantDerivations_of_apply_completionFlow_eq_zero P hP hc hVh hu hY h0
  refine ⟨c1, ?_, ?_, c4', ?_⟩
  ·
    intro θ hθ
    obtain ⟨θh, hθh⟩ := exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc (sliceTangentDerivations_apply_mem_chartRing P hP hθ)
    obtain ⟨-, Y0, hY0, hcong⟩ := isCompletionDerivationExtension_of_mem_sliceTangentDerivations_mem_span_flat P hP hc hVh hu hθ hθh
    refine ⟨Y0, ⟨hY0, fun z h => mem_flowInvariantDerivations_apply_completionFlow_of_congr_isCompletionDerivationExtension P hP hc hVh hu hθ hθh hY0 hcong z h⟩, ?_⟩
    rintro Y' ⟨hY', hY'v⟩
    have hd : Y' - Y0 ∈ P.flowInvariantDerivations cmp Vh :=
      ⟨Submodule.sub_mem _ hY'.1 hY0.1, by rw [lie_sub, hY'.2, hY0.2, sub_zero]⟩
    have : Y' - Y0 = 0 := c4' _ hd fun z => by
      rw [Derivation.sub_apply, hY'v z (sliceTangentDerivations_apply_mem_chartRing P hP hθ _ z.2),
        mem_flowInvariantDerivations_apply_completionFlow_of_congr_isCompletionDerivationExtension P hP hc hVh hu hθ hθh hY0 hcong z (sliceTangentDerivations_apply_mem_chartRing P hP hθ _ z.2), sub_self]
    exact sub_eq_zero.mp this
  ·
    intro Y hY
    obtain ⟨N, f, g, hsum⟩ := Submodule.mem_span_set'.mp hY.1
    have hg : ∀ i, ∃ θ ∈ P.sliceTangentDerivations, IsCompletionDerivationExtension P.chart cmp θ (g i) := fun i => (g i).2
    choose θs hθs hext using hg
    refine ⟨N, fun i => Φ (f i), θs, fun i => ⟨hVΦ _, hθs i⟩, fun z h => ?_⟩
    have hflat := apply_mem_ker_of_lie_eq_zero P hY.2 (hVΦ (cmp z))
    rw [← hid _ hflat]
    conv_lhs => rw [← hsum]
    rw [derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [completionFlow_finset_sum P hP hc hVh hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmul]
    congr 1
    rw [completionFlow_eq_of_sub_mem_span P hP hc hVh hu (derivation_sub_mem_span_of_apply_eq_zero P (isCompletionDerivationExtension_of_mem_sliceTangentDerivations_apply_ut_image_eq_zero P hP hu (hθs i) (hext i)) (hsub (cmp z))), hext i z (h i)]
  ·
    intro θ hθ θh hθh
    classical
    obtain ⟨m, a, θs, ha, hsum⟩ := exists_eq_sum_smul_foliationLogDerivations_of_mem_chartFoliationLogDerivations P hP θ hθ
    have hsplit : ∀ i, θs i P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ θs i - θs i P.sliceElement • P.normalizedDerivation ∈ P.sliceTangentDerivations := fun i =>
      sub_apply_ut_smul_V_mem_sliceTangentDerivations P hP (θs i) (ha i).2
    set τ : Fin m → Derivation k E E := fun i => θs i - θs i P.sliceElement • P.normalizedDerivation with hτdef
    have hτ : ∀ i, τ i ∈ P.sliceTangentDerivations := fun i => (hsplit i).2
    have hτR : ∀ i, ∀ s ∈ P.chart.R, τ i s ∈ P.chart.R := fun i => sliceTangentDerivations_apply_mem_chartRing P hP (hτ i)
    choose τh hτh using fun i => exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc (hτR i)
    have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1
    have hVR : ∀ s ∈ P.chart.R, P.normalizedDerivation s ∈ P.chart.R := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.1.1
    have hutR := ut_mem_R P hP
    obtain ⟨w, hw⟩ : ∃ w, w = θ P.sliceElement := ⟨_, rfl⟩
    have hwR : w ∈ P.chart.R := by rw [hw]; exact hθR _ hutR
    have hdec : θ = w • P.normalizedDerivation + ∑ i, a i • τ i := by
      rw [hw]
      conv_lhs => rw [hsum]
      conv_rhs => rw [hsum]
      ext x
      simp only [Derivation.add_apply, Derivation.smul_apply, derivation_finset_sum_apply, smul_eq_mul, hτdef,
        Derivation.sub_apply]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    let b : Fin m → P.chart.R := fun i => ⟨a i, (ha i).1⟩
    set Z := ∑ i, cmp (b i) • τh i with hZ
    have hZext : IsCompletionDerivationExtension P.chart cmp (∑ i, ((b i : P.chart.R) : E) • τ i) Z :=
      isCompletionDerivationExtension_sum_smul P b τ hτR τh hτh
    have hext : IsCompletionDerivationExtension P.chart cmp θ (cmp ⟨w, hwR⟩ • Vh + Z) := by
      rw [hdec]
      have hsR : ∀ s ∈ P.chart.R, (∑ i, ((b i : P.chart.R) : E) • τ i) s ∈ P.chart.R := by
        intro s hs
        rw [derivation_finset_sum_apply]
        exact Subalgebra.sum_mem _ fun i _ => by
          rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem (b i).2 (hτR i s hs)
      have hwVR : ∀ s ∈ P.chart.R, (((⟨w, hwR⟩ : P.chart.R) : P.chart.R) : E) • P.normalizedDerivation s ∈ P.chart.R := by
        intro s hs; rw [smul_eq_mul]; exact P.chart.R.mul_mem hwR (hVR s hs)
      exact isCompletionDerivationExtension_add P (fun s hs => by rw [Derivation.smul_apply]; exact hwVR s hs) hsR
        (isCompletionDerivationExtension_smul P ⟨w, hwR⟩ hVR hVh) hZext
    have hθh' := isCompletionDerivationExtension_unique_of_holds P hP hc hθR hθh hext
    have hZu : Z uth = 0 := by
      rw [hZ, derivation_finset_sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Derivation.smul_apply, isCompletionDerivationExtension_of_mem_sliceTangentDerivations_apply_ut_image_eq_zero P hP hu (hτ i) (hτh i), smul_zero]
    have hθu : θh uth = cmp ⟨w, hwR⟩ := by
      rw [hθh', Derivation.add_apply, Derivation.smul_apply, hZu, hVu, smul_eq_mul, mul_one, add_zero]
    refine ⟨Z, ?_, by rw [hθu]; exact hθh'⟩
    rw [hZ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (c1 _ (Submodule.subset_span ⟨τ i, hτ i, hτh i⟩))

end Foliation.AllRanks.Local.Slicing
