import Desingularization.LogResolution.IsometricExtensions.AutomorphismGroupInverse
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter Topology

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

def MaximumModulusPrinciple (k : Type u) [Field k] : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ c : ℝ, (∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ ≤ c) → ∀ I, ‖coeff I f‖ ≤ c

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => π ^ I.degree * coeff I f

lemma coeff_rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (rescale π f) = π ^ I.degree * coeff I f :=
  rfl

lemma monomialEval_const_mul (π : P) (x : Fin j → P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => π * x l) I = π ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma evalTsum_rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (rescale π f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * x l) f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  funext I
  rw [coeff_rescale, monomialEval_const_mul]
  ring

lemma hasBoundedCoeffs_rescale {π : P} (hπ : ‖π‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rescale π f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_rescale, norm_mul, norm_pow]
  have h1 : ‖π‖ ^ I.degree ≤ 1 := pow_le_one₀ (norm_nonneg _) hπ
  nlinarith [norm_nonneg (coeff I f), hC I, pow_nonneg (norm_nonneg π) I.degree]

lemma norm_coeff_mul_pow_le_of_norm_evalTsum_le {k : Type u} [Field k] [Algebra k P] (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {π : P} (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) {c : ℝ}
    (h : ∀ z : Fin j → P, (∀ l, ‖z l‖ < ‖π‖) → ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ c) (I : Fin j →₀ ℕ) :
    ‖coeff I f‖ * ‖π‖ ^ I.degree ≤ c := by
  have key := hMM j P hP (rescale π f) (hasBoundedCoeffs_rescale hπ hf) c (fun a ha => by
    rw [evalTsum_rescale]
    refine h _ fun l => ?_
    rw [norm_mul]
    have hal := ha l
    have hp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
    nlinarith) I
  rw [coeff_rescale, norm_mul, norm_pow] at key
  linarith

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P]

def WeightedCoeffNormLe (h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (δ0 r : ℝ) : Prop := ∀ m I, ‖coeff I (h m)‖ * r ^ I.degree ≤ δ0

lemma weightedCoeffNormLe_zero {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {δ0 : ℝ} (hδ0 : ∀ m, ‖constantCoeff (h m)‖ ≤ δ0)
    (hnn : 0 ≤ δ0) : WeightedCoeffNormLe h δ0 0 := by
  intro m I
  by_cases hI : I = 0
  · subst hI
    simpa [coeff_zero_eq_constantCoeff_apply] using hδ0 m
  · have hd : I.degree ≠ 0 := fun h' => hI ((Finsupp.degree_eq_zero_iff I).1 h')
    rw [zero_pow hd, mul_zero]
    exact hnn

lemma weightedCoeffNormLe_mono {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {δ0 r r' : ℝ} (hg : WeightedCoeffNormLe h δ0 r) (h0 : 0 ≤ r') (hle : r' ≤ r) :
    WeightedCoeffNormLe h δ0 r' := fun m I =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle _) (norm_nonneg _)).trans (hg m I)

lemma exists_gt_weightedCoeffNormLe (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m))
    {δ0 s1 : ℝ} (hnn : 0 ≤ δ0) (hs1 : δ0 < s1)
    (hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) → ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0)
    {r : ℝ} (hg : WeightedCoeffNormLe h δ0 r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ r', r < r' ∧ r' < 1 ∧ WeightedCoeffNormLe h δ0 r' := by
  set t := (δ0 + s1) / 2 with ht
  have htpos : 0 < t := by rw [ht]; linarith
  have hts : t < s1 := by rw [ht]; linarith
  have hδt : δ0 < t := by rw [ht]; linarith
  set r1 := (r + 1) / 2 with hr1def
  have hrr1 : r < r1 := by rw [hr1def]; linarith
  have hr11 : r1 < 1 := by rw [hr1def]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one htpos hr11
  have hF : {I : Fin j →₀ ℕ | I.degree ≤ N}.Finite := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le N
  have hev : ∀ᶠ r' in 𝓝 r, (∀ m, ∀ I ∈ {I : Fin j →₀ ℕ | I.degree ≤ N},
      ‖coeff I (h m)‖ * r' ^ I.degree < t) ∧ r' < r1 := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun m => (Filter.eventually_all_finite hF).2
      fun I _ => ?_) (Iio_mem_nhds hrr1)
    exact ContinuousAt.eventually_lt (f := fun r' : ℝ => ‖coeff I (h m)‖ * r' ^ I.degree)
      (continuous_const.mul (continuous_pow _)).continuousAt continuousAt_const
      (lt_of_le_of_lt (hg m I) hδt)
  obtain ⟨r', ⟨hsmall, hr'1⟩, hrr'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi r))).exists
  have hrr' : r < r' := hrr'
  have hr'0 : 0 ≤ r' := hr0.trans hrr'.le
  have hr'lt1 : r' < 1 := hr'1.trans hr11
  have hall : ∀ m I, ‖coeff I (h m)‖ * r' ^ I.degree ≤ t := by
    intro m I
    by_cases hI : I.degree ≤ N
    · exact (hsmall m I hI).le
    · push Not at hI
      have h1 : ‖coeff I (h m)‖ ≤ 1 := hh m I
      have h2 : r' ^ I.degree ≤ r1 ^ N :=
        (pow_le_pow_left₀ hr'0 hr'1.le _).trans (pow_le_pow_of_le_one (hr0.trans hrr1.le) hr11.le hI.le)
      have h3 : 0 ≤ r' ^ I.degree := pow_nonneg hr'0 _
      nlinarith [norm_nonneg (coeff I (h m))]
  obtain ⟨π, hπ⟩ := hP.onto r' hr'0
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hπ
    linarith
  refine ⟨r', hrr', hr'lt1, fun m I => ?_⟩
  rw [← hπ]
  refine norm_coeff_mul_pow_le_of_norm_evalTsum_le hMM hP (hasBoundedCoeffs_of_hasIntegralCoeffs (hh m)) hπ0 (by rw [hπ]; exact hr'lt1.le) (fun z hz => ?_) I
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun l => lt_of_lt_of_le (hz l) (by rw [hπ]; exact hr'lt1.le)
  refine hgap z hzD t hts (fun m' => ?_) m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le htpos.le fun I' => ?_
  rw [norm_mul]
  have hm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree (a := z) hr'0 (fun l => (hz l).le.trans hπ.le) I'
  exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (hall m' I')

theorem norm_coeff_le_of_norm_constantCoeff_le (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m))
    {δ0 s1 : ℝ} (hδ0 : ∀ m, ‖constantCoeff (h m)‖ ≤ δ0) (hnn : 0 ≤ δ0) (hs1 : δ0 < s1)
    (hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) → ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0) :
    ∀ m I, ‖coeff I (h m)‖ ≤ δ0 := by
  set T : Set ℝ := {r | 0 ≤ r ∧ r < 1 ∧ WeightedCoeffNormLe h δ0 r} with hT
  have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, zero_lt_one, weightedCoeffNormLe_zero hδ0 hnn⟩
  have hbdd : BddAbove T := ⟨1, fun r hr => hr.2.1.le⟩
  have hne : T.Nonempty := ⟨0, h0T⟩
  have below : ∀ r, 0 ≤ r → r < sSup T → WeightedCoeffNormLe h δ0 r := fun r hr0 hr => by
    obtain ⟨r'', hr''T, hlt⟩ := exists_lt_of_lt_csSup hne hr
    exact weightedCoeffNormLe_mono hr''T.2.2 hr0 hlt.le
  have hR1 : 1 ≤ sSup T := by
    by_contra hlt
    push Not at hlt
    have hR0 : 0 ≤ sSup T := le_csSup hbdd h0T
    have hgR : WeightedCoeffNormLe h δ0 (sSup T) := by
      rcases hR0.eq_or_lt with h' | h'
      · rw [← h']
        exact weightedCoeffNormLe_zero hδ0 hnn
      · intro m I
        have ht : Tendsto (fun r : ℝ => ‖coeff I (h m)‖ * r ^ I.degree) (𝓝[<] (sSup T))
            (𝓝 (‖coeff I (h m)‖ * (sSup T) ^ I.degree)) :=
          ((continuous_const.mul (continuous_pow _)).tendsto _).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT h'] with r hr
        exact below r hr.1.le hr.2 m I
    obtain ⟨r', hr', hr'1, hg'⟩ := exists_gt_weightedCoeffNormLe hMM hP hh hnn hs1 hgap hgR hR0 hlt
    have hle : r' ≤ sSup T := le_csSup hbdd ⟨hR0.trans hr'.le, hr'1, hg'⟩
    linarith
  intro m I
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := I.degree)
  intro r hr0 hr1
  exact below r hr0.le (lt_of_lt_of_le hr1 hR1) m I

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement
