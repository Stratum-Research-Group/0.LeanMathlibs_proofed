import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.IdealNormGenerator
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun e _ => mul_mem (hF _) (hG _)

theorem mapsToUnitMultiple_one {S : Subalgebra k K} (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem S, zero_mem S], by simp, by simp⟩

theorem mapsToUnitMultiple_mul {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m m' : K} (h : MapsToUnitMultiple (S : Set K) τ m)
    (h' : MapsToUnitMultiple (S : Set K) τ m') : MapsToUnitMultiple (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul hu hu', by rw [map_mul, hu1, hu1', mul_one], ?_⟩
  rw [map_mul, hτ, hτ', map_mul]
  ring

theorem mapsToUnitMultiple_inv (hSA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0)
    (h : MapsToUnitMultiple (S : Set K) τ m) : MapsToUnitMultiple (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff u) := by
    rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
  obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    have h2 : τ m * (C m⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C m * u * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * (τ m * (C m⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C m⁻¹ * u⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem mapsToUnitMultiple_zpow (hSA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0)
    (h : MapsToUnitMultiple (S : Set K) τ m) : ∀ n : ℤ, MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
  have hnat : ∀ n : ℕ, MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact mapsToUnitMultiple_one τ
    | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih h
  intro n
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n => rw [zpow_negSucc]; exact mapsToUnitMultiple_inv hSA (pow_ne_zero _ hm) (hnat _)

theorem laurentMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [LogCharts.laurentMonomial]

theorem mapsToUnitMultiple_laurentMonomial (hSA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {r : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, MapsToUnitMultiple (S : Set K) τ (e i)) (a : Fin r → ℤ) : MapsToUnitMultiple (S : Set K) τ (LogCharts.laurentMonomial e a) := by
  rw [laurentMonomial_eq_prod]
  exact Finset.prod_induction _ (fun m => MapsToUnitMultiple (S : Set K) τ m) (fun _ _ h h' => mapsToUnitMultiple_mul h h')
    (mapsToUnitMultiple_one τ) (fun i _ => mapsToUnitMultiple_zpow hSA (Units.ne_zero _) (he i) _)

theorem mapsToUnitMultiple_of_eq_mul_one_add_X {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} (j : σ) (h : τ f = C f * (1 + C 1 * X j)) :
    MapsToUnitMultiple (S : Set K) τ f := by
  refine ⟨1 + C 1 * X j, fun d => ?_, ?_, h⟩
  · classical
    rw [map_one, one_mul, map_add, coeff_one, coeff_X]
    split_ifs <;> simp [one_mem S, zero_mem S, add_mem (one_mem S) (one_mem S)]
  · simp

theorem hasCoeffsIn_spanIn_of_mapsToUnitMultiple {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : MapsToUnitMultiple (S : Set K) τ m) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

theorem isBoundedOnPolydisc_of_hasCoeffsIn_spanIn (hWeightedBoundProperties : WeightedBoundProperties k) {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {F : MvPowerSeries σ K}
    {p : K} (hF : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {p}) F) (hpR : p ∈ R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsBoundedOnPolydisc w (fun _ => r) F (w.v p) := by
  refine ⟨fun d => hc.1 (mem_of_mem_spanIn_singleton hpR (hF d)), fun d => ?_⟩
  obtain ⟨a, ha, hd⟩ := mem_spanIn_singleton.1 (hF d)
  rw [hd, w.mul a (hc.1 ha) p (hc.1 hpR), hWeightedBoundProperties.rp_const]
  have h1 : r ^ Finsupp.degree d ≤ 1 := pow_le_one₀ hr0 hr1
  have h2 := toFun_le_one_of_hasCenter hc ha
  have h3 := w.nonneg a
  have h4 := w.nonneg p
  have h5 : 0 ≤ r ^ Finsupp.degree d := pow_nonneg hr0 _
  nlinarith [mul_le_mul h2 h1 h5 zero_le_one]

theorem preservesCoeffs_of_isLogTranslation (hL : LocalAlgebraInputs k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformation τ) (ht : IsLogTranslation c 1 τ) : PreservesCoeffs τ (R : Set K) := by
  obtain ⟨τ₀, h₀, ht₀, hk₀⟩ := (hL.taylorPt K π R hR c).1 1
  have : τ = τ₀ := (hL.taylorPt K π R hR c).2 τ τ₀ hτ h₀ (fun i => by rw [ht.1 i, ht₀.1 i])
    (fun i => by rw [ht.2.1 i, ht₀.2.1 i]) (fun i => by rw [ht.2.2 i, ht₀.2.2 i])
  subst this
  exact hk₀ (one_mem R)

theorem hasCoeffsIn_spanIn_apply_generator_of_isLogTranslation (hL : LocalAlgebraInputs k) (hSA : CoeffSpanProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (hπR : π R ⊆ R)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformation τ) (ht : IsLogTranslation c 1 τ)
    {p : K} (hp : π R = Desingularization.LogRegularModels.spanIn R {p}) (hp0 : p ≠ 0) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {p}) (τ p) := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hgR : LogCharts.laurentMonomial c.e a₀ ∈ R := (hL.monomialsMemMono K π R hR hπR c a₀ ha₀).1.1
  have hsc : MapsToUnitMultiple (R : Set K) τ (LogCharts.laurentMonomial c.e a₀) :=
    mapsToUnitMultiple_laurentMonomial hSA c.e (fun i => mapsToUnitMultiple_of_eq_mul_one_add_X (Sum.inl i) (ht.1 i)) a₀
  have hgrad : LogCharts.laurentMonomial c.e a₀ ∈ Desingularization.LogRegularModels.radical R {p} := by
    have h1 : LogCharts.laurentMonomial c.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
      rw [hrad]; exact self_mem_radical_singleton hgR
    obtain ⟨_, n, hn⟩ := h1
    have hsp : Desingularization.LogRegularModels.spanIn R (π R) = Desingularization.LogRegularModels.spanIn R {p} := by rw [hp, spanIn_spanIn]
    exact ⟨hgR, n, by rw [← hsp]; exact hn⟩
  have hpR : p ∈ R := hπR (by rw [hp]; exact subset_spanIn _ _ rfl)
  exact hL.monoUnit K R hR τ (LogCharts.laurentMonomial c.e a₀) p hτ (preservesCoeffs_of_isLogTranslation hL hR c τ hτ ht) hgR (Units.ne_zero _)
    (hasCoeffsIn_spanIn_of_mapsToUnitMultiple hsc) hpR hp0 hgrad

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
