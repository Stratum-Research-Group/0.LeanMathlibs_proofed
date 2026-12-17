import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace IntegralUnitSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R S₀ R' : Subalgebra k K}
    (hR : R ∈ W) (hS₀ : S₀ ∈ W) (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R') (hd : Desingularization.LogRegularModels.Dominates R' S₀) : R ≤ S₀ := by
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  have hAR : IsLocalizationOf A R := (hB.spec_iff.mp hRA).2
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hB.centre hR'l (le_trans hAR.1 hRR')
  have h1 : R₁ = S₀ := hV.dom_eq hW (hAW hR₁A) hS₀ hR'l hd₁ hd
  subst h1
  exact le_of_isLocalizationOf_of_dominates hAR hRR' (hB.spec_iff.mp hR₁A).2.1 hd₁

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) : Desingularization.LogRegularModels.spanIn R X ⊆ Desingularization.LogRegularModels.spanIn R' X := by
  rw [← spanIn_spanIn_of_le h X]; exact subset_spanIn _

theorem pullback_subset (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) {R : Subalgebra k K} : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := by
  refine spanIn_subset_of_subset ?_
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 ((hI.at_pt (isOpenIn_self hV hX) hπ₀ hR₀).1 hf)

theorem pullback_subset_of_le_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (hVX : LiesOver V X) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R')
    (hR₀ : R₀ ∈ V) (hd : Desingularization.LogRegularModels.Dominates R' R₀) : Desingularization.LogRegularModels.pullback X π₀ R ⊆ Desingularization.LogRegularModels.pullback X π₀ R' := by
  obtain ⟨R₀₀, hR₀₀, hd₀⟩ := hVX R₀ hR₀
  have hd' := dominates_trans hd hd₀
  have hG : {f | ∃ S ∈ X, Desingularization.LogRegularModels.Dominates R S ∧ f ∈ π₀ S} ⊆ Desingularization.LogRegularModels.pullback X π₀ R' := by
    rintro f ⟨S, hS, hdS, hf⟩
    have hle : S ≤ R₀₀ := le_of_le_of_dominates hB hV hX hS hR₀₀ (le_trans hdS.1 hRR') hR'l hd'
    have hf' : f ∈ π₀ R₀₀ := by
      rw [hI.gen hX hπ₀ hS hR₀₀ hle]; exact subset_spanIn _ hf
    exact subset_spanIn _ ⟨R₀₀, hR₀₀, hd', hf'⟩
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 : Desingularization.LogRegularModels.spanIn R' {f | ∃ S ∈ X, Desingularization.LogRegularModels.Dominates R S ∧ f ∈ π₀ S} ⊆ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback X π₀ R') :=
    spanIn_mono hG
  have h3 : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback X π₀ R') = Desingularization.LogRegularModels.pullback X π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2 h1

theorem spanIn_pullback_subset_of_le_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {Xs V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety Xs) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal Xs π₀) (hVX : LiesOver V Xs) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R')
    (hR'l : IsLocalSubalgebra R') (hR₀ : R₀ ∈ V) (hd : Desingularization.LogRegularModels.Dominates R' R₀) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback Xs π₀ R) ⊆ Desingularization.LogRegularModels.pullback Xs π₀ R' := by
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 := spanIn_mono (R := R') (pullback_subset_of_le_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd) h1
  have h3 : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback Xs π₀ R') = Desingularization.LogRegularModels.pullback Xs π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2

theorem isCoeffStable_mulIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k)
    {Xs V : Desingularization.LogRegularModels.Model k K} {π₀ J J' : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety Xs) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal Xs π₀) (hVv : Desingularization.LogRegularModels.IsNormalVariety V)
    (hVX : LiesOver V Xs) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hV1 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup V J))
    (hJ'm : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback Xs π₀) J' R)
    {R : Subalgebra k K} (hR : R ∈ V) (hRpt : IsPoint R) (lc : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback Xs π₀ R))
    {σ : Type} [Finite σ] (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (v : Fin lc.r → σ) (he : ∀ i, τ (lc.e i) = C (lc.e i : K) * (1 + C 1 * X (v i)))
    {T : Set K} (hT : ∀ t ∈ T, ∃ a, t = laurentMonomial lc.e a) (hJRT : J R = Desingularization.LogRegularModels.spanIn R T)
    (d₀ : ℕ) {R' : Subalgebra k K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hRR' : R ≤ R')
    (hτR' : ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x)) :
    IsCoeffStable τ (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀) J' R') := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR'
  have hR'pt : IsPoint R' := by obtain ⟨A, hA, h, -⟩ := hV.pt hV1 hR'; exact ⟨A, hA, h⟩
  have hR'l : IsLocalSubalgebra R' := (hB.pt hR'pt).1
  have hRR₀ : R ≤ R₀ := le_of_le_of_dominates hB hV hVv hR hR₀ hRR' hR'l hd
  have hpull : Desingularization.LogRegularModels.pullback V J R' = Desingularization.LogRegularModels.spanIn R' T := by
    rw [hI.pull_at hVv hR₀ hR'l hd, hI.gen hVv hJ hR hR₀ hRR₀, hJRT, spanIn_spanIn_of_le hRR₀,
      spanIn_spanIn_of_le hd.1]
  have hPs : IsCoeffStable τ (Desingularization.LogRegularModels.spanIn R' T) := by
    refine isCoeffStable_spanIn hτR' fun t ht => ?_
    obtain ⟨a, rfl⟩ := hT t ht
    exact fun n => spanIn_mono (Set.singleton_subset_iff.mpr ht) (hasCoeffsIn_spanIn_singleton (isMulIntegralUnitSeries_laurentMonomial lc.e v he a) R' n)
  have hpow : IsCoeffStable τ (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀ R') := by
    show IsCoeffStable τ (((Submodule.span R' (Desingularization.LogRegularModels.pullback V J R')) ^ d₀ : Submodule R' K) : Set K)
    refine isCoeffStable_pow hτR' _ ?_ d₀
    show IsCoeffStable τ (Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback V J R'))
    rw [hpull, spanIn_spanIn_of_le le_rfl]; exact hPs
  have hπR : Desingularization.LogRegularModels.pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨b₀, hb₀Q, -, hrad⟩ := lc.bdry
  have hgR : laurentMonomial lc.e b₀ ∈ R := ((hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback Xs π₀) R hRpt hπR lc b₀ hb₀Q).1).1
  have hgrad : laurentMonomial lc.e b₀ ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback Xs π₀ R) := by
    rw [hrad]
    exact ⟨hgR, 1, by rw [pow_one]; exact subset_spanIn _ rfl⟩
  obtain ⟨n, hn⟩ := hgrad.2
  have hn' : laurentMonomial lc.e b₀ ^ n ∈ Desingularization.LogRegularModels.pullback Xs π₀ R' := spanIn_pullback_subset_of_le_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd hn
  have hJ' : IsCoeffStable τ (J' R') := by
    rw [hJ'm R' hR']
    refine isCoeffStable_spanIn hτR' fun m hm => ?_
    have hm' := hm.2
    obtain ⟨n', hn''⟩ := (hm'.2.2 hn').2
    have key := hTaylorPreservesMonomialDivisor K R' hR'pt τ (laurentMonomial lc.e b₀) m h0 hτR' (hRR' hgR) (ConeMonomials.laurentMonomial_ne_zero _ _)
      (hasCoeffsIn_spanIn_singleton (isMulIntegralUnitSeries_laurentMonomial lc.e v he b₀) R') hm'.1 hm'.2.1
      ⟨hRR' hgR, n * n', by rw [pow_mul]; exact hn''⟩
    exact fun d => spanIn_mono (Set.singleton_subset_iff.mpr hm) (key d)
  exact isCoeffStable_spanIn_mul hτR' hpow hJ'

end IntegralUnitSeries
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
