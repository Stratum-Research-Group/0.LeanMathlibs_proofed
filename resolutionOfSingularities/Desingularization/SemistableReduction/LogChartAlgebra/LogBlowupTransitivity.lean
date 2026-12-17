import Desingularization.SemistableReduction.LogChartAlgebra.CoeffStablePullback
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace IntegralUnitSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ Desingularization.LogRegularModels.spanIn R Y) : Desingularization.LogRegularModels.spanIn R X ⊆ Desingularization.LogRegularModels.spanIn R Y := by
  intro x hx
  have h1 := spanIn_mono (R := R) h hx
  rwa [spanIn_spanIn_of_le (le_refl R) Y] at h1

theorem isMonomialIdeal_closure_mulIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hGC : ExistsLogChartNearPoint k)
    (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) (hCS : LogChartSaturatedExtension k) (hML : TaylorStableIdealMonomial k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k)
    (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) {Xs V : Desingularization.LogRegularModels.Model k K} {π₀ J J' : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety Xs) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal Xs π₀)
    (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hVX : LiesOver V Xs) (hgood : ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback Xs π₀) R)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hJm : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback Xs π₀) J R) (hV1 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup V J))
    (hJ'm : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback Xs π₀) J' R) (d₀ : ℕ) {R : Subalgebra k K} (hR : R ∈ V) :
    Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback Xs π₀) (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup V J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀) J')) R := by
  classical
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := hV.pt hVv hR
  have hRpt : IsPoint R := ⟨A₁, hA₁, hRA₁⟩
  obtain ⟨-, -, -, hRnoeth, -⟩ := hB.pt hRpt
  let lc : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback Xs π₀ R) := (hgood R hR).some
  have hπV : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback Xs π₀) := (hI.pull_idl hX (isOpenIn_self hV hVv) hVX hπ₀).1
  have hπR : Desingularization.LogRegularModels.pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨S, hSf, hSA, -, hSR⟩ := hπV A₁ hA₁ hA₁V
  obtain ⟨s₀, hs₀A, hs₀u, a₀, hLC⟩ := hGC K (Desingularization.LogRegularModels.pullback Xs π₀) A₁ R hA₁ hRA₁ ⟨S, hSf, hSA, hSR⟩ lc
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A₁ s₀) := by
    rw [(hB.away_chart hA₁ hs₀A hs₀u.2.1).2]; exact ⟨hRA₁, hs₀u⟩
  have hRloc : IsLocalizationOf (away A₁ s₀) R := (hB.spec_iff.mp hRA').2
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorExistsUnique K (Desingularization.LogRegularModels.pullback Xs π₀) (away A₁ s₀) lc.r lc.c lc.d lc.e lc.Q lc.y lc.W a₀ hLC).1 1
  have hτA' := hτA (away A₁ s₀).one_mem
  have hτR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) :=
    hasCoeffsIn_of_isLocalizationOf hRloc (fun p hp n => hRloc.1 (hτA' p hp n)) hτ.1
  have hJR := hJm R hR
  obtain ⟨hJRR, hJRspan, -⟩ := hI.at_pt (isOpenIn_self hV hVv) hJ hR
  let Se : Set K := {x | x ∈ J R ∧ ∃ a ∈ lc.Q, x = laurentMonomial lc.e a}
  have hSe : J R = Desingularization.LogRegularModels.spanIn R Se := by
    apply le_antisymm (α := Set K)
    · intro x hx
      rw [hJR] at hx
      refine spanIn_subset_of_subset_spanIn (fun m hm => ?_) hx
      obtain ⟨a, haQ, hu⟩ := hMonomialDivUnitTimesMonomial K (Desingularization.LogRegularModels.pullback Xs π₀) R hRpt lc m hm.2
      have hm0 : m ≠ 0 := hm.2.2.1
      have hea : laurentMonomial lc.e a ∈ J R := by
        have e1 : laurentMonomial lc.e a = (m / laurentMonomial lc.e a)⁻¹ * m := by
          rw [inv_div, div_mul_cancel₀ _ hm0]
        rw [e1, ← hJRspan]
        have : (m / laurentMonomial lc.e a)⁻¹ * m = (⟨_, hu.2.2⟩ : R) • m := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm.1)
      have e2 : m = (⟨_, hu.1⟩ : R) • laurentMonomial lc.e a := by
        rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ _ (ConeMonomials.laurentMonomial_ne_zero _ _)]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hea, a, haQ, rfl⟩)
    · rw [← hJRspan]; exact spanIn_mono fun x hx => hx.1
  obtain ⟨T, hTSe, hTf, hTspan⟩ := hB.fin_span (A := R) (S := Se) hRnoeth (fun x hx => hJRR hx.1)
  have hJRT : J R = Desingularization.LogRegularModels.spanIn R T := by rw [hSe]; exact hTspan.symm
  let ex : K → (Fin lc.r → ℤ) := fun t => if h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a then h.choose else 0
  have hex : ∀ t ∈ T, ex t ∈ lc.Q ∧ t = laurentMonomial lc.e (ex t) := by
    intro t ht
    have h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a := (hTSe ht).2
    simp only [ex, dif_pos h]; exact h.choose_spec
  have hτR' : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V J, R ≤ R' → ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
    intro R' hR' hRR'
    obtain ⟨s, hs, -, hsR'⟩ := (hN.at_pt hVv hJ hR hJRT).mp ⟨hR', hRR'⟩
    exact hasCoeffsIn_of_mem_spec_normalizedBlowupChart hB hCS hLC hRA' τ hτ hτA' hTf ex hex hs hsR'
  let I := Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup V J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀) J') R
  have hstab : ∀ f ∈ I, HasCoeffsIn I (τ f) := by
    intro f hf n
    refine ⟨hτR f hf.1 n, fun R' hR' hRR' => ?_⟩
    exact isCoeffStable_mulIdeal_powIdeal hB hV hI hTaylorPreservesMonomialDivisor hMonoidMonomialsAreMonomial hX hπ₀ hVv hVX hJ hV1 hJ'm hR hRpt lc τ hτ.1 (fun i => Sum.inl i) hτ.2.1
      (fun t ht => ⟨ex t, (hex t ht).2⟩) hJRT d₀ hR' hRR' (hτR' R' hR' hRR') f (hf.2 R' hR' hRR') n
  have hIdealSubsetRing : I ⊆ R := fun f hf => hf.1
  have hIspan : Desingularization.LogRegularModels.spanIn R I = I := by
    apply le_antisymm (α := Set K) _ (subset_spanIn I)
    intro x hx
    have hx' : x ∈ Submodule.span R I := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      exact ⟨R.add_mem hy.1 hz.1, fun R' h1 h2 => Submodule.add_mem _ (hy.2 R' h1 h2) (hz.2 R' h1 h2)⟩
    | smul r y _ hy =>
      refine ⟨?_, fun R' h1 h2 => ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy.1
      · have : (r • y : K) = (⟨(r : K), h2 r.2⟩ : R') • y := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ (hy.2 R' h1 h2)
  have hML' := hML K (Desingularization.LogRegularModels.pullback Xs π₀) R hRpt lc τ I hτ.1
    (show IsLogTranslation lc 1 τ from ⟨hτ.2.1, hτ.2.2.1, hτ.2.2.2⟩) hIdealSubsetRing hIspan hstab
  show I = Desingularization.LogRegularModels.spanIn R (I ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback Xs π₀) R)
  apply le_antisymm (α := Set K)
  · intro x hx
    rw [hML'] at hx
    refine spanIn_mono (Y := I ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback Xs π₀) R) ?_ hx
    rintro m ⟨hm, a, ha, rfl⟩
    refine ⟨hm, ?_⟩
    exact (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback Xs π₀) R hRpt hπR lc a ha).1
  · intro x hx
    rw [← hIspan]
    exact spanIn_mono Set.inter_subset_left hx

end IntegralUnitSeries

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries in
theorem logBlowupTransitive (k : Type*) [Field k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) (hGC : ExistsLogChartNearPoint k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) (hCS : LogChartSaturatedExtension k)
    (hML : TaylorStableIdealMonomial k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) : LogBlowupTransitive k := by
  intro K _ _ Xs π₀ V V₁ V₂ hGS h1 h2
  obtain ⟨hX, hπ₀, hVv, hVX, hgood⟩ := hGS
  obtain ⟨J, hJ, hJm, rfl⟩ := h1
  obtain ⟨J', hJ', hJ'm, rfl⟩ := h2
  obtain ⟨hV1, hV1mod, -, -⟩ := hN.var hVv hJ
  obtain ⟨d₀, hd⟩ := hBC hVv hJ hJ'
  have hnbl := (hd d₀ le_rfl).2
  have hpJ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback V J) := (hI.pull_idl hVv (isOpenIn_self hV hV1) hV1mod.1 hJ).1
  have hI₁ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup V J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀) J') :=
    (hI.ops ((hI.ops hpJ hpJ).2.2.1 d₀) hJ').1
  exact ⟨Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup V J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback V J) d₀) J'), (hCG hVv hV1 hI₁).1,
    fun R hR => isMonomialIdeal_closure_mulIdeal_powIdeal hB hV hI hN hGC hLogChartTaylorExistsUnique hCS hML hMonomialDivUnitTimesMonomial hTaylorPreservesMonomialDivisor hMonoidMonomialsAreMonomial hX hπ₀ hVv hVX hgood hJ hJm hV1 hJ'm d₀ hR,
    hnbl.symm⟩
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
