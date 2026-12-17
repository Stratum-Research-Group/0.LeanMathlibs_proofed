import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isGoodBoundaryPoint_of_mem_normalizedBlowup (hB : ChartAxioms k) (hVr : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hM : ChartMonomialExpansionProperties k) (hG : ChartPointGoodAndSncIffFree k)
    (hSaturatedToricChart : ToricChartOfSaturatedExtension k) (hSR : IsRegularLocalRingOfSnc k) {p : ℕ} (hp : p.Prime) (hpu : ¬ IsUnit (p : k))
    {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {V : PointSpace k K} {J : IdealSheaf k K}
    (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J) (hmono : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D J R) (hcos : IsCosupportedIn V J π)
    (hgood : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsGoodBoundaryPoint p π D R)
    (hπ : ∀ R ∈ V, ∀ R₁ : Subalgebra k K, IsLocalSubalgebra R₁ → Dominates R₁ R → π R₁ = spanIn R₁ (π R))
    (hJsp : ∀ R ∈ V, spanIn R (J R) = J R)
    {R A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}
    (hR : R ∈ V) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β)
    (hαN : unitMonomial e α ∈ nonUnitsIn R) (hcent : ∀ q ∈ Q, q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ normalizedBlowup V J) (hdom : Dominates R₁ R) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsGoodBoundaryPoint p π D R₁ ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogRegularWithDivisorsPrincipal π D R₁ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R' hR' => hVr.pt hVv hR'⟩
  obtain ⟨f, hfA, hfU, hfV⟩ := hVr.basis hVV hR hA hRA
  obtain ⟨hA₁, hsp₁⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA₁ : R ∈ spec (away A f) := by rw [hsp₁]; exact ⟨hRA, hfU⟩
  obtain ⟨T₁⟩ := nonempty_toricAdicChart_away hB T hfA hfU.2.1
  have hptR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hnoeth : IsNoetherianRing R := (hB.pt hptR).2.2.2.1
  obtain ⟨Γ, hΓf, hΓQ, hJΓ, q₁, hq₁, Nn, hNq⟩ :=
    exists_finite_unitMonomial_spanIn_eq hB hM hp hpu T hRA hαN hbd hcent (hmono R hR) (hcos R hR) (hJsp R hR) hnoeth
  obtain ⟨S₀, hS₀f, -, -, hS₀gen⟩ := hJ (away A f) hA₁ hfV
  have hSf : (unitMonomial e '' Γ).Finite := hΓf.image _
  have heq : spanIn R S₀ = spanIn R (unitMonomial e '' Γ) := by rw [← hS₀gen R hRA₁, hJΓ]
  obtain ⟨g, hgA, hgU, hgsp⟩ := exists_isUnitIn_spanIn_eq_on_spec_away hB hRA₁ hS₀f hSf heq
  obtain ⟨hA₂, hsp₂⟩ := hB.away_chart hA₁ hgA hgU.2.1
  have hRA₂ : R ∈ spec (away (away A f) g) := by rw [hsp₂]; exact ⟨hRA₁, hgU⟩
  obtain ⟨T₂⟩ := nonempty_toricAdicChart_away hB T₁ hgA hgU.2.1
  have hA₂A₁ : ∀ R', R' ∈ spec (away (away A f) g) → R' ∈ spec (away A f) := fun R' h => by
    rw [hsp₂] at h; exact h.1
  have hA₂A : ∀ R', R' ∈ spec (away (away A f) g) → R' ∈ spec A := fun R' h => by
    have h1 := hA₂A₁ R' h; rw [hsp₁] at h1; exact h1.1
  have hA₂V : spec (away (away A f) g) ⊆ V := fun R' h => hfV (hA₂A₁ R' h)
  have hbd₂ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D (away (away A f) g) e α β := fun R' h => hbd R' (hA₂A R' h)
  have hQA₂ : ∀ q ∈ Q, unitMonomial e q ∈ away (away A f) g := fun q hq => unitMonomial_mem_of_toricAdicChart T₂ hq
  have hSA₂ : unitMonomial e '' Γ ⊆ away (away A f) g := by
    rintro _ ⟨q, hq, rfl⟩; exact hQA₂ q (hΓQ hq)
  have hgen : IsGeneratedOn (away (away A f) g) J (unitMonomial e '' Γ) :=
    ⟨hSA₂, fun R' hR' => by rw [hS₀gen R' (hA₂A₁ R' hR'), hgsp R' hR']⟩
  have hA₂R₁ : away (away A f) g ≤ R₁ := ((hB.spec_iff.1 hRA₂).2.1).trans hdom.1
  obtain ⟨_, ⟨q₀, hq₀Γ, rfl⟩, -, hR₁s⟩ := (hN.charts hVv hA₂V hgen).1 ⟨hR₁, hA₂R₁⟩
  have hq₀ : q₀ ∈ Q := hΓQ hq₀Γ
  have hU : ∀ R' ∈ spec (away (away A f) g), IsUnitIn R' (unitMonomial e α) → IsRegularLocalRing R' := by
    intro R' hR' hu
    obtain ⟨hpt, h | ⟨A'', r'', Q'', e'', α'', β'', -, hR'A'', -, hbd'', hαN''⟩⟩ := hgood R' (hA₂V hR')
    · exact hSR K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R' hpt h.2.1
    · exfalso
      have h1 : π R' = spanIn R' {unitMonomial e α} := (hbd₂ R' hR').1
      have h2 : π R' = spanIn R' {unitMonomial e'' α''} := (hbd'' R' hR'A'').1
      have hmem : unitMonomial e α ∈ spanIn R' {unitMonomial e'' α''} := by
        rw [← h2, h1]; exact Submodule.subset_span rfl
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      have h3 : unitMonomial e α = unitMonomial e'' α'' * (c : K) := by
        rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_comm]
      have h4 := mul_mem_nonUnitsIn hαN'' c.2
      rw [← h3] at h4
      exact h4.2 hu
  have hcov := exists_eq_add_zsmul_of_mem_saturation_monoidAdjoinDifferences T.toric hΓQ T.αmem hq₀
  have hneg := exists_neg_eq_add_zsmul_of_nsmul_sub_mem (q₀ := q₀) hq₁ hNq
  obtain ⟨hA'c, hnorm, ⟨T'⟩, -⟩ := hSaturatedToricChart K (away (away A f) g) p Q e α β hp hpu hA₂ T₂ hU
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀)) q₀ (isToric_saturation_monoidAdjoinDifferences T.toric hΓf q₀) (le_saturation_monoidAdjoinDifferences Q Γ q₀) hq₀ hcov hneg
    (Algebra.adjoin k (((away (away A f) g : Subalgebra k K) : Set K) ∪
      {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q})) rfl
  rw [normalizedBlowupChart_unitMonomial_eq_adjoin hQA₂ hΓQ q₀ hnorm] at hR₁s
  have hle : away (away A f) g ≤ Algebra.adjoin k (((away (away A f) g : Subalgebra k K) : Set K) ∪
      {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hbd' := isBoundaryCompatibleChart_adjoin_unitMonomial (D := D) hB hle rfl hQA₂ T.αmem T.βint.1 hq₀ hcov hneg
    (fun R' hR' R'' hR'' hd => hπ R'' (hA₂V hR'') R' (hB.spec_iff.1 hR').1 hd) hbd₂
  have hαN₁ : unitMonomial e α ∈ nonUnitsIn R₁ := hdom.2 hαN
  exact ⟨⟨⟨_, hA'c, hR₁s⟩, Or.inr ⟨_, r, _, e, α, β, hA'c, hR₁s, ⟨T'⟩, hbd', hαN₁⟩⟩,
    (hG K π D _ p _ e α β hp hpu T' hbd' R₁ hR₁s hαN₁).1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
