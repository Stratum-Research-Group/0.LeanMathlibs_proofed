import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_toricAdicChart_normalizedBlowup_of_le {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) (hJ : IsCoherentIdeal V J)
    (hJm : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D J R) (hcs : IsCosupportedIn V J (pullback F.X F.π))
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V)
    {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β)
    (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β) (hαR : unitMonomial e α ∈ nonUnitsIn R)
    (hcen : ∀ q ∈ Q, q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R)
    {R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR' : R' ∈ normalizedBlowup V J) (hRR' : R ≤ R') :
    ∃ (A₄ A' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (Q' : AddSubmonoid (Fin r → ℤ)), R ∈ spec A₄ ∧ R' ∈ spec A' ∧
      Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A₄ Q e α β) ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A' Q' e α β) ∧ Q ≤ Q' ∧
      A' = Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A₄ : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) := by
  classical
  have hB : ChartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hVar : VarietyProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hI : IdealSheafProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p
  have hN : NormalizedBlowupProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p
  obtain ⟨hOK, -, hV, -, hpts⟩ := hG
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by have h := F.p_nonunit; rwa [hOK.1] at h
  have hM := chartMonomialExpansionProperties_powerSeriesBaseRing.{u} p
  have hSaturatedToricChart := toricChartOfSaturatedExtension_powerSeriesBaseRing.{u} p hM
  obtain ⟨B, hBc, hRB, hBV⟩ := hVar.pt hV hR
  obtain ⟨f, hfA, g, hgB, hfR, hgR, hfg⟩ := hB.refine hA hBc hRA hRB
  have hA₁ := hB.away_chart hA hfA hfR.2.1
  have hB₁ := hB.away_chart hBc hgB hgR.2.1
  have hRA₁ : R ∈ spec (away A f) := by rw [hA₁.2]; exact ⟨hRA, hfR⟩
  have hA₁V : spec (away A f) ⊆ V := fun x hx => hBV (by rw [hfg, hB₁.2] at hx; exact hx.1)
  have hA₁A : spec (away A f) ⊆ spec A := fun x hx => by rw [hA₁.2] at hx; exact hx.1
  obtain ⟨T₁⟩ := MonoidAdjoinDifferences.nonempty_toricAdicChart_away hB T hfA hfR.2.1
  have hmA : ∀ q ∈ Q, unitMonomial e q ∈ A := fun q hq => unitMonomial_mem_of_mem T hq
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hRpt : IsChartPoint R := (hpts R hR).1.1
  obtain ⟨-, -, -, hRnoeth, -⟩ := hB.pt hRpt
  have hJR : J R ⊆ R := (hI.at_pt ⟨subset_rfl, fun _ h => hVar.pt hV h⟩ hJ hR).1
  obtain ⟨T₀, hT₀S, hT₀f, hT₀span⟩ :=
    hB.fin_span (A := R) (S := J R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) hRnoeth (fun x hx => hJR hx.1)
  have hJgen : J R = spanIn R T₀ := (hJm R hR).trans hT₀span.symm
  obtain ⟨-, -, hc, -, he, -, -⟩ := hM K A p Q e α β hp hpu T R hRA hαR
  have hβR : unitMonomial e β ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) := by
    rw [(hbd R hRA).2]; exact ⟨hAR (hmA β T.βint.1), 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  have hmono_e : ∀ m ∈ T₀, ∃ a ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e a := by
    intro m hm
    obtain ⟨hmR, hm0, hmrad⟩ := (hT₀S hm).2
    obtain ⟨n, hn⟩ := exists_pow_div_mem_of_mem_radicalIn hm0 hmrad hβR
    exact hc m hmR hm0 ⟨n, by rw [unitMonomial_nsmul]; exact hn⟩
  choose! aa haa uu huu hmu using hmono_e
  set Γ : Set (Fin r → ℤ) := aa '' T₀ with hΓdef
  have hΓf : Γ.Finite := hT₀f.image _
  have hΓQ : Γ ⊆ Q := by rintro _ ⟨m, hm, rfl⟩; exact haa m hm
  set S : Set K := unitMonomial e '' Γ with hSdef
  have hSf : S.Finite := hΓf.image _
  have hJS : J R = spanIn R S := by
    rw [hJgen]; apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset; intro m hm
      rw [hmu m hm]
      exact mul_mem_spanIn (huu m hm).1 (Submodule.subset_span ⟨aa m, ⟨m, hm, rfl⟩, rfl⟩)
    · apply spanIn_subset_spanIn_of_subset; rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      have : unitMonomial e (aa m) = (uu m)⁻¹ * m := by
        rw [eq_inv_mul_iff_mul_eq₀ (huu m hm).2.1]; exact (hmu m hm).symm
      rw [this]; exact mul_mem_spanIn (huu m hm).2.2 (Submodule.subset_span hm)
  obtain ⟨SJ, hSJf, -, -, hSJ⟩ := hJ (away A f) hA₁.1 hA₁V
  obtain ⟨u₁, hu₁A, hu₁U, hu₁⟩ : ∃ u ∈ away A f, IsUnitIn R u ∧ ∀ x ∈ hSJf.toFinset,
      x ∈ spanIn (away (away A f) u) S := by
    apply exists_isUnitIn_forall_away_of_finset (P := fun x B => x ∈ spanIn B S)
    · intro x B B' hBB' hx; exact spanIn_mono_subalgebra hBB' hx
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      have : x ∈ spanIn R S := by rw [← hJS, hSJ R hRA₁]; exact Submodule.subset_span hx
      exact exists_isUnitIn_mem_spanIn_away hB hRA₁ this
  have hA₂ := hB.away_chart hA₁.1 hu₁A hu₁U.2.1
  have hRA₂ : R ∈ spec (away (away A f) u₁) := by rw [hA₂.2]; exact ⟨hRA₁, hu₁U⟩
  obtain ⟨u₂, hu₂A, hu₂U, hu₂⟩ : ∃ u ∈ away (away A f) u₁, IsUnitIn R u ∧ ∀ y ∈ hSf.toFinset,
      y ∈ spanIn (away (away (away A f) u₁) u) SJ := by
    apply exists_isUnitIn_forall_away_of_finset (P := fun y B => y ∈ spanIn B SJ)
    · intro y B B' hBB' hy; exact spanIn_mono_subalgebra hBB' hy
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      have : y ∈ spanIn R SJ := by rw [← hSJ R hRA₁, hJS]; exact Submodule.subset_span hy
      exact exists_isUnitIn_mem_spanIn_away hB hRA₂ this
  set A₃ := away (away (away A f) u₁) u₂ with hA₃def
  have hA₃ := hB.away_chart hA₂.1 hu₂A hu₂U.2.1
  have hRA₃ : R ∈ spec A₃ := by rw [hA₃.2]; exact ⟨hRA₂, hu₂U⟩
  have hA₃A₁ : spec A₃ ⊆ spec (away A f) := fun x hx => by
    rw [hA₃.2] at hx; have := hx.1; rw [hA₂.2] at this; exact this.1
  have hA₃V : spec A₃ ⊆ V := fun x hx => hA₁V (hA₃A₁ hx)
  have hA₁A₃ : away A f ≤ A₃ := (le_away _ u₁).trans (le_away _ u₂)
  have hAA₃ : A ≤ A₃ := (le_away A f).trans hA₁A₃
  obtain ⟨T₂⟩ := MonoidAdjoinDifferences.nonempty_toricAdicChart_away hB T₁ hu₁A hu₁U.2.1
  obtain ⟨T₃⟩ := MonoidAdjoinDifferences.nonempty_toricAdicChart_away hB T₂ hu₂A hu₂U.2.1
  have hgen3 : IsGeneratedOn A₃ J S := by
    refine ⟨?_, fun R₁ hR₁ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩; exact hAA₃ (hmA γ (hΓQ hγ))
    rw [hSJ R₁ (hA₃A₁ hR₁)]
    have hA₃R₁ : A₃ ≤ R₁ := le_of_mem_spec hR₁
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset; intro x hx
      exact spanIn_mono_subalgebra ((le_away _ u₂).trans hA₃R₁) (hu₁ x (hSJf.mem_toFinset.2 hx))
    · apply spanIn_subset_spanIn_of_subset; intro y hy
      exact spanIn_mono_subalgebra hA₃R₁ (hu₂ y (hSf.mem_toFinset.2 hy))
  have hαπ : unitMonomial e α ∈ pullback F.X F.π R := by rw [(hbd R hRA).1]; exact Submodule.subset_span rfl
  obtain ⟨-, N, hNα⟩ := hcs R hR hαπ
  let E : Set (Fin r → ℤ) := {q | q ∈ Q ∧ ∃ γ ∈ Γ, q - γ ∈ Q}
  have hE : IsMonoidIdeal Q E := ⟨fun q hq => hq.1, fun a ha b hb => by
    obtain ⟨γ, hγ, hd⟩ := ha.2
    exact ⟨Q.add_mem ha.1 hb, γ, hγ, by rw [show a + b - γ = (a - γ) + b by abel]; exact Q.add_mem hd hb⟩⟩
  have hSE : spanIn R (J R) ⊆ monomialSpanOfSet R e E := by
    rw [hJS]
    apply spanIn_subset_spanIn_of_subset; apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨γ, hγ, rfl⟩
    exact Submodule.subset_span ⟨γ, ⟨hΓQ hγ, γ, hγ, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
  obtain ⟨b, hbQ, hbU, hbE⟩ := (he E hE (N • α) (Q.nsmul_mem T.αmem N)).1 (by rw [unitMonomial_nsmul]; exact hSE hNα)
  have hb0 : b = 0 := by
    by_contra hb; exact (hcen b hbQ hb).2 hbU
  rw [hb0, add_zero] at hbE
  obtain ⟨γ₁, hγ₁, hγ₁d⟩ := hbE.2
  obtain ⟨_, ⟨j, hjΓ, rfl⟩, -, hR'blc⟩ := (hN.charts hV hA₃V hgen3).1 ⟨hR', (le_of_mem_spec hRA₃).trans hRR'⟩
  have hU₃ : ∀ R₁ ∈ spec A₃, IsUnitIn R₁ (unitMonomial e α) → IsRegularLocalRing R₁ := by
    intro R₁ hR₁ hu
    have hR₁A : R₁ ∈ spec A := hA₁A (hA₃A₁ hR₁)
    have h1 : (1 : K) ∈ pullback F.X F.π R₁ := by
      rw [(hbd R₁ hR₁A).1]
      have : (1 : K) = (unitMonomial e α)⁻¹ * unitMonomial e α := (inv_mul_cancel₀ hu.2.1).symm
      rw [this]; exact mul_mem_spanIn hu.2.2 (Submodule.subset_span rfl)
    obtain ⟨⟨hpt, hC⟩, -⟩ := hpts R₁ (hA₃V hR₁)
    rcases hC with ⟨-, hsnc⟩ | ⟨A'', r'', Q'', e'', α'', β'', -, hR₁A'', -, hbd'', hnu''⟩
    · exact isRegularLocalRingOfSnc_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K _ R₁ hpt hsnc.1
    · exfalso
      rw [(hbd'' R₁ hR₁A'').1] at h1
      exact hnu''.2 (LogRegularLocus.isUnitIn_of_one_mem_spanIn_singleton hnu''.1 h1)
  have hmA₃ : ∀ q ∈ Q, unitMonomial e q ∈ A₃ := fun q hq => hAA₃ (hmA q hq)
  obtain ⟨-, hnorm, ⟨T'⟩, -⟩ := hSaturatedToricChart K A₃ p Q e α β hp hpu hA₃.1 T₃ hU₃
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (MonoidAdjoinDifferences.monoidAdjoinDifferences Q Γ j)) j (MonoidAdjoinDifferences.isToric_saturation_monoidAdjoinDifferences T.toric hΓf j) (MonoidAdjoinDifferences.le_saturation_monoidAdjoinDifferences Q Γ j) (hΓQ hjΓ)
    (MonoidAdjoinDifferences.exists_eq_add_zsmul_of_mem_saturation_monoidAdjoinDifferences T.toric hΓQ T.αmem (hΓQ hjΓ)) (MonoidAdjoinDifferences.exists_neg_eq_add_zsmul_of_nsmul_sub_mem hγ₁ hγ₁d) _ rfl
  rw [MonoidAdjoinDifferences.normalizedBlowupChart_unitMonomial_eq_adjoin hmA₃ hΓQ j hnorm] at hR'blc
  exact ⟨A₃, _, _, hRA₃, hR'blc, ⟨T₃⟩, ⟨T'⟩, MonoidAdjoinDifferences.le_saturation_monoidAdjoinDifferences Q Γ j, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
