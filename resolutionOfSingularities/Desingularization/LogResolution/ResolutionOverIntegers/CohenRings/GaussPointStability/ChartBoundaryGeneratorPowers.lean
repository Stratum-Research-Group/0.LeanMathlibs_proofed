import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartBoundaryGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_chartBoundaryGenerator_pow_mul_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X)
    {χ : K'} (hχ : IsLaurentMonomial c X'.v χ) : ∃ n : ℕ, chartBoundaryGenerator (K' := K') c ^ n * χ ∈ A := by
  have hpA := chartBoundaryGenerator_mem_of_le (K' := K') c hcA
  have hp0 := chartBoundaryGenerator_ne_zero (K' := K') hB c
  rw [← hB.mem_away hpA hp0, hB.mem_local]
  intro R hR
  rw [(hB.away_chart hA hpA hp0).2] at hR
  obtain ⟨hRA, hu⟩ := hR
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hxR : ∀ i, algebraMap K K' (coordinate c i) ∈ R :=
    fun i => hAR (hcA (Subalgebra.mem_map.2 ⟨_, coordinate_mem_subalgebra c i, rfl⟩))
  have hxu : ∀ i ∈ c.C.xs, IsUnitIn R (algebraMap K K' (coordinate c i)) := by
    intro i hi
    have e : chartBoundaryGenerator (K' := K') c = algebraMap K K' (coordinate c i) * (algebraMap K K' (coordinate c i) ^ (c.C.α i - 1) *
        ∏ j ∈ Finset.univ.erase i, algebraMap K K' (coordinate c j) ^ c.C.α j) := by
      rw [chartBoundaryGenerator_eq_prod_coordinate_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
      congr 2
      have := c.C.α_pos i hi
      omega
    rw [e] at hu
    exact ((isUnitIn_mul_iff (hxR i) (mul_mem (pow_mem (hxR i) _)
      (prod_mem fun j _ => pow_mem (hxR j) _))).1 hu).1
  have hvu : ∀ j, IsUnitIn R (X'.v j) := isUnitIn_var_of_isUnitIn_chartBoundaryGenerator hB hPt hM c hcA hAX hRA hu
  obtain ⟨a, b, ha0, rfl⟩ := hχ
  refine mul_mem (prod_mem fun i _ => ?_) (prod_mem fun j _ => zpow_mem_of_mem_of_inv_mem (hvu j).1 (hvu j).2.2 _)
  by_cases hi : i ∈ c.C.xs
  · exact zpow_mem_of_mem_of_inv_mem (hxu i hi).1 (hxu i hi).2.2 _
  · rw [ha0 i hi, zpow_zero]; exact one_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_mem_ideal_span_of_mem_spanIn {A : Subalgebra k K'} {T : Set K'} (hTA : T ⊆ A) {z : K'} (hz : z ∈ spanIn A T) :
    ∃ hzA : z ∈ A, (⟨z, hzA⟩ : A) ∈ Ideal.span {t : A | (t : K') ∈ T} := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨hTA hx, Ideal.subset_span hx⟩
  | zero => exact ⟨zero_mem _, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxA, hxI⟩ := hx
    obtain ⟨hyA, hyI⟩ := hy
    exact ⟨add_mem hxA hyA, add_mem hxI hyI⟩
  | smul a x _ hx =>
    obtain ⟨hxA, hxI⟩ := hx
    refine ⟨by rw [Subalgebra.smul_def]; exact mul_mem a.2 hxA, ?_⟩
    have := Ideal.mul_mem_left _ a hxI
    convert this using 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.mem_spanIn_of_mem_ideal_span {A : Subalgebra k K'} {T : Set K'} {z : A}
    (hz : z ∈ Ideal.span {t : A | (t : K') ∈ T}) : (z : K') ∈ spanIn A T := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem (Submodule.span A T)
  | add x y _ _ hx hy => exact (Submodule.span A T).add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem (Submodule.span A T) a hx
    rw [Subalgebra.smul_def] at this
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_chartBoundaryGenerator_pow_mem_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X) {J : IdealSheaf k K'}
    (hJ : IsCosupportedIn X'.F.X J (pullback X'.F.X X'.F.π)) {T : Set K'} (hTA : T ⊆ A)
    (hJT : ∀ R' ∈ spec A, J R' = spanIn R' T) : ∃ M : ℕ, chartBoundaryGenerator (K' := K') c ^ M ∈ spanIn A T := by
  have hpA := chartBoundaryGenerator_mem_of_le (K' := K') c hcA
  set I : Ideal A := Ideal.span {t : A | (t : K') ∈ T}
  have hrad : (⟨chartBoundaryGenerator (K' := K') c, hpA⟩ : A) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    have hR' : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
    have hπ : chartBoundaryGenerator (K' := K') c ∈ pullback X'.F.X X'.F.π (localizationAt A P) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq X'.F X'.F.idl (hAX hR')]
      exact chartBoundaryGenerator_mem_boundaryIdeal hB hPt hM c hcA hAX hR'
    obtain ⟨-, n, hn⟩ := hJ _ (hAX hR') hπ
    rw [hJT _ hR', spanIn, spanIn, Submodule.span_eq] at hn
    obtain ⟨b, hbA, hbu, hb⟩ := (hB.span_loc (hB.spec_iff.1 hR').2).1 hn
    obtain ⟨hzA, hzI⟩ := exists_mem_ideal_span_of_mem_spanIn hTA hb
    have hbP : (⟨b, hbA⟩ : A) ∉ P := by
      intro hbP
      obtain ⟨a', b', hb', e⟩ := (mem_localizationAt hP).1 hbu.2.2
      apply hb'
      have hb0 : (b' : K') ≠ 0 := coe_ne_zero_of_not_mem hb'
      have e' : (b' : A) = ⟨b, hbA⟩ * a' := Subtype.ext (by
        change (b' : K') = b * (a' : K')
        have h1 : b * ((a' : K') / b') = 1 := by rw [← e]; exact mul_inv_cancel₀ hbu.2.1
        rw [mul_div_assoc', div_eq_one_iff_eq hb0] at h1
        exact h1.symm)
      rw [e']
      exact Ideal.mul_mem_right a' P hbP
    have hmem : (⟨b, hbA⟩ : A) * (⟨chartBoundaryGenerator (K' := K') c, hpA⟩ : A) ^ n ∈ P := by
      apply hIP
      convert hzI using 1
    exact hP.mem_of_pow_mem n ((hP.mem_or_mem hmem).resolve_left hbP)
  obtain ⟨M, hMI⟩ := hrad
  refine ⟨M, ?_⟩
  have := mem_spanIn_of_mem_ideal_span hMI
  simpa using this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
