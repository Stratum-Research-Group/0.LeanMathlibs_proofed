import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_mem_adjoinElement (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (g : P.R[X]) : evalAtElement P T g ∈ adjoinElement P.R T :=
  CubeVariety.eval₂_mem_adjoinElement P.R T g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftSupport_mem_spec_adjoin (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T)
    (t : UntiltField V P.ξ) {A : Subalgebra k K'} (hA : P.R ∈ spec A) : extensionSubalgebra P T hT t ∈ spec (adjoinElement A T) := by
  have hAR : A ≤ P.R := (hB.spec_iff.1 hA).2.1
  refine hB.spec_iff.2 ⟨isLocalSubalgebra_liftSupport P T hT t, ?_, ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro x (⟨a, ha, rfl⟩ | hx)
    · exact algebraMap_mem_extensionSubalgebra P T hT t (hAR ha)
    · rw [Set.mem_singleton_iff.1 hx]; exact element_mem_extensionSubalgebra P T hT t
  · intro x hx
    obtain ⟨y, rfl⟩ := mem_extensionSubalgebra_iff.mp hx
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalNonvanishingSubmonoid P t) y
    have hι := evalAtElement_eq_mul_liftEvalAtElement_mk P T hT t f s
    obtain ⟨d₁, hd₁A, hd₁u, h₁⟩ := CubeVariety.exists_isUnitIn_mul_mem_adjoinElement hB le_rfl hA T (evalAtElement_mem_adjoinElement P T f)
    obtain ⟨d₂, hd₂A, hd₂u, h₂⟩ := CubeVariety.exists_isUnitIn_mul_mem_adjoinElement hB le_rfl hA T (evalAtElement_mem_adjoinElement P T (s : P.R[X]))
    have hsu : IsUnitIn (extensionSubalgebra P T hT t) (evalAtElement P T s) :=
      isUnitIn_liftSupport_of_liftSpecialization_ne_zero (polynomialMap_mem_liftSupport P T hT t _) (by rw [liftSpecialization_polynomialMap]; exact mem_evalNonvanishingSubmonoid_iff.mp s.2)
    refine ⟨algebraMap K' K'' d₂ * (algebraMap K' K'' d₁ * evalAtElement P T f),
      (adjoinElement A T).mul_mem (CubeVariety.mapToExtensionField_le_adjoinElement A T (CubeVariety.algebraMap_mem_mapToExtensionField hd₂A)) h₁,
      algebraMap K' K'' d₁ * (algebraMap K' K'' d₂ * evalAtElement P T s),
      (adjoinElement A T).mul_mem (CubeVariety.mapToExtensionField_le_adjoinElement A T (CubeVariety.algebraMap_mem_mapToExtensionField hd₁A)) h₂,
      CubeVariety.isUnitIn_mul (isUnitIn_liftSupport_algebraMap P T hT t hd₁u) (CubeVariety.isUnitIn_mul (isUnitIn_liftSupport_algebraMap P T hT t hd₂u) hsu), ?_⟩
    have h1 : algebraMap K' K'' d₁ ≠ 0 := (isUnitIn_liftSupport_algebraMap P T hT t hd₁u).2.1
    have h2 : algebraMap K' K'' d₂ ≠ 0 := (isUnitIn_liftSupport_algebraMap P T hT t hd₂u).2.1
    have h3 : evalAtElement P T s ≠ 0 := hsu.2.1
    simp only at hι ⊢
    rw [hι]
    field_simp
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftSupport_mem_cube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T)
    {t : UntiltField V P.ξ} (ht : t ≠ 0) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (hPX : P.R ∈ F.X) (h1 : (1 : K') ∈ F.π P.R)
    (hadj : IntermediateField.adjoin K' {T} = ⊤) (c₀ : ℕ) : extensionSubalgebra P T hT t ∈ cube F.X F.π c₀ T := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := F.var
  have hPX' := hPX
  rw [hXe] at hPX'
  simp only [Set.mem_iUnion] at hPX'
  obtain ⟨A, hAs, hPA⟩ := hPX'
  have hAX : spec A ⊆ F.X := hXe ▸ Set.subset_biUnion_of_mem hAs
  have hRs := liftSupport_mem_spec_adjoin hB P T hT t hPA
  have htA : extensionSubalgebra P T hT t ∈ productAffineLine F.X T := ⟨A, hch A hAs, hAX, hRs⟩
  have hN : IsNormal (extensionSubalgebra P T hT t) := (hB.pt ⟨adjoinElement A T, CubeVariety.isNormalAffineChart_adjoinElement (hch A hAs) hT hadj, hRs⟩).2.1
  have hdown := comapBase_extensionSubalgebra P T hT t
  have hpu : pullToExtension F.X (idealPow F.π c₀) (extensionSubalgebra P T hT t) ⊆ (extensionSubalgebra P T hT t : Set K'') := by
    apply spanIn_subset
    rintro _ ⟨f, ⟨R₀, hR₀, hd, hf⟩, rfl⟩
    have hfR₀ : f ∈ R₀ := idealPow_subset (subset_of_isCoherentIdeal F.var F.idl R₀ hR₀) c₀ hf
    have : f ∈ P.R := by rw [← hdown]; exact hd.1 hfR₀
    exact algebraMap_mem_extensionSubalgebra P T hT t this
  have h1pu : (1 : K'') ∈ pullToExtension F.X (idealPow F.π c₀) (extensionSubalgebra P T hT t) := by
    apply Submodule.subset_span
    refine ⟨1, ⟨P.R, hPX, ?_, ?_⟩, map_one _⟩
    · rw [hdown]; exact ⟨le_rfl, subset_rfl⟩
    · show (1 : K') ∈ ((Submodule.span P.R (F.π P.R)) ^ c₀ : Submodule P.R K')
      have := Submodule.pow_mem_pow (Submodule.span P.R (F.π P.R)) (Submodule.subset_span h1) c₀
      simpa using this
  have hJsub : cubeIdeal F.X F.π c₀ T (extensionSubalgebra P T hT t) ⊆ (extensionSubalgebra P T hT t : Set K'') := by
    apply spanIn_subset
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact element_mem_extensionSubalgebra P T hT t
    · exact hpu hx
  have h1J : (1 : K'') ∈ cubeIdeal F.X F.π c₀ T (extensionSubalgebra P T hT t) := Submodule.subset_span (Or.inr h1pu)
  have hadjR : Algebra.adjoin k ((extensionSubalgebra P T hT t : Set K'') ∪
      (fun f => f / 1) '' cubeIdeal F.X F.π c₀ T (extensionSubalgebra P T hT t)) = extensionSubalgebra P T hT t := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · show y / 1 ∈ extensionSubalgebra P T hT t
        rw [div_one]; exact hJsub hy
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hnorm : normalization (extensionSubalgebra P T hT t) = extensionSubalgebra P T hT t := by
    apply le_antisymm
    · exact Algebra.adjoin_le (fun x hx => hN x hx)
    · intro x hx
      apply Algebra.subset_adjoin
      show IsIntegral (extensionSubalgebra P T hT t) x
      exact isIntegral_algebraMap (R := extensionSubalgebra P T hT t) (A := K'') (x := ⟨x, hx⟩)
  refine ⟨⟨extensionSubalgebra P T hT t, htA, 1, h1J, one_ne_zero, _, rfl, ?_, le_rfl, subset_rfl⟩, ?_⟩
  · rw [hadjR, hnorm]; exact hB.self (isLocalSubalgebra_liftSupport P T hT t)
  · intro x hx
    have hxR := hpu hx
    have hTu := isUnitIn_liftSupport_of_ne_zero P T hT ht
    show x ∈ Submodule.span (extensionSubalgebra P T hT t) {T}
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨x * T⁻¹, (extensionSubalgebra P T hT t).mul_mem hxR hTu.2.2⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show x * T⁻¹ * T = x
    rw [inv_mul_cancel_right₀ hTu.2.1]
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
