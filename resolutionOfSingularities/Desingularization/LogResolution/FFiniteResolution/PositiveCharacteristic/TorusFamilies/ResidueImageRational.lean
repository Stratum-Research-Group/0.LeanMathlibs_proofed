import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionCoeff
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueMap_inv_of_inv_mem {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (x : ξ) (hx : (x : K)⁻¹ ∈ ξ) (h0 : (x : K) ≠ 0) :
    (ρ x)⁻¹ = ρ ⟨(x : K)⁻¹, hx⟩ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul]
  have : x * (⟨(x : K)⁻¹, hx⟩ : ξ) = 1 := Subtype.ext (by simp [h0])
  rw [this, map_one]

theorem isRationalAt_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hRξ : R ≤ ξ)
    {π : IdealSheaf k K} {π' : IdealSheaf k K'} {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hq' : InducesPresentation ξ ρ q q')
    (hrat : IsRationalAt π R q.τ) (hmon : ∀ m' ∈ monomials π' (residueImage ρ R), ∃ m : ξ, (m : K) ∈ monomials π R ∧ ρ m = m') :
    IsRationalAt π' (residueImage ρ R) q'.τ := by
  classical
  obtain ⟨hN, -, -, hc⟩ := hq'
  have hchar : ringExpChar K = ringExpChar K' := (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').symm
  have hp' : 1 < ringExpChar K' := hchar ▸ hrat.1.1
  have htr : ∀ {F : MvPowerSeries (Fin q.N) K} {F' : MvPowerSeries (Fin q'.N) K'}, IsRationalModulo (R : Set K) 0 F →
      (∀ d, ∃ h : coeff (Finsupp.equivMapDomain (finCongr hN) d) F ∈ ξ, coeff d F' = ρ ⟨_, h⟩) →
      IsRationalModulo (residueImage ρ R : Set K') 0 F' := fun hF hFF =>
    RationalScaling.of_coeff_eq_pow_degree_mul_ringHom hRξ (ρ : ξ →+* K') (fun f hf => residueMap_mem_residueImage ρ ⟨f, hRξ hf⟩ hf) (finCongr hN) (residueImage ρ R).one_mem hF
      (fun d => by
        obtain ⟨h, e⟩ := hFF d
        exact ⟨h, by rw [one_pow, one_mul]; exact e⟩)
  refine ⟨⟨hp', fun f hf => hf.1, fun f' hf' => ?_⟩, fun m' hm' => ?_⟩
  · obtain ⟨x, hxR, rfl⟩ := mem_residueImage_iff.mp hf'
    set S' : Set K' := {f | f ∈ residueImage ρ R ∧ IsRationalModulo (residueImage ρ R : Set K') 0 (q'.τ f)}
    let T : Subring K := ((powExpCharClosure (residueImage ρ R) S').comap (ρ : ξ →+* K')).map (ξ.val : ξ →+* K)
    have hle : powExpCharClosure R {f | f ∈ R ∧ IsRationalModulo (R : Set K) 0 (q.τ f)} ≤ T := by
      apply Subring.closure_le.2
      rintro y (⟨g, hg, rfl⟩ | ⟨hyR, hyr⟩)
      · refine Subring.mem_map.2 ⟨(⟨g, hRξ hg⟩ : ξ) ^ ringExpChar K, Subring.mem_comap.2 ?_, by simp⟩
        show ρ ((⟨g, hRξ hg⟩ : ξ) ^ ringExpChar K) ∈ powExpCharClosure (residueImage ρ R) S'
        rw [map_pow, hchar]
        exact pow_ringExpChar_mem_powExpCharClosure (residueMap_mem_residueImage ρ _ hg)
      · refine Subring.mem_map.2 ⟨⟨y, hRξ hyR⟩, Subring.mem_comap.2 ?_, rfl⟩
        exact mem_powExpCharClosure_of_mem ⟨residueMap_mem_residueImage ρ _ hyR, htr hyr (fun d => hc ⟨y, hRξ hyR⟩ d)⟩
    obtain ⟨z, hz, hzx⟩ := Subring.mem_map.1 (hle (hrat.1.2.2 x hxR))
    have : z = x := Subtype.ext hzx
    rw [← this]
    exact Subring.mem_comap.1 hz
  · obtain ⟨m, hmM, rfl⟩ := hmon m' hm'
    obtain ⟨m₁, hu, hr⟩ := hrat.2 m hmM
    have hm0 : ρ m ≠ 0 := hm'.2.1
    have hmξ : IsUnitIn ξ (m : K) := by
      by_contra h
      exact hm0 (residueMap_eq_zero_of_not_isUnitIn hρ h)
    have hm₁0 : m₁ ≠ 0 := fun h0 => hu.2.1 (by rw [h0, div_zero])
    have hm₁ : m₁ = (m : K) * ((m : K) / m₁)⁻¹ := by
      rw [inv_div, mul_div_assoc', mul_comm, mul_div_assoc, div_self hmξ.2.1, mul_one]
    have hu1 : IsUnitIn ξ m₁ := by
      rw [hm₁]; exact isUnitIn_mul hmξ (RationalScaling.isUnitIn_mono hRξ (isUnitIn_inv hu))
    set M₁ : ξ := ⟨m₁, hu1.1⟩ with hM₁
    refine ⟨ρ M₁, ?_, ?_⟩
    · have hρM : ρ M₁ ≠ 0 := residueMap_ne_zero_of_isUnitIn hρ hu1
      have e : ρ m / ρ M₁ = ρ ⟨(m : K) / m₁, hRξ hu.1⟩ := by
        rw [div_eq_iff hρM, ← map_mul]
        congr 1
        apply Subtype.ext
        show (m : K) = (m : K) / m₁ * m₁
        rw [div_mul_cancel₀ _ hm₁0]
      rw [e]
      refine ⟨residueMap_mem_residueImage ρ _ hu.1, residueMap_ne_zero_of_isUnitIn hρ (RationalScaling.isUnitIn_mono hRξ hu), ?_⟩
      rw [residueMap_inv_of_inv_mem ρ _ (hRξ hu.2.2) hu.2.1]
      exact residueMap_mem_residueImage ρ _ hu.2.2
    · refine htr hr fun d => ?_
      obtain ⟨hd, e⟩ := hc M₁ d
      have h1 : coeff (Finsupp.equivMapDomain (finCongr hN) d) (C m₁⁻¹ * q.τ m₁) ∈ ξ := by
        rw [coeff_C_mul]; exact ξ.mul_mem hu1.2.2 hd
      refine ⟨h1, ?_⟩
      have e2 : (⟨_, h1⟩ : ξ) = ⟨m₁⁻¹, hu1.2.2⟩ * ⟨_, hd⟩ := Subtype.ext (coeff_C_mul _ _ _)
      rw [coeff_C_mul, e, e2, map_mul, ← residueMap_inv_of_inv_mem ρ M₁ hu1.2.2 hm₁0]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
