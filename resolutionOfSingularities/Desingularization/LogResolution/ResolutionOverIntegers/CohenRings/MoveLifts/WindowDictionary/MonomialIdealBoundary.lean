import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormOfMonomialIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace BoundaryMonomialIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem frame_boundaryIdeal_le_span_monomialGenerator_exponent (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {R : Subalgebra kb yy.A.K} (hR : R ∈ yy.A.F.X) :
    ∀ f ∈ yy.A.F.π R, f ∈ Submodule.span R {monomialGenerator yy yy.tiltData.α} := by
  intro f hf
  obtain ⟨γ, hγ, hT⟩ := yy.prod.T_eq
  have e : monomialGenerator yy yy.tiltData.α = yy.D.T ^ yy.D.r₀ := by
    rw [hT, ← map_pow, ← Finset.prod_pow]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [← pow_mul, hγ, mul_comm])
  rw [e]
  exact (yy.D.π_eq R hR).2 hf

theorem monomialGenerator_exponent_pow_mem_span (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) {R : Subalgebra kb yy.A.K}
    (hR : R ∈ yy.A.F.X) : monomialGenerator yy yy.tiltData.α ^ (∑ i, b i) ∈ Submodule.span R {monomialGenerator yy b} := by
  classical
  set N := ∑ i, b i
  have hα : ∀ i, 1 ≤ yy.tiltData.α i := yy.tiltData.clauses.2.2.2.2.2.1
  have hle : ∀ i, b i ≤ yy.tiltData.α i * N := fun i =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (le_mul_of_one_le_left (Nat.zero_le _) (hα i))
  set c : Fin yy.tiltData.r → ℕ := fun i => yy.tiltData.α i * N - b i
  have hc : monomialGenerator yy yy.tiltData.α ^ N = monomialGenerator yy c * monomialGenerator yy b := by
    unfold monomialGenerator
    rw [← map_pow, ← map_mul, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    simp only [c]
    have := hle i
    omega
  rw [hc]
  exact Submodule.mem_span_singleton.2 ⟨⟨monomialGenerator yy c, monomialGenerator_mem yy c hR⟩, rfl⟩

theorem boundaryIdeal_le_span_monomialGenerator_exponent (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {R : Subalgebra kb yy.A.K} :
    ∀ f ∈ yy.A.boundaryIdeal R, f ∈ Submodule.span R {monomialGenerator yy yy.tiltData.α} := by
  intro f hf
  refine Submodule.span_le.2 ?_ hf
  rintro x ⟨R₁, hR₁, hdom, hx⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (frame_boundaryIdeal_le_span_monomialGenerator_exponent yy hR₁ x hx)
  exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, rfl⟩

theorem boundaryIdeal_subset_radicalIn_monomialGenerator (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) {R : Subalgebra kb yy.A.K}
    (hR : R ∈ yy.A.F.X) : yy.A.boundaryIdeal R ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {monomialGenerator yy b} := by
  intro f hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (boundaryIdeal_le_span_monomialGenerator_exponent yy f hf)
  refine ⟨?_, ∑ i, b i, ?_⟩
  · rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem r.2 (monomialGenerator_mem yy _ hR)
  · rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (monomialGenerator_exponent_pow_mem_span yy b hR)
    refine Submodule.mem_span_singleton.2 ⟨r ^ (∑ i, b i) * s, ?_⟩
    rw [← hs, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem isCosupportedIn_monomialIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space (monomialIdeal yy b) yy.A.boundaryIdeal := by
  intro R hR f hf
  obtain ⟨h1, n, hn⟩ := boundaryIdeal_subset_radicalIn_monomialGenerator yy b hR hf
  have hsub : ({monomialGenerator yy b} : Set yy.A.K) ⊆ monomialIdeal yy b R := by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact Submodule.subset_span rfl
  refine ⟨h1, n, ?_⟩
  exact (Submodule.span_mono (R := R) hsub) hn

theorem isPrincipalAt_pullback_monomialIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) {R : Subalgebra kb yy.A.K}
    (hR : R ∈ yy.A.F.X) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (monomialIdeal yy b)) R := by
  refine ⟨monomialGenerator yy b, Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    refine Submodule.span_le.2 ?_ hf
    rintro x ⟨R₁, -, hdom, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, rfl⟩
  · intro f hf
    refine Submodule.span_le.2 ?_ hf
    rintro x rfl
    exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, Submodule.subset_span rfl⟩

end

end BoundaryMonomialIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
