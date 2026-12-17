import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PrincipalPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_mem_ne_zero_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) (h0 : x ≠ 0) :
    ∃ s ∈ S, s ≠ 0 := by
  by_contra hn
  have h : ∀ s ∈ S, s = 0 := fun s hs => by
    by_contra hne
    exact hn ⟨s, hs, hne⟩
  apply h0
  have hle : Submodule.span R S ≤ ⊥ := by
    rw [Submodule.span_le]
    intro s hs
    rw [h s hs]
    exact (⊥ : Submodule R K).zero_mem
  exact (Submodule.mem_bot R).1 (hle hx)

theorem exists_dominates_of_mem_pullback_of_ne_zero {W : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} {x : K} (hx : x ∈ pullback W J R) (h0 : x ≠ 0) :
    ∃ R₀ ∈ W, Dominates R R₀ ∧ ∃ f ∈ J R₀, f ≠ 0 := by
  obtain ⟨f, ⟨R₀, hR₀, hd, hf⟩, hf0⟩ := exists_mem_ne_zero_of_mem_spanIn hx h0
  exact ⟨R₀, hR₀, hd, f, hf, hf0⟩

theorem algebraMap_mem_pullback_of_dominates {mt : ℕ} {t : Fin mt → Λ} {W : PointSpace Λ K} {J : IdealSheaf Λ K} {R R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ W)
    (hd : Dominates R R₀) (ht : ∀ i, algebraMap Λ K (t i) ∈ J R₀) : ∀ i, algebraMap Λ K (t i) ∈ pullback W J R :=
  fun i => Submodule.subset_span ⟨R₀, hR₀, hd, ht i⟩
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

theorem exists_dominates_of_mem_pullToExtension_of_ne_zero {V : PointSpace Λ K} {J : IdealSheaf Λ K} {R' : Subalgebra Λ K'} {x : K'} (hx : x ∈ pullToExtension V J R') (h0 : x ≠ 0) :
    ∃ R ∈ V, Dominates (comapBase (K := K) R') R ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨y, ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩, hy0⟩ := exists_mem_ne_zero_of_mem_spanIn hx h0
  exact ⟨R, hR, hd, f, hf, fun h => hy0 (by rw [h, map_zero])⟩

theorem algebraMap_mem_pullToExtension_of_dominates {mt : ℕ} {t : Fin mt → Λ} {V : PointSpace Λ K} {J : IdealSheaf Λ K} {R' : Subalgebra Λ K'} {R : Subalgebra Λ K}
    (hR : R ∈ V) (hd : Dominates (comapBase (K := K) R') R) (ht : ∀ i, algebraMap Λ K (t i) ∈ J R) :
    ∀ i, algebraMap Λ K' (t i) ∈ pullToExtension V J R' :=
  fun i => Submodule.subset_span ⟨algebraMap Λ K (t i), ⟨R, hR, hd, ht i⟩,
    (IsScalarTower.algebraMap_apply Λ K K' (t i)).symm⟩

theorem boundaryContainsParameters_of_isRadiusTorsorFrame [CharZero Λ] [FaithfulSMul Λ K'] {mt : ℕ} {t : Fin mt → Λ} {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {Vt : PointSpace Λ K}
    {Nn Dd : IdealSheaf Λ K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety Λ K' (j + 1)} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t)
    (htors : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F Vt Nn Dd r T F') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F' t := by
  obtain ⟨-, -, -, hπ, -⟩ := htors
  intro R' hR' i
  have hpR := F'.pπ R' hR'
  rw [hπ R' hR'] at hpR ⊢
  have hp0 : ((F'.p : ℕ) : K') ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K')]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K')).2 (Nat.cast_ne_zero.2 F'.p_prime.ne_zero)
  obtain ⟨R, hR, hd, f, hf, hf0⟩ := exists_dominates_of_mem_pullToExtension_of_ne_zero hpR hp0
  obtain ⟨R₀, hR₀, hd₀, -⟩ := exists_dominates_of_mem_pullback_of_ne_zero hf hf0
  exact algebraMap_mem_pullToExtension_of_dominates hR hd (algebraMap_mem_pullback_of_dominates hR₀ hd₀ (hsc R₀ hR₀)) i

theorem isPrincipalAt_boundaryIdeal_of_isRadiusTorsorFrame [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {Vt : PointSpace Λ K} {Nn Dd : IdealSheaf Λ K}
    {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety Λ K' (j + 1)} (hVv : IsNormalVariety Vt) (hJ : ∀ R ∈ Vt, IsPrincipalAt (pullback F.X F.π) R)
    (htors : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F Vt Nn Dd r T F') : ∀ R' ∈ F'.X, IsPrincipalAt F'.π R' := by
  obtain ⟨-, -, -, hπ, -⟩ := htors
  intro R' hR'
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase.isPrincipalAt_pullToExtension hVv hJ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization.isLocalSubalgebra_of_mem hb hv F'.var hR')
  exact ⟨g, (hπ R' hR').trans hg⟩
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

theorem boundaryContainsParameters_frameOverBase (hBase : ChartAxioms Λ) {mt : ℕ} {t : Fin mt → Λ} {F₀ : EquivariantBoundaryVariety Λ K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₀ t) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X'.F t := by
  intro R hR i
  rw [X'.piEq R hR]
  obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms Λ hBase K K' F₀ l X' R hR
  exact algebraMap_mem_pullToExtension_of_dominates hR1 hd1 (hsc R1 hR1) i

theorem isPrincipalAt_boundaryIdeal_frameOverBase (hBase : ChartAxioms Λ) {F₀ : EquivariantBoundaryVariety Λ K 0} (hp : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') : ∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R := by
  intro R hR
  obtain ⟨hloc, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms Λ hBase K K' F₀ l X' R hR
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase.isPrincipalAt_pullToExtension F₀.var hp hloc
  exact ⟨g, (X'.piEq R hR).trans hg⟩
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem algebraMap_mem_pullback_boundaryIdeal_of_mem_normalizedBlowup (hN : NormalizedBlowupProperties Λ) {mt : ℕ} {t : Fin mt → Λ} {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {I : IdealSheaf Λ K}
    (hI : IsCoherentIdeal F.X I) : ∀ R ∈ normalizedBlowup F.X I, ∀ i, algebraMap Λ K (t i) ∈ pullback F.X F.π R := by
  intro R hR
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var F.var hI).2.1.1 R hR
  exact algebraMap_mem_pullback_of_dominates hR₀ hd (hsc R₀ hR₀)

theorem isPrincipalAt_pullback_boundaryIdeal_of_mem_normalizedBlowup (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j}
    (hp : ∀ R ∈ F.X, IsPrincipalAt F.π R) {I : IdealSheaf Λ K} (hI : IsCoherentIdeal F.X I) : ∀ R ∈ normalizedBlowup F.X I, IsPrincipalAt (pullback F.X F.π) R := by
  intro R hR
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var F.var hI).2.1.1 R hR
  have hloc : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization.isLocalSubalgebra_of_mem hb hv (hN.var F.var hI).1 hR
  obtain ⟨g, hg⟩ := hp R₀ hR₀
  refine ⟨g, ?_⟩
  rw [hId.pull_at F.var hR₀ hloc hd, hg]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx)
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact Submodule.smul_mem _ (⟨(c : K), hd.1 c.2⟩ : R) (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro x rfl
    exact Submodule.subset_span (Submodule.subset_span rfl)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal
