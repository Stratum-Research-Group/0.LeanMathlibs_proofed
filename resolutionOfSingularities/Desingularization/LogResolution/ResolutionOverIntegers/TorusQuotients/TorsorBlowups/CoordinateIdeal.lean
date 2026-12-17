import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.PullbackSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

def spanSingleton (μ : K') : IdealSheaf k K' := fun R => spanIn R {μ}

theorem isCoherentIdeal_coordIdeal [FaithfulSMul k K'] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {W : PointSpace k K'} {μ : K'} (hmem : ∀ R ∈ W, μ ∈ R)
    (hμ : μ ≠ 0) : IsCoherentIdeal W (spanSingleton μ) := by
  intro A _ hAW
  exact ⟨{μ}, Set.finite_singleton μ, Set.singleton_subset_iff.2 (hb.mem_local.2 fun R hR => hmem R (hAW hR)),
    ⟨μ, rfl, hμ⟩, fun R _ => rfl⟩

theorem isInvariant_coordIdeal_of_mem_piece [FaithfulSMul k K'] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {j : ℕ} {G : TorusGrading k K' j} {W : PointSpace k K'} {μ : K'}
    (hmem : ∀ R ∈ W, μ ∈ R) {l : Fin j → ℤ} (hμ : μ ∈ G.pc l) : G.IsHomogeneousIdeal W (spanSingleton μ) := by
  intro A _ _ hAW
  refine ⟨{μ}, Set.singleton_subset_iff.2 (hb.mem_local.2 fun R hR => hmem R (hAW hR)), ?_, fun R _ => rfl⟩
  rintro f rfl
  exact ⟨l, hμ⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem algebraMap_mem_map_of_mem {A : Subalgebra k K} {x : K} (hx : x ∈ A) : algebraMap K K' x ∈ mapToExtensionField (K' := K') A :=
  ⟨x, hx, by simp⟩

theorem map_le_torsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    mapToExtensionField (K' := K') A ≤ radiusTorsorChart A m₁ m₂ r T :=
  fun _ hx => CubeExtension.le_normalization _ (Algebra.subset_adjoin (Or.inl hx))

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} {μ : K'}
  {Fp : EquivariantBoundaryVariety k K' (j + 1)}

theorem isNormalVariety_space (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hgr : GradingProperties k) (hm : ModelProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k)
    (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r) (hT : IsRadiusTorsorFrame F V' N D r μ Fp) : IsNormalVariety Fp.X := by
  rw [hT.2.2.1]
  exact radiusTorsorIsVariety_of_krullDomainProperty k hb hgr hm hk hnf K j F W V' N D r hH K' μ hT.1 hT.2.1

theorem exists_torsorChart_of_mem (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r)
    (hT : IsRadiusTorsorFrame F V' N D r μ Fp) {R : Subalgebra k K'} (hR : R ∈ Fp.X) :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ ∧ R ∈ spec (radiusTorsorChart A m₁ m₂ r μ) ∧
      comapBase (K := K) R ∈ spec A ∧ comapBase (K := K) R ∈ V' ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r μ) ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ / m₂ ∈ A := by
  rw [hT.2.2.1] at hR
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := hR
  have htr := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hT.1 hT.2.1 hD hRA
  obtain ⟨hc, h1, h2, h12⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isChart_torsorChart hb hnf hH hT.2.1 hD
  exact ⟨A, m₁, m₂, hD, hRA, htr, hD.2.2.1 htr, hc, h1, h2, h12⟩

theorem pow_mul_inv_eq_algebraMap_div {m₁ m₂ : K} (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) (hμ : μ ≠ 0) :
    μ ^ r * (radiusTorsorUnit m₁ m₂ r μ)⁻¹ = algebraMap K K' (m₁ / m₂) := by
  unfold radiusTorsorUnit
  have hμr : μ ^ r ≠ 0 := pow_ne_zero _ hμ
  rw [mul_inv, ← map_inv₀, inv_div, mul_comm, mul_assoc, inv_mul_cancel₀ hμr, mul_one]

theorem coord_ne_zero (hT : IsRadiusTorsorFrame F V' N D r μ Fp) : μ ≠ 0 := fun h => hT.1 (h ▸ isAlgebraic_zero)

theorem coord_mem_of_mem_space (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r)
    (hT : IsRadiusTorsorFrame F V' N D r μ Fp) {R : Subalgebra k K'} (hR : R ∈ Fp.X) : μ ∈ R := by
  obtain ⟨A, m₁, m₂, -, hRA, -, -, hc, h1, h2, h12⟩ := exists_torsorChart_of_mem hb hk hnf hH hT hR
  have hle := RadiusTorsor.le_of_mem_spec hRA
  have hnorm : IsNormal R := (hb.pt ⟨_, hc, hRA⟩).2.1
  have hr : 0 < r := hH.2.2.2.2.1
  refine mem_of_pow_mem hnorm hr (hle ?_)
  have e : μ ^ r = algebraMap K K' (m₁ / m₂) * radiusTorsorUnit m₁ m₂ r μ := by
    rw [← pow_mul_inv_eq_algebraMap_div h1 h2 (coord_ne_zero hT), mul_assoc, inv_mul_cancel₀, mul_one]
    unfold radiusTorsorUnit
    exact mul_ne_zero ((map_ne_zero _).2 (div_ne_zero h2 h1)) (pow_ne_zero _ (coord_ne_zero hT))
  rw [e]
  exact Subalgebra.mul_mem _ (map_le_torsorChart A m₁ m₂ r μ (algebraMap_mem_map_of_mem h12)) (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r μ).1

theorem boundaryIdeal_eq_spanIn_algebraMap (hv : VarietyProperties k) (hV' : IsNormalVariety V') (hT : IsRadiusTorsorFrame F V' N D r μ Fp) {R : Subalgebra k K'}
    (hR : R ∈ Fp.X) (hR₀ : comapBase (K := K) R ∈ V') (hl : IsLocalSubalgebra R) {g : K}
    (hg : pullback F.X F.π (comapBase (K := K) R) = spanIn (comapBase (K := K) R) {g}) :
    Fp.π R = spanIn R {algebraMap K K' g} := by
  rw [hT.2.2.2.1 R hR, ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₀ (dominates_refl _)
    (fun R₁ hR₁ hd => (eq_of_dominates hv hV' hR₁ hR₀ (CubeExtension.isLocalSubalgebra_comapBase hl) hd)) hg, Set.image_singleton]

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
