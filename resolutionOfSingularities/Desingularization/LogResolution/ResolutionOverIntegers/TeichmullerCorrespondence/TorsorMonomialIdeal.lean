import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂]
def monomialIdeal {r : ℕ} (lam : Fin r → K₂) (α : Fin r → ℕ) : IdealSheaf Λ K₂ := fun R => spanIn R {∏ i, lam i ^ α i}
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁]
  [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂]
variable {jj r N : ℕ} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {A₁ : Subalgebra Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ}
  {B : Fin N → Subalgebra Λ K₁} {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {AA₀ : Subalgebra Λ K₂}
  {G₂ : TorusGrading Λ K₂ (jj + r)}

namespace TorsorHypotheses
variable (c : TorsorHypotheses F₁ A₁ E α B x lam AA₀ G₂)
include c

theorem isHomogeneous_laurentChart {B' : Subalgebra Λ K₁} {x' : Fin r → K₁}
    (h : IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x') : G₂.IsHomogeneous (laurentChart B' (torusFiberCoords x' lam)) :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian.isHomogeneous_laurentChart c.hg (isHomogeneous_mapToExtensionField c.hg c.g1 h.2.1) (exists_torusFiberCoords_mem_piece c.g1 c.g2 (fun i => (h.2.2.2.1 i).2.2))

theorem pullback_monomialIdeal_eq_spanIn {R : Subalgebra Λ K₂} (hR : R ∈ spec AA₀) :
    pullback (spec AA₀) (monomialIdeal lam α) R = spanIn R {∏ i, lam i ^ α i} :=
  pullback_eq_spanIn c.hv (c.hv.spec_var c.aa) _ hR (c.hb.spec_iff.1 hR).1 rfl

theorem pullToExtension_pullback_eq_spanIn {R : Subalgebra Λ K₂} (hR : R ∈ spec AA₀) :
    pullToExtension F₁.X (pullback F₁.X F₁.π) R = spanIn R {∏ i, lam i ^ α i} := by
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  exact c.pullToExtension_pullback_eq_of_mem_laurentChart (c.isLocalEquationChart a) F₁.var ha (c.spec_subset_space_of_isLocalEquationChart (c.isLocalEquationChart a) ((c.isNormalAffineChart_laurentChart_of_isLocalEquationChart (c.isLocalEquationChart a)).2.1 R ha))

theorem isStrictNormalCrossingsPrincipal_pullback_monomialIdeal {R : Subalgebra Λ K₂} (hR : R ∈ spec AA₀) : IsStrictNormalCrossingsPrincipal (pullback (spec AA₀) (monomialIdeal lam α)) R := by
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  have hla := c.isLocalEquationChart a
  have htr := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart hla).2.1 R ha
  have hs := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart hla).2.2.2 (pullback F₁.X F₁.π) (fun R₁ h₁ => c.snc R₁ (c.spec_subset_space_of_isLocalEquationChart hla h₁)) R ha
  refine isStrictNormalCrossingsPrincipal_congr ?_ hs
  rw [c.pullToExtension_pullback_eq_of_mem_laurentChart hla (c.hv.spec_var hla.1) ha htr, c.pullback_monomialIdeal_eq_spanIn hR]

theorem isSurjectiveOnLocalRings : IsSurjectiveOnLocalRings F₁.X (spec AA₀) := by
  refine ⟨fun R' hR' => ?_, fun R hR => ?_⟩
  · obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR'
    exact ⟨comapBase R', c.spec_subset_space_of_isLocalEquationChart (c.isLocalEquationChart a) ((c.isNormalAffineChart_laurentChart_of_isLocalEquationChart (c.isLocalEquationChart a)).2.1 R' ha), dominates_refl _⟩
  · rw [c.X₁] at hR
    obtain ⟨a, ha⟩ := c.dd.2.2.2.2 R hR
    obtain ⟨R', hR', hd⟩ := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart (c.isLocalEquationChart a)).2.2.1 R ha
    exact ⟨R', c.spec_laurentChart_subset a hR', hd ▸ dominates_refl _⟩

theorem isLocallyProductAffineTorusGraded : IsLocallyProductAffineTorusGraded F₁.G G₂ F₁.X (spec AA₀) := by
  intro R' hR'
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR'
  have h := c.isLocalEquationChart a
  exact ⟨B a, r, 0, torusFiberCoords (x a) lam, h.1, h.2.1, c.spec_subset_space_of_isLocalEquationChart h, algebraicIndependent_div_algebraMap c.ind (x a) (fun i => (h.2.2.2.1 i).2.1),
    exists_torusFiberCoords_mem_piece c.g1 c.g2 (fun i => (h.2.2.2.1 i).2.2), ha, c.pre (B a) (x a) h⟩

theorem isCoveredByHomogeneousCharts : G₂.IsCoveredByHomogeneousCharts (spec AA₀) := by
  intro R hR
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  exact ⟨_, (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart (c.isLocalEquationChart a)).1, c.isHomogeneous_laurentChart (c.isLocalEquationChart a), ha, c.spec_laurentChart_subset a⟩

theorem prod_pow_mem_of_spec_subset {A : Subalgebra Λ K₂} (hsub : spec A ⊆ spec AA₀) : ∏ i, lam i ^ α i ∈ A :=
  (c.hb.mem_local).2 (fun _ hR => le_of_mem_spec (hsub hR) c.prod_pow_mem)

theorem isCoherentIdeal_monomialIdeal : IsCoherentIdeal (spec AA₀) (monomialIdeal lam α) := by
  intro A _ hsub
  exact ⟨{∏ i, lam i ^ α i}, Set.finite_singleton _, Set.singleton_subset_iff.2 (c.prod_pow_mem_of_spec_subset hsub),
    ⟨_, rfl, c.prod_pow_ne_zero⟩, fun _ _ => rfl⟩

theorem isHomogeneousIdeal_monomialIdeal : G₂.IsHomogeneousIdeal (spec AA₀) (monomialIdeal lam α) := by
  intro A _ _ hsub
  refine ⟨{∏ i, lam i ^ α i}, Set.singleton_subset_iff.2 (c.prod_pow_mem_of_spec_subset hsub), ?_, fun _ _ => rfl⟩
  rintro f rfl
  exact exists_prod_pow_mem_piece G₂ lam α (fun i => ⟨_, c.g2 i⟩)

theorem isLogRegular_monomialIdeal_of_one_mem : ∀ R ∈ spec AA₀, (1 : K₂) ∈ monomialIdeal lam α R → IsLogRegular (monomialIdeal lam α) R := fun R hR _ =>
  isLogRegular_of_isStrictNormalCrossingsPrincipal (isStrictNormalCrossingsPrincipal_congr (c.pullback_monomialIdeal_eq_spanIn hR) (c.isStrictNormalCrossingsPrincipal_pullback_monomialIdeal hR))

theorem residueChar_mem_monomialIdeal : ∀ R ∈ spec AA₀, ((F₁.p : ℕ) : K₂) ∈ monomialIdeal lam α R := by
  intro R hR
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  have hX : comapBase (K := K₁) R ∈ F₁.X := c.spec_subset_space_of_isLocalEquationChart (c.isLocalEquationChart a) ((c.isNormalAffineChart_laurentChart_of_isLocalEquationChart (c.isLocalEquationChart a)).2.1 R ha)
  show _ ∈ spanIn R {∏ i, lam i ^ α i}
  rw [← c.pullToExtension_pullback_eq_spanIn hR]
  have hp1 : ((F₁.p : ℕ) : K₁) ∈ pullback F₁.X F₁.π (comapBase R) :=
    Submodule.subset_span ⟨comapBase R, hX, dominates_refl _, F₁.pπ _ hX⟩
  exact Submodule.subset_span ⟨_, ⟨comapBase R, hX, dominates_refl _, hp1⟩, map_natCast _ _⟩

end TorsorHypotheses
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
