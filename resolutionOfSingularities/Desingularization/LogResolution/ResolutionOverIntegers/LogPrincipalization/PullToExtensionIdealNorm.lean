import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open Classical
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem idealNorm_pullToExtension_of_restrictsTo (hB : ChartAxioms k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {c₀ : ℕ} (hc : 0 < c₀)
    {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {X' : PointSpace k K'}
    (hX'v : IsNormalVariety X') (hX' : X' = cube F.X F.π c₀ μ) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) {w' : LocalSeminorm k K'}
    {R'₁ : Subalgebra k K'} (hR'₁ : R'₁ ∈ X') (hc' : w'.IsCentredAt R'₁) {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) :
    idealNorm X' (pullToExtension F.X J) w' = idealNorm F.X J w := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hR'₁c : R'₁ ∈ cube F.X F.π c₀ μ := hX' ▸ hR'₁
  obtain ⟨_, R₁, hR₁, hd₁, huniq⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R'₁ hR'₁c
  have hcw := ToricExtensionTube.isCentredAt_of_dominates hd₁ hres hc'
  obtain ⟨A₁, hA₁, hRA₁, hA₁X⟩ := hV.pt F.var hR₁
  obtain ⟨T, hTf, hTA, ⟨t₀, ht₀, _⟩, hTg⟩ := hJ A₁ hA₁ hA₁X
  have hTR : T ⊆ R₁ := fun t ht => le_of_mem_spec hRA₁ (hTA ht)
  have hTJ : T ⊆ J R₁ := by rw [hTg R₁ hRA₁]; exact Submodule.subset_span
  obtain ⟨⟨g, hg, hgn⟩, hb⟩ := hP.norm F.var hR₁ hcw hTf ⟨t₀, ht₀⟩ hTR (hTg R₁ hRA₁)
  have hJ' : pullToExtension F.X J R'₁ = spanIn R'₁ (algebraMap K K' '' T) :=
    ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₁ hd₁ huniq (hTg R₁ hRA₁)
  obtain ⟨⟨g', hg', hg'n⟩, hb'⟩ := hP.norm hX'v hR'₁ hc' (hTf.image _) ⟨_, t₀, ht₀, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hd₁.1 (hTR ht)) hJ'
  obtain ⟨g₀, hg₀, rfl⟩ := hg'
  apply le_antisymm
  · rw [hg'n, ← hres.2]; exact hb _ (hTJ hg₀)
  · rw [hgn, hres.2]; apply hb'; rw [hJ']; exact Submodule.subset_span ⟨g, hg, rfl⟩

theorem boundaryIdeal_subset_radicalIn_pullToExtension (hB : ChartAxioms k) (hV : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {c₀ : ℕ} (hc : 0 < c₀)
    {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {J : IdealSheaf k K}
    (hJc : IsCosupportedIn F.X J F.π) : ∀ R' ∈ cube F.X F.π c₀ μ, pullToExtension F.X F.π R' ⊆ radicalIn R' (pullToExtension F.X J R') := by
  intro R' hR' x hx
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨_, R, hR, hd, huniq⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R' hR'
  have hx' : x ∈ Submodule.span R' (algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R') R ∧ f ∈ F.π R}) := hx
  have hsub0 : algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R') R ∧ f ∈ F.π R} ⊆
      algebraMap K K' '' F.π R := by
    rintro _ ⟨f, ⟨R₁, hR₁, hd₁, hf⟩, rfl⟩
    rw [huniq R₁ hR₁ hd₁] at hf
    exact ⟨f, hf, rfl⟩
  refine spanIn_subset_radicalIn ?_ (Submodule.span_mono hsub0 hx')
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hfR, n, hn⟩ := hJc R hR hf
  refine ⟨hd.1 hfR, n, ?_⟩
  rw [← map_pow]
  have hup := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hd.1 ha) hn
  have hsub : algebraMap K K' '' J R ⊆
      algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R') R ∧ f ∈ J R} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, ⟨R, hR, hd, hg⟩, rfl⟩
  apply Submodule.subset_span
  exact Submodule.span_mono hsub hup
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
