import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.HahnSeriesEmbedding
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_families_of_torusInvariantData {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {j N : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K)
    (A R₀ : Subalgebra k K) (Ps : List (LocalPresentation k K)) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω)
    (a : Fin N → Ω) (hN : ∀ p ∈ Ps, p.N ≤ N)
    (hAut : FamilyRepresentedByIsometricAut k) (hHens : RepresentingAutPreservesHenselization k) (hGrp : RepresentingAutIsGroupFamily k) (hTor : RepresentingAutOfTorusIsTorus k) (h8 : MinimalCenteredSubalgebraOfTorusInvariantData k)
    (hS : TorusInvariantData K₀ χ η A R₀ Ps) (hEmb : ValuedFunctionFieldsEmbedIsometrically k Ω) (hBig : LargeField k Ω) (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (ha : IsGaussTuple (normValuation Ω) L.val a 1) :
    ∃ (S : Fin Ps.length → Subalgebra k K) (b : Fin Ps.length → K) (FF : Fin Ps.length → IsometricFamily L a),
      (∀ t, IsFamilyAt η R₀ (S t) (Ps.get t)) ∧
      (∀ t, b t ∈ S t ∧ b t ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b t ^ m * f ∈ S t) ∧
      (∀ t, Represents η P (fun i => a (paramEmbedding Ps hN t i)) (Ps.get t).τ (FF t).g) ∧
      (∀ t, (FF t).IsGroupLaw) ∧ ∀ i, ∃ t, (FF t).IsTorus (K₀.map P) (fun i => P (χ i)) i := by
  classical
  obtain ⟨hK, hloc, hMBd, -, -, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have h1 : ∀ t : Fin Ps.length, ∃ S, IsFamilyAt η R₀ S (Ps.get t) ∧
      ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := fun t => by
    obtain ⟨S, hSf⟩ := hS.fam _ (List.get_mem Ps t)
    exact ⟨S, hSf, exists_pow_mul_mem_of_fg A S hS.fg hSf.frac⟩
  choose S hSf b hbS hb0 hbA using h1
  have h2 : ∀ t : Fin Ps.length, ∃ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧
      Represents η P (fun i => a (paramEmbedding Ps hN t i)) (Ps.get t).τ g := fun t =>
    hAut η P L a R₀ (S t) (Ps.get t) (paramEmbedding Ps hN t) hEmb hBig hP hL hK ha hloc hS.cen hMBd (hSf t)
  choose g hiso hfix hrep using h2
  let FF : Fin Ps.length → IsometricFamily L a := fun t =>
    ⟨g t, hiso t, hfix t, hHens η P L a R₀ (S t) (Ps.get t) (paramEmbedding Ps hN t) (g t) hEmb hBig hP hL hK ha hloc
      hS.cen hMBd (hSf t) (hiso t) (hfix t) (hrep t)⟩
  refine ⟨S, b, FF, hSf, fun t => ⟨hbS t, hb0 t, hbA t⟩, hrep, fun t => ?_, fun i => ?_⟩
  · exact hGrp η P L a R₀ (S t) (Ps.get t) (paramEmbedding Ps hN t) (FF t) hEmb hBig hP hL hK ha hloc hS.cen hMBd
      (hSf t) (hrep t)
  · obtain ⟨p, hp, htor⟩ := hS.exists_isCoordinateTorus i
    obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨t, hTor η P L a K₀ χ i (Ps.get t) (paramEmbedding Ps hN t) (FF t) hEmb hBig hP hL hK ha htor (hrep t)⟩

end Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
