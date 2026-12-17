import Desingularization.LogResolution.StableChartRefinement.StabilityUnderConjugation
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilityUnderIsometries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
section
variable {κg : Subfield Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem eqOn_localHenselization_of_eqOn {B : Subalgebra k Ω} (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg B) {g g' : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖) (hB : ∀ f ∈ B, g f = g' f) :
    ∀ y ∈ localHenselization κg (normValuation Ω) B, g y = g' y := by
  let E : Subfield Ω := RingHom.eqLocusField (g : Ω →+* Ω) (g' : Ω →+* Ω)
  have hc : ∀ y ∈ (centerSubalgebra (normValuation Ω) B).toSubring, y ∈ E := by
    rintro _ ⟨a, ha, q, hq, -, rfl⟩
    exact div_mem (show a ∈ E from hB a ha) (show q ∈ E from hB q hq)
  intro y hy
  have h1 : y ∈ closure (E : Set Ω) :=
    Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure H.isValuationLocal_centerSubalgebra.le E hc (H.mem_henselizationSubalgebra_iff_mem_henselValues.1 (H.mem_henselizationSubalgebra_iff.2 hy))
  have cont : ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) → Continuous h := fun h hh =>
    (AddMonoidHomClass.isometry_of_norm h hh).continuous
  exact (isClosed_eq (cont g hg) (cont g' hg')).closure_subset h1

theorem isStableAt_congr {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg (C.R ⊔ Algebra.adjoin k (Set.range a))) {g g' : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖)
    (hB : ∀ f ∈ C.R ⊔ Algebra.adjoin k (Set.range a), g f = g' f) (h : IsStableAt κg C a g) :
    IsStableAt κg C a g' := by
  have hag := eqOn_localHenselization_of_eqOn H hg hg' hB
  refine ⟨?_, fun i => ?_⟩
  · exact (Set.image_congr fun y hy => (hag y hy).symm).trans h.1
  · rw [← hB _ ((le_sup_left : C.R ≤ _) (C.x_mem i).1)]
    exact h.2 i

end

theorem mem_adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_isometry_permuting_isGaussTuple [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (K : IntermediateField k Ω) (hK : IsSmall K) {N : ℕ}
    {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) K.val a 1) (e : Fin N ≃ Fin N) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ z, ‖σ z‖ = ‖z‖) ∧ (∀ f ∈ K, σ f = f) ∧ ∀ i, σ (a i) = a (e i) := by
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hG' : IsGaussTuple (normValuation Ω) K.val (a ∘ e) 1 := by
    refine ⟨fun i => hG.1 (e i), fun q d => ?_⟩
    have h := hG.2 (MvPolynomial.rename e q) (d.mapDomain e)
    rw [MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.eval₂_rename] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
    exact h
  obtain ⟨g, h1, h2, h3⟩ :=
    Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.BoundedCoefficients.exists_isometric_algEquiv_extending (LargeHahnField.isCardinalSaturated_residueFieldCard hk hB) hK hG (φ := K.val) (fun _ => rfl) hG'
  exact ⟨g, h1, fun f hf => h2 ⟨f, hf⟩, h3⟩

end StabilityUnderIsometries
end Desingularization.LogResolution.PushedBall
