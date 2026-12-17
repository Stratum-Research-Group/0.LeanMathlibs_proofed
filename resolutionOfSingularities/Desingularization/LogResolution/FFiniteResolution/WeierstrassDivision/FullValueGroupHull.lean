import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.AlgClosedTensorSpectrum
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.FullValueGroupHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def ExistsFullValueGroupHull (p : ℕ) : Prop :=
  ∀ (K M : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [NormedAlgebra K M],
    (∃ c : K, 1 < ‖c‖) →
    ∃ (K' M' : Type u) (_ : NormedField K') (_ : IsUltrametricDist K') (_ : CompleteSpace K')
      (_ : IsAlgClosed K') (_ : CharP K' p) (_ : NormedField M') (_ : IsUltrametricDist M')
      (_ : CompleteSpace M') (_ : NormedAlgebra K' M') (e : M →+* M') (φ : M ⊗[K] M →+* M' ⊗[K'] M'),
      (∀ r : ℝ, 0 ≤ r → ∃ c : K', ‖c‖ = r) ∧ (∀ a, ‖e a‖ = ‖a‖) ∧ (∀ a b, φ (a ⊗ₜ b) = e a ⊗ₜ e b) ∧
      ∀ y ∈ tensorSpectrum K M M, ∃ y' ∈ tensorSpectrum K' M' M', (fun z => y' (φ z)) = y

theorem isConnectedTensorSpectrumAlgClosedNontrivial_of_existsFullValueGroupHull {p : ℕ} (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (hH : ExistsFullValueGroupHull.{u} p) : ClopenDiagonalNeighborhood.IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p := by
  intro K M _ _ _ _ _ _ _ _ _ hnt
  obtain ⟨K', M', _, _, _, _, _, _, _, _, _, e, φ, honto, he, hφ, hlift⟩ := hH K M hnt
  have hc : IsConnected (tensorSpectrum K' M' M') := TensorSpectrumConnected.isConnected_tensorSpectrum_of_clopenNbhdDiagonalFinite hCF K' M' honto
  have himg : tensorSpectrum K M M = (fun (y' : M' ⊗[K'] M' → ℝ) z => y' (φ z)) '' tensorSpectrum K' M' M' := by
    ext y
    constructor
    · intro hy
      obtain ⟨y', hy', h⟩ := hlift y hy
      exact ⟨y', hy', h⟩
    · rintro ⟨y', hy', rfl⟩
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · simp only [map_mul]; exact hy'.1 _ _
      · simp only [map_add]; exact hy'.2.1 _ _
      · simp only [hφ]; rw [hy'.2.2, he, he]
  rw [himg]
  exact hc.image _ (continuous_pi fun z => continuous_apply _).continuousOn

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_existsFullValueGroupHull {p : ℕ} [Fact p.Prime] (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (hH : ExistsFullValueGroupHull.{u} p) :
    ClopenDiagonalNeighborhood.ClopenNbhdDiagonalFiniteNontrivialBase.{u} p :=
  ClopenDiagonalNeighborhood.clopenNbhdDiagonalFiniteNontrivialBase_of_isConnected (isConnectedTensorSpectrumAlgClosedNontrivial_of_existsFullValueGroupHull hCF hH)

end Desingularization.LogResolution.PBasisDegree.FullValueGroupHull
