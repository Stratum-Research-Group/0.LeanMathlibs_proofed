import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFieldTranscendence
import Mathlib.RingTheory.WittVector.Compare
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_le_idealNorm_of_mem {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hsub : ∀ R ∈ F.X, F.π R ⊆ R) {w : LocalSeminorm k K} {R : Subalgebra k K}
    (hR : R ∈ F.X) (hc : w.IsCentredAt R) {f : K} (hf : f ∈ F.π R) : w.v f ≤ idealNorm F.X F.π w :=
  le_csSup ⟨1, fun _ ⟨R', hR', hc', g, hg, ht⟩ => ht ▸ (hc'.2 g (hsub R' hR' hg)).1⟩ ⟨R, hR, hc, f, hf, rfl⟩

theorem toFun_prime_lt_one {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hsub : ∀ R ∈ F.X, F.π R ⊆ R) {w : LocalSeminorm k K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F F.X) :
    w.v (F.p : K) < 1 := by
  obtain ⟨⟨-, -, R, hR, hc⟩, hlt⟩ := hw
  exact lt_of_le_of_lt (toFun_le_idealNorm_of_mem F hsub hR hc (F.pπ R hR)) hlt

end

theorem trdeg_ratFunc {Λ K : Type u} [CommRing Λ] [IsDomain Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] :
    Algebra.trdeg Λ (RatFunc K) = Algebra.trdeg Λ K + 1 := by
  have : FaithfulSMul K (RatFunc K) := (faithfulSMul_iff_algebraMap_injective K (RatFunc K)).2
    (algebraMap K (RatFunc K)).injective
  rw [← trdeg_add_eq (R := Λ) (S := K) (A := RatFunc K),
    Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport.trdeg_eq_one_of_adjoin_transcendental_eq_top RatFunc.transcendental_X RatFunc.adjoin_X]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.WittVectorExtension
