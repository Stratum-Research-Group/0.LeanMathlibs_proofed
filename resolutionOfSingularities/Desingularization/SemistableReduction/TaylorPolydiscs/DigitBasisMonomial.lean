import Desingularization.SemistableReduction.TaylorPolydiscs.PthRootComponent
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.TaylorPolydiscs.SeparatingTranscendenceBasisExistence
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PthRootDecomposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n m' : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin n) P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
  (hX : ∀ l, X l ∈ O) {E : Type u} [NormedField E] {ψ : O →+* E}
  (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin n) P))
  {z' : Fin m' → E} {T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E}

include hψ in
lemma norm_constantCoeff_le_norm_map {f : O} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries (Fin n) P)) :
    ‖constantCoeff (f : MvPowerSeries (Fin n) P)‖ ≤ ‖ψ f‖ := by
  rw [hψ, ← coeff_zero_eq_constantCoeff_apply]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf 0

include hO hψ in
lemma norm_jacobianAtOrigin_le_norm_det_jacobianFirstBlock (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] [CharP E p]
    (hTc : ∀ x, constantCoeff (T x) = x)
    (hTu : ∀ i, T (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z' i) =
      C (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z' i) + X i) (g : Fin n → O) :
    ‖UniversalPolydiscs.jacobianAtOrigin fun a => (g a : MvPowerSeries (Fin n) P)‖ ≤ ‖(jacobianFirstBlock T fun a => ψ (g a)).det‖ := by
  set Mo : Matrix (Fin n) (Fin n) O := Matrix.of fun i l => pderivBounded hO l (g i)
  have e1 : jacobianFirstBlock T (fun a => ψ (g a)) = ψ.mapMatrix Mo := by
    ext i l
    simp [jacobianFirstBlock, Mo, coeff_single_taylor_psi_eq_psi_pderiv hO hX p hTc hTu]
  have e2 : (UniversalPolydiscs.jacobianAtOrigin fun a => (g a : MvPowerSeries (Fin n) P)) =
      constantCoeff ((Mo.det : O) : MvPowerSeries (Fin n) P) := by
    rw [show ((Mo.det : O) : MvPowerSeries (Fin n) P) = O.val.toRingHom Mo.det from rfl,
      RingHom.map_det, RingHom.map_det, UniversalPolydiscs.jacobianAtOrigin]
    congr 1
    ext a b
    simp [Mo, pderivBounded, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  rw [e1, ← RingHom.map_det, e2]
  exact norm_constantCoeff_le_norm_map hψ ((hO _).1 Mo.det.2)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.PthRootDecomposition
