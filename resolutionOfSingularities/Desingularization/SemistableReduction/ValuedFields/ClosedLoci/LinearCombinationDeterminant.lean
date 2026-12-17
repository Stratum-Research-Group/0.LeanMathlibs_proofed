import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DerivationDecomposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeparatingTranscendenceBasis
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n m' : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin n) P)} (hO : ∀ f, f ∈ O ↔ IsBounded f)
  (hX : ∀ l, X l ∈ O) {E : Type u} [NormedField E] {ψ : O →+* E}
  (hψ : ∀ f : O, ‖ψ f‖ = supNorm (f : MvPowerSeries (Fin n) P))
  {z' : Fin m' → E} {T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E}

include hψ in
lemma norm_C_le {f : O} (hf : IsBounded (f : MvPowerSeries (Fin n) P)) :
    ‖constantCoeff (f : MvPowerSeries (Fin n) P)‖ ≤ ‖ψ f‖ := by
  rw [hψ, ← coeff_zero_eq_constantCoeff_apply]; exact norm_coeff_le_supNorm hf 0

include hO hψ in
lemma linear_le_det (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] [CharP E p]
    (hTc : ∀ x, constantCoeff (T x) = x)
    (hTu : ∀ i, T (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z' i) =
      C (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z' i) + X i) (g : Fin n → O) :
    ‖HullDynamics.linearPart fun a => (g a : MvPowerSeries (Fin n) P)‖ ≤ ‖(jacobianTensor T fun a => ψ (g a)).det‖ := by
  set Mo : Matrix (Fin n) (Fin n) O := Matrix.of fun i l => pairingOnRing hO l (g i)
  have e1 : jacobianTensor T (fun a => ψ (g a)) = ψ.mapMatrix Mo := by
    ext i l
    simp [jacobianTensor, Mo, derivation_psi hO hX p hTc hTu]
  have e2 : (HullDynamics.linearPart fun a => (g a : MvPowerSeries (Fin n) P)) =
      constantCoeff ((Mo.det : O) : MvPowerSeries (Fin n) P) := by
    rw [show ((Mo.det : O) : MvPowerSeries (Fin n) P) = O.val.toRingHom Mo.det from rfl,
      RingHom.map_det, RingHom.map_det, HullDynamics.linearPart]
    congr 1
    ext a b
    simp [Mo, pairingOnRing, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  rw [e1, ← RingHom.map_det, e2]
  exact norm_C_le hψ ((hO _).1 Mo.det.2)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor
