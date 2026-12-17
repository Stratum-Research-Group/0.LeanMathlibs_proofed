import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CoordinateChart
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ}

theorem visible_iff (hJD : IdealDescends k p) (hSBC : AffineSemistableModels.StandardBaseChange k p) (hFV : HullDynamics.fiberVolume k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {v : Valuation K ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (hj : j ≤ n)
    (hV : IsValuedFunctionFieldOverGround k v) (hT : IsBroad k v) (hη : ∀ g, ‖η g‖ = v g) (hsep : IsSeparatingBasis k t) (hbig : LargeAction k P)
    (S : ChartPredatum p η t j) (E : FieldExtensionData k P) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] series (n - j) P)
    (hy : IsRelativelySeparating (chartBasis k t j) y) (hF : IsFibration (chartBasis k t j) y η Ψ)
    (F : Subfield E.Q) (z : Fin (n - j) → series (n - j) E.Q)
    (hz : ∀ l, z l ∈ Submodule.span F (Set.range fun h => map (E.i : P →+* E.Q) (Ψ h)) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (z l))
    (hind : ∀ (G : MvPolynomial (Fin (n - j)) E.Q) I, ∃ I',
      ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    ChartState k p v t j := by
  obtain ⟨S', -, -⟩ := hSBC K P v η hV hT hη n t j S E hbig
  obtain ⟨Ψ', hΨ', hF'⟩ := (hFV K P (n - j) (chartBasis k t j) y η Ψ hbig hy hF).1 E.Q E.i E.iso
  have hη' : ∀ g, ‖(E.i.comp η) g‖ = v g := fun g => by simp [E.iso, hη]
  have hr : (⇑Ψ') = fun h => map (E.i : P →+* E.Q) (Ψ h) := funext hΨ'
  have hJ := hJD K E.Q v (E.i.comp η) hV hT hη' n t j hj S' y Ψ' E.big hsep hy hF'
    ⟨z, fun l => ⟨by rw [hr]; exact span_sub F _ (hz l).1, (hz l).2⟩, hind⟩
  exact ⟨E.Q, inferInstance, inferInstance, inferInstance, E.i.comp η, E.big, hη', S', hJ⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
