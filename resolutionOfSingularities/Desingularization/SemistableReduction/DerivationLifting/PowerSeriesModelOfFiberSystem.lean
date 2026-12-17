import Desingularization.SemistableReduction.DerivationLifting.SpanOverSubfield
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ}

theorem existsPowerSeriesModel_of_isFiberSystem_of_independent (hJD : HasNormPreservingFiberCoordsOfFiberSystem k p) (hSBC : AffinoidFrames.StateBaseChangeExists k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {v : Valuation K ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (hj : j ≤ n)
    (hV : Desingularization.IsRankOneFunctionFieldValuation k v) (hT : HasBoundedDerivations k v) (hη : ∀ g, ‖η g‖ = v g) (hsep : IsSeparatingTranscendenceBasis k t) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (S : PowerSeriesModel p η t j) (E : BigIsometricExtension k P) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hy : IsSeparatingTranscendenceBasisOver (adjoinInitial k t j) y) (hF : IsUniversalPolydiscFiber (adjoinInitial k t j) y η Ψ)
    (F : Subfield E.Q) (z : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)
    (hz : ∀ l, z l ∈ Submodule.span F (Set.range fun h => map (E.i : P →+* E.Q) (Ψ h)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l))
    (hind : ∀ (G : MvPolynomial (Fin (n - j)) E.Q) I, ∃ I',
      ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖) :
    ExistsPowerSeriesModel k p v t j := by
  obtain ⟨S', -, -⟩ := hSBC K P v η hV hT hη n t j S E hbig
  obtain ⟨Ψ', hΨ', hF'⟩ := (hFV K P (n - j) (adjoinInitial k t j) y η Ψ hbig hy hF).1 E.Q E.i E.iso
  have hη' : ∀ g, ‖(E.i.comp η) g‖ = v g := fun g => by simp [E.iso, hη]
  have hr : (⇑Ψ') = fun h => map (E.i : P →+* E.Q) (Ψ h) := funext hΨ'
  have hJ := hJD K E.Q v (E.i.comp η) hV hT hη' n t j hj S' y Ψ' E.big hsep hy hF'
    ⟨z, fun l => ⟨by rw [hr]; exact mem_span_of_mem_span_subfield F _ (hz l).1, (hz l).2⟩, hind⟩
  exact ⟨E.Q, inferInstance, inferInstance, inferInstance, E.i.comp η, E.big, hη', S', hJ⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
