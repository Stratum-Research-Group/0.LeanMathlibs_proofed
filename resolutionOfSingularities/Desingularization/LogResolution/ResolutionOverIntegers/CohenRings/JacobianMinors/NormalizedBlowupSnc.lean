import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupChartRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.NormalizedBlowupSnc
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.ProjectiveChartPolynomialEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupSnc MvPolynomial
universe u

theorem exists_algEquiv_mvPolynomial_projectiveChart {Λ : Type u} [CommRing Λ] [IsDomain Λ] (KY : Type u) [Field KY] [Algebra Λ KY]
    [FaithfulSMul Λ KY] (N : ℕ) (s : Fin (N + 1) → KY) (hs : ∀ a, s a ≠ 0)
    (hx : AlgebraicIndependent Λ (fun i : Fin N => s i.succ / s 0)) (a : Fin (N + 1)) :
    ∃ e : MvPolynomial (Fin N) Λ ≃ₐ[Λ] projectiveChart (k := Λ) s a,
      ∀ b, b ≠ a → ∃ j : Fin N, ((e (MvPolynomial.X j) : projectiveChart (k := Λ) s a) : KY) = s b / s a := by
  refine ⟨(Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.ProjectiveChartCoordinates.algebraicIndependent_chartCoord hs hx a).aevalEquiv.trans
    (Subalgebra.equivOfEq _ _ (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.ProjectiveChartCoordinates.projectiveChart_eq_adjoin_chartCoord hs a).symm), fun b hb => ?_⟩
  have hne : Equiv.swap (0 : Fin (N + 1)) a b ≠ 0 := by
    intro h0
    apply hb
    have h := congrArg (Equiv.swap (0 : Fin (N + 1)) a) h0
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h
  refine ⟨(Equiv.swap 0 a b).pred hne, ?_⟩
  simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.ProjectiveChartCoordinates.chartCoord, Fin.succ_pred, Equiv.swap_apply_self]

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem normalizedBlowupIsStrictNormalCrossings_of_sncPrincipalIffRegularMonomial (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ)
    (hI : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.{u} Λ) : NormalizedBlowupIsStrictNormalCrossings Λ p κ red s t φ := by
  intro hB KY _ _ _ FY nn hOne
  have : IsDomain Λ := hB.isDomain
  have : IsNoetherianRing Λ := hB.noeth
  have := ChartRegularity.isRegularLocalRing_of_frobeniusLiftBase hB
  have hΛ : IsRegularRing Λ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ
  obtain ⟨hIdl, -, -, N, y, b, hs0, hO, hind, hnn⟩ := hOne
  have hvar := FY.var
  obtain ⟨hvarB, hMod, hPrin, -⟩ := hN.var hvar hIdl
  have hopen : IsOpenSubspace (normalizedBlowup FY.X nn) (normalizedBlowup FY.X nn) :=
    ⟨subset_rfl, fun R hR => LogRegularFrames.exists_isNormalAffineChart_mem_spec_subset hvarB hR⟩
  have hIdlB : IsCoherentIdeal (normalizedBlowup FY.X nn) (pullback FY.X nn) := (hId.pull_idl hvar hopen hMod.1 hIdl).1
  have key : ∀ R ∈ normalizedBlowup FY.X nn, ∀ x : KY, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IsRegularWithParameter R x → pullback FY.X nn R = spanIn R {x} →
      IsStrictNormalCrossingsPrincipal (pullback FY.X nn) R := by
    intro R hR x hx hspan
    obtain ⟨hreg, hxR, hpart⟩ := hx
    by_cases h1 : (1 : KY) ∈ pullback FY.X nn R
    · exact isStrictNormalCrossingsPrincipal_of_one_mem h1 (hPrin R hR)
    · have hnon : x ∈ nonUnitsIn R := ⟨hxR, fun hu => h1 (hspan ▸ one_mem_spanIn_of_isUnitIn hu)⟩
      refine (hI KY (normalizedBlowup FY.X nn) (pullback FY.X nn) R hvarB hR hIdlB h1).2
        ⟨inferInstance, hreg, 1, ![⟨x, hxR⟩], ![1], hpart hnon, fun l => by fin_cases l; simp, ?_⟩
      rw [hspan]
      simp
  have hCR := blowupChartIsRegularWithParameter Λ p κ red s t φ hB
  have hcharts : ∀ a, b ≠ a → IsFractionField (projectiveChart (k := Λ) y a) → ∀ x ∈ chartIdealGenerators p t (y b / y a),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (blowupChart (projectiveChart (k := Λ) y a) (chartIdealGenerators p t (y b / y a)) x) := by
    intro a hba hF x hx
    obtain ⟨E, hE⟩ := exists_algEquiv_mvPolynomial_projectiveChart KY N y hs0 hind a
    obtain ⟨j, hj⟩ := hE b hba
    rw [← hj] at hx ⊢
    exact (hCR KY N _ E j hF x hx).1
  intro R hR
  rcases memNormalizedBlowupIff_of_idealSheafProperties Λ p κ red s t φ hId hN hB KY FY nn N y b hs0 hO hIdl hnn hcharts R hR with
    ⟨h1, hRX⟩ | ⟨a, hba, hF, x, hx, hRx, hsp⟩
  · obtain ⟨a, hRa⟩ := Set.mem_iUnion.1 (hO.1 hRX)
    obtain ⟨E, -⟩ := exists_algEquiv_mvPolynomial_projectiveChart KY N y hs0 hind a
    have hAr : IsRegularRing (projectiveChart (k := Λ) y a) := IsRegularRing.of_ringEquiv E.toRingEquiv
    have : IsRegularLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isRegularLocalRing_of_mem_spec hAr hRa
    exact isStrictNormalCrossingsPrincipal_of_one_mem h1 (hPrin R hR)
  · obtain ⟨E, hE⟩ := exists_algEquiv_mvPolynomial_projectiveChart KY N y hs0 hind a
    obtain ⟨j, hj⟩ := hE b hba
    rw [← hj] at hx hRx
    exact key R hR x ((hCR KY N _ E j hF x hx).2 R hRx) hsp
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
