import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundedIdealCoherence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_isHomogeneousIdeal_idealNorm_eq {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
    [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] {mm : ℕ} {tt : Fin mm → Λ} (V : PerfectCompleteValuation p O)
    (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hI : IntegralClosureProperties Λ) (hV : ValuativeCriterion Λ) (hP : ValuativePointProperties Λ)
    {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh)
    (hO : IsOpenSubspace O' F.X) (hLF : HasLocalMaxForm V tt F Fh O' J)
    (hInv : F.G.IsHomogeneousIdeal O' (boundedIdeal F O' (descendedNorm V tt Fh O' J) 1)) :
    ∃ J₀ : IdealSheaf Λ K, IsCoherentIdeal O' J₀ ∧ F.G.IsHomogeneousIdeal O' J₀ ∧ IsCosupportedIn O' J₀ (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint V Λ K tt) (Ph : UntiltPoint V Λ Kh tt) (w : LocalSeminorm Λ K) (wh : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph → P.LiesOver w → Ph.LiesOver wh →
        w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O' → wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} →
        idealNorm Fh.X J wh = idealNorm O' J₀ w := by
  have hloc : ∀ R ∈ O', (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧
      spec Ach ⊆ O' ∧ ∃ T : Finset K, (∀ f ∈ T, f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), 0 < descendedNorm V tt Fh O' J w ∧ descendedNorm V tt Fh O' J w = ⨆ f ∈ T, w.v f := by
    intro R hR hz
    obtain ⟨A, hA, hRA, hAO, T, hTA, hcos, hv⟩ := hLF R hR hz
    refine ⟨A, hA, hRA, hAO, T, hTA, hcos, fun w hw => ?_⟩
    have e : descendedNorm V tt Fh O' J w = ⨆ f ∈ T, w.v f := by
      unfold descendedNorm; rw [(hv w hw).2, csSup_singleton]
    exact ⟨e ▸ (hv w hw).1, e⟩
  obtain ⟨hIdl, hcos, hval⟩ := isCoherentIdeal_boundedIdeal_of_locally_sup hB hVar hId hI hV hP F O' (descendedNorm V tt Fh O' J) hO hloc
  refine ⟨boundedIdeal F O' (descendedNorm V tt Fh O' J) 1, hIdl, hInv, hcos, ?_⟩
  intro P Ph w wh hq hPw hPhw hw hwh
  rw [← hval w hw]
  obtain ⟨hwX, hwπ, R0, ⟨hR0O, hR0z⟩, hc0⟩ := hw
  obtain ⟨A, -, hRA, -, T, -, -, hv⟩ := hLF R0 hR0O hR0z
  have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec A) := ⟨hwX, hwπ, R0, ⟨hRA, hR0z⟩, hc0⟩
  have hmem : idealNorm Fh.X J wh ∈ liftIdealNorms V tt Fh O' J w := ⟨P, Ph, wh, hq, hPw, hPhw, hwh, rfl⟩
  unfold descendedNorm
  rw [(hv w hwA).2] at hmem ⊢
  rw [csSup_singleton]
  exact hmem

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
