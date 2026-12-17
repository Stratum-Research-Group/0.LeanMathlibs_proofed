import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.PullbackImageComparison
import Desingularization.LogResolution.ContractionFlows.TowerFiniteOrbits
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback Desingularization.NilpotentDerivations.SeparableTowers Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem existsTowerFiniteOrbitsOfPos_of_descendsOfConstantOnFibers {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : FiberSystems.TowerProperties.{u} p) (hCF : DescendsOfConstantOnFibers k p) : ExistsTowerFiniteOrbitsOfPos k p := by
  intro j P _ _ _ β β' w r hj hP hw hβ hHom hinj
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMaxi : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨π₀, hπ₀⟩ := hP.onto (1 / 2) (by norm_num)
  have hπ₀' : π₀ ≠ 0 ∧ ‖π₀‖ < 1 := ⟨fun h => by rw [h, norm_zero] at hπ₀; norm_num at hπ₀,
    by rw [hπ₀]; norm_num⟩
  obtain ⟨T, hTr, hTW, hlev⟩ := exists_artinSchreierTower_levelCoords_eq (p := p) hj π₀ hπ₀' hw
  subst hTr
  subst hTW
  have hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l) := fun l hl => (hTL j P hMaxi l _ (hlev l hl)).1
  have hI : ∀ l ≤ T.r, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst (T.levelCoords p l) f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
    fun l hl f hf => ((hTL j P hMaxi l _ (hlev l hl)).2.1 f hf).2
  have hQr := hQ T.r le_rfl
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [(hβ m).2, subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQr) (hβ m).1
  have hpair : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), FixesByConjugation β g τ ∧
      ∀ m, constantCoeff (τ m) = a m := by
    intro a ha
    obtain ⟨g, τ, hc, hg, hτ, hconj, -, -⟩ := hHom P (RingHom.id P) hP (fun x => rfl) a ha
    refine ⟨g, τ, ⟨hg, hτ, fun m => ?_⟩, hc⟩
    simpa using hconj m
  choose G Tau hGood hcc using hpair
  obtain ⟨N, hNfin, hNsep, hN0⟩ := exists_finiteDimensional_isSeparable_substImage T hQ
  refine ⟨T, rfl, ?_⟩
  intro L hL
  let tup : L → (Fin (T.r + 1) → IntermediateField (Subfield.closure
      (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
      (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := fun a l =>
    IntermediateField.adjoin _ (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
      (pullbackImage (G a.1 (hL a.1 a.2)) (Tau a.1 (hL a.1 a.2)) (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
  have hfin : (Set.range tup).Finite := by
    refine (Set.Finite.pi (t := fun _ => {M | M ≤ N}) (fun _ => @finite_setOf_le_of_finiteDimensional_isSeparable _ _ _ _ _ N hNfin hNsep)).subset ?_
    rintro _ ⟨a, rfl⟩ l -
    show IntermediateField.adjoin _ _ ≤ N
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact hN0 ⟨s, mem_substImage_levelCoords_zero T (hasBoundedCoeffs_of_mem_pullbackImage (hQ l (by omega)) (hGood _ _) hs), rfl⟩
  have : Finite (Set.range tup) := hfin.to_subtype
  let rep : Set.range tup → L := fun v => Classical.choose v.2
  have hrep : ∀ v, tup (rep v) = v.1 := fun v => Classical.choose_spec v.2
  refine ⟨Set.range fun v => (rep v).1, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩; exact (rep v).2
  intro a ha
  let v : Set.range tup := ⟨tup ⟨a, ha⟩, ⟨a, ha⟩, rfl⟩
  refine ⟨(rep v).1, ⟨v, rfl⟩, ?_⟩
  have htup : tup (rep v) = tup ⟨a, ha⟩ := hrep v
  have h₀ := hGood (rep v).1 (hL _ (rep v).2)
  have h₁ := hGood a (hL a ha)
  obtain ⟨σ₀, hσ, hσ1, hσ2, -, -, -⟩ := h₀.exists_symm hβb
  obtain ⟨g, τ, hgood, hlam, hpt⟩ := FixesByConjugation.exists_comp_pullback hβb h₀ h₁ hσ hσ2 hσ1
  refine ⟨g, τ, ⟨hgood.iso, hgood.aut, hgood.conj, fun i hi => ?_⟩, fun m => ?_⟩
  · have hQi := hQ i hi
    have hmem : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs t ∧ pullback g τ (T.levelCoords p i m) = subst (T.levelCoords p i) t := by
      intro m
      have hWm : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.levelCoords p i m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQi.1 m).1
      have h1 : pullback (G a (hL a ha)) (Tau a (hL a ha)) (T.levelCoords p i m) ∈
          pullbackImage (G a (hL a ha)) (Tau a (hL a ha)) (T.levelCoords p i) :=
        (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h₁.aut) (isAdmissible_of_isQuotientPolydisc hQi)).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]⟩
      have hle := pullbackImage_le_of_adjoin_eq hCF hP T hQ hI hβ hinj h₁ h₀ hi
        (congrFun htup ⟨i, by omega⟩).symm
      obtain ⟨h3, hb3, he3⟩ := (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h₀.aut) (isAdmissible_of_isQuotientPolydisc hQi)).1 (hle h1)
      refine ⟨h3, hb3, ?_⟩
      rw [hlam _ hWm, he3, pullback, map_map_symm,
        comp_comp_cancel (isAdmissible_of_isPolydiscAutomorphism hσ) (isAdmissible_of_isPolydiscAutomorphism h₀.aut) hσ2 (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQi) hb3),
        subst_eq_comp_of_isQuotientPolydisc hQi]
    choose t ht1 ht2 using hmem
    exact exists_isPolydiscAutomorphism_comp_eq_subst_map hQi (hI i hi) hgood.iso hgood.aut ht1 ht2
  · have e : (fun l => g ((rep v).1 l)) =
        fun l => g (constantCoeff (Tau (rep v).1 (hL _ (rep v).2) l)) :=
      funext fun l => by rw [hcc]
    rw [e, hpt, hcc]

end Desingularization.LogResolution.ArtinSchreierFlows
