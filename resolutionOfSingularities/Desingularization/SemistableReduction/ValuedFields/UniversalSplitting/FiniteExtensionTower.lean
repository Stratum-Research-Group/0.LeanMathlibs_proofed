import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.BoundedImage
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiniteTower
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem exists_finite_extensionTower {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : HullDynamics.towerOfExtensions.{u} p) (hCF : HasConstantFibers k p) : ExistsFiniteTower k p := by
  intro j P _ _ _ β β' w r hj hP hw hβ hHom hinj
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMaxi : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨π₀, hπ₀⟩ := hP.onto (1 / 2) (by norm_num)
  have hπ₀' : π₀ ≠ 0 ∧ ‖π₀‖ < 1 := ⟨fun h => by rw [h, norm_zero] at hπ₀; norm_num at hπ₀,
    by rw [hπ₀]; norm_num⟩
  obtain ⟨T, hTr, hTW, hlev⟩ := exists_chain (p := p) hj π₀ hπ₀' hw
  subst hTr
  subst hTW
  have hQ : ∀ l ≤ T.r, IsQuotient p (T.invariantDomain p l) := fun l hl => (hTL j P hMaxi l _ (hlev l hl)).1
  have hI : ∀ l ≤ T.r, ∀ f : series j P, IsBounded f → supNorm (subst (T.invariantDomain p l) f) = supNorm f :=
    fun l hl f hf => ((hTL j P hMaxi l _ (hlev l hl)).2.1 f hf).2
  have hQr := hQ T.r le_rfl
  have hβb : ∀ m, IsBounded (β m) := fun m => by
    rw [(hβ m).2, subst_eq hQr]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp (adjoin_subfield hQr) (hβ m).1
  have hpair : ∀ a : Fin j → P, IsInDomain a → ∃ (g : P ≃+* P) (τ : Fin j → series j P), GoodTowerData β g τ ∧
      ∀ m, constantCoeff (τ m) = a m := by
    intro a ha
    obtain ⟨g, τ, hc, hg, hτ, hconj, -, -⟩ := hHom P (RingHom.id P) hP (fun x => rfl) a ha
    refine ⟨g, τ, ⟨hg, hτ, fun m => ?_⟩, hc⟩
    simpa using hconj m
  choose G Tau hGood hcc using hpair
  obtain ⟨N, hNfin, hNsep, hN0⟩ := isChain T hQ
  refine ⟨T, rfl, ?_⟩
  intro L hL
  let tup : L → (Fin (T.r + 1) → IntermediateField (Subfield.closure
      (algebraMap (series j P) (FractionRing (series j P)) '' (seriesImage (T.invariantDomain p T.r) : Set (series j P))))
      (FractionRing (series j P))) := fun a l =>
    IntermediateField.adjoin _ (algebraMap (series j P) (FractionRing (series j P)) ''
      (image (G a.1 (hL a.1 a.2)) (Tau a.1 (hL a.1 a.2)) (T.invariantDomain p l) : Set (series j P)))
  have hfin : (Set.range tup).Finite := by
    refine (Set.Finite.pi (t := fun _ => {M | M ≤ N}) (fun _ => @finite_le _ _ _ _ _ N hNfin hNsep)).subset ?_
    rintro _ ⟨a, rfl⟩ l -
    show IntermediateField.adjoin _ _ ≤ N
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact hN0 ⟨s, bddAbove_image_zero T (bddAbove_image (hQ l (by omega)) (hGood _ _) hs), rfl⟩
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
  obtain ⟨σ₀, hσ, hσ1, hσ2, -, -, -⟩ := h₀.inv hβb
  obtain ⟨g, τ, hgood, hlam, hpt⟩ := GoodTowerData.comp_comp hβb h₀ h₁ hσ hσ2 hσ1
  refine ⟨g, τ, ⟨hgood.iso, hgood.aut, hgood.conj, fun i hi => ?_⟩, fun m => ?_⟩
  · have hQi := hQ i hi
    have hmem : ∀ m, ∃ t : series j P, IsBounded t ∧ lambda g τ (T.invariantDomain p i m) = subst (T.invariantDomain p i) t := by
      intro m
      have hWm : IsBounded (T.invariantDomain p i m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQi.1 m).1
      have h1 : lambda (G a (hL a ha)) (Tau a (hL a ha)) (T.invariantDomain p i m) ∈
          image (G a (hL a ha)) (Tau a (hL a ha)) (T.invariantDomain p i) :=
        (mem_image (isAdmissibleMap_of_isAutomorphism h₁.aut) (adjoin_subfield hQi)).2 ⟨X m, hasBoundedCoeffs_X m, by rw [comp_X]⟩
      have hle := image_le hCF hP T hQ hI hβ hinj h₁ h₀ hi
        (congrFun htup ⟨i, by omega⟩).symm
      obtain ⟨h3, hb3, he3⟩ := (mem_image (isAdmissibleMap_of_isAutomorphism h₀.aut) (adjoin_subfield hQi)).1 (hle h1)
      refine ⟨h3, hb3, ?_⟩
      rw [hlam _ hWm, he3, lambda, map_map_symm,
        comp_inv_cancel (isAdmissibleMap_of_isAutomorphism hσ) (isAdmissibleMap_of_isAutomorphism h₀.aut) hσ2 (Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp (adjoin_subfield hQi) hb3),
        subst_eq hQi]
    choose t ht1 ht2 using hmem
    exact preserves_of_mem hQi (hI i hi) hgood.iso hgood.aut ht1 ht2
  · have e : (fun l => g ((rep v).1 l)) =
        fun l => g (constantCoeff (Tau (rep v).1 (hL _ (rep v).2) l)) :=
      funext fun l => by rw [hcc]
    rw [e, hpt, hcc]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
