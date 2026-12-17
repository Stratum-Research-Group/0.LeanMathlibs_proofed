import Desingularization.SemistableReduction.TaylorPolydiscs.BoundedLift
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

open Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition in
theorem hasseDerivNormAtOrigin_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : HasseDerivNormAtOrigin k := by
  intro j P _ _ _ β hBig hb hJ hHom
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : ExpChar P p := ExpChar.prime Fact.out
  haveI : IsAlgClosed P := hBig.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨T0, hT0, hT0b⟩ := exists_isTaylorExpansionInCoords β hb hJ
  have huniq : ∀ T, IsTaylorExpansionInCoords β T → T = T0 := fun T hT => isTaylorExpansionInCoords_unique p β hJ.1 T T0 hT hT0
  refine ⟨⟨T0, hT0, fun T hT => huniq T hT⟩, fun T hT => ?_⟩
  obtain rfl := huniq T hT
  refine ⟨fun f K hf => hT0b f hf K, fun 𝒦 K c hc f hf hker I => ?_⟩
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  have hhb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := hT0b f hfb K
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hBig hhb (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hhb I))
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -⟩ := hHom P (RingHom.id P) hBig (fun x => rfl) a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (fun m => (hτ.1 m).2)
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, hρ m⟩
  have hg' : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), g.apply_symm_apply]
  have hvS : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (((boundedMapIsometry g.symm hg').comp (boundedComp hadm hρ0 hρ1)) h).1 =
      map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ h.1) := fun h => rfl
  have hSβ : ∀ m, ((boundedMapIsometry g.symm hg').comp (boundedComp hadm hρ0 hρ1)) ⟨β m, hb m⟩ = ⟨β m, hb m⟩ := by
    intro m
    apply Subtype.ext
    rw [hvS]
    have := hτβ m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    show map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m)) = β m
    have hid : (g.symm : P →+* P).comp (g : P →+* P) = RingHom.id P := by ext x; simp
    rw [this, map_map, hid, MvPowerSeries.map_id, RingHom.id_apply]
  have key := coeff_apply_eq_of_ringHom_fixes_coords p β hb hJ T hT0 hT0b _ hSβ
  have hSint : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (((boundedMapIsometry g.symm hg').comp (boundedComp hadm hρ0 hρ1)) ⟨f, hfb⟩).1 := by
    intro J
    rw [hvS, coeff_map]
    show ‖g.symm _‖ ≤ 1
    rw [hg']
    exact le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le hfb) J)
      (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le hfb) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))
  have hSker : ∀ K' ∈ 𝒦,
      coeff K' (T (((boundedMapIsometry g.symm hg').comp (boundedComp hadm hρ0 hρ1)) ⟨f, hfb⟩).1) = 0 := by
    intro K' hK'
    rw [key ⟨f, hfb⟩ K']
    have : (⟨coeff K' (T f), hT0b _ hfb K'⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = 0 := Subtype.ext (hker K' hK')
    rw [this, map_zero]
    rfl
  have hbound := hc _ hSint hSker
  rw [key ⟨f, hfb⟩ K, hvS, constantCoeff_map, constantCoeff_comp_eq_evalAt] at hbound
  have ea : (fun m => constantCoeff (τ m)) = a := funext hτ0
  rw [ea] at hbound
  have : ‖(g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f)))‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (coeff K (T f))‖ := hg' _
  rw [this] at hbound
  linarith

end Desingularization.SemistableReduction.UniversalPolydiscs
