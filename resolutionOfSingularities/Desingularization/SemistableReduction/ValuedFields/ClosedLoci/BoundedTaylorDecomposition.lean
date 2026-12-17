import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorIntertwining
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

open Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood in
theorem taylorDecomposition_bounded {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : hullNeighborhood k := by
  intro j P _ _ _ β hBig hb hJ hHom
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : ExpChar P p := ExpChar.prime Fact.out
  haveI : IsAlgClosed P := hBig.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨T0, hT0, hT0b⟩ := exists_taylor β hb hJ
  have huniq : ∀ T, IsBoundedTaylorSeries β T → T = T0 := fun T hT => taylor_unique p β hJ.1 T T0 hT hT0
  refine ⟨⟨T0, hT0, fun T hT => huniq T hT⟩, fun T hT => ?_⟩
  obtain rfl := huniq T hT
  refine ⟨fun f K hf => hT0b f hf K, fun 𝒦 K c hc f hf hker I => ?_⟩
  have hfb : IsBounded f := ⟨1, hf⟩
  have hhb : IsBounded (coeff K (T f)) := hT0b f hfb K
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := exists_point_gt_of_large hBig hhb (lt_of_lt_of_le hlt (norm_coeff_le_supNorm hhb I))
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -⟩ := hHom P (RingHom.id P) hBig (fun x => rfl) a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius (fun m => (hτ.1 m).2)
  have hadm : IsAdmissible ρ τ := fun m => ⟨(hτ.1 m).1, hρ m⟩
  have hg' : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), g.apply_symm_apply]
  have hvS : ∀ h : bounded (Fin j) P, (((ringMap g.symm hg').comp (ringComparison hadm hρ0 hρ1)) h).1 =
      map (g.symm : P →+* P) (GlobalFrames.comparison τ h.1) := fun h => rfl
  have hSβ : ∀ m, ((ringMap g.symm hg').comp (ringComparison hadm hρ0 hρ1)) ⟨β m, hb m⟩ = ⟨β m, hb m⟩ := by
    intro m; apply Subtype.ext; rw [hvS]
    have := hτβ m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    show map (g.symm : P →+* P) (GlobalFrames.comparison τ (β m)) = β m
    have hid : (g.symm : P →+* P).comp (g : P →+* P) = RingHom.id P := by ext x; simp
    rw [this, map_map, hid, MvPowerSeries.map_id, RingHom.id_apply]
  have key := intertwines p β hb hJ T hT0 hT0b _ hSβ
  have hSint : GlobalFrames.IsIntegral (((ringMap g.symm hg').comp (ringComparison hadm hρ0 hρ1)) ⟨f, hfb⟩).1 := by
    intro J
    rw [hvS, coeff_map]
    show ‖g.symm _‖ ≤ 1
    rw [hg']
    exact le_trans (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hadm hρ0 hρ1.le hfb) J)
      (le_trans (supNorm_comp_le hadm hρ0 hρ1.le hfb) (supNorm_le zero_le_one hf))
  have hSker : ∀ K' ∈ 𝒦,
      coeff K' (T (((ringMap g.symm hg').comp (ringComparison hadm hρ0 hρ1)) ⟨f, hfb⟩).1) = 0 := by
    intro K' hK'
    rw [key ⟨f, hfb⟩ K']
    have : (⟨coeff K' (T f), hT0b _ hfb K'⟩ : bounded (Fin j) P) = 0 := Subtype.ext (hker K' hK')
    rw [this, map_zero]; rfl
  have hbound := hc _ hSint hSker
  rw [key ⟨f, hfb⟩ K, hvS, constantCoeff_map, constantCoeff_comp] at hbound
  have ea : (fun m => constantCoeff (τ m)) = a := funext hτ0
  rw [ea] at hbound
  have : ‖(g.symm : P →+* P) (evalAt a (coeff K (T f)))‖ = ‖evalAt a (coeff K (T f))‖ := hg' _
  rw [this] at hbound
  linarith

end Desingularization.SemistableReduction.RegularModels.HullDynamics
