import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NearbySubfield
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorRootExistence
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ChartBlockField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ExtensionTower
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem nearbyField_of_infinitePerfectField {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : ExtensionKind) : nearbyField k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y E σ hσ
  have hTaylorRoot := exists_root_of_taylor_bound (k := k) (p := p) κ K P v η n t s j hj hv hF hs Y
  exact NearbyData.exists_nearby_subfield HullDynamics.extension_tower_property HullDynamics.unitSeries_eq (taylor_expansion_at_point HullDynamics.unitSeries_eq)
    (fun h => (hTaylorRoot.2.1 h).1) E σ hσ

theorem nuInvariant_of_isBlockConjugate {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBC : IsBlockConjugate k p) : nuInvariant k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y E S' hBCs σ hσ r c h'
  have := NearbyData.completeSpace_of_sphericallyComplete E.big.sph
  have hTaylorRoot := exists_root_of_taylor_bound (k := k) (p := p) .inv K P v η n t s j hj hv hF hs Y
  obtain ⟨a, g, ha, hgG, hw, htay, hKj⟩ := nearbyField_of_infinitePerfectField (k := k) (p := p) .inv K P v η n t s j hj hv hF hs
    Y E σ hσ
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact NearbyData.norm_eq_of_norm_sub_lt (by rw [norm_sub_rev]; exact hgG x hx)
  have hΦ : ∀ h : S'.M, g ((E.i.comp η) h) = evalAt (baseFieldExtensionData n a) (S'.Φ h) := by
    intro h
    have hm : (h : K) ∈ Y.S.M := hBCs.1 ▸ h.2
    obtain ⟨hx, htj⟩ := hTaylorRoot.2.1 ⟨h, hm⟩
    rw [hBCs.2 ⟨h, hm⟩ h rfl, ← htj]
    exact htay ⟨_, hx⟩
  have hext : (fun m => baseFieldExtensionData n a (Fin.castLE hj m)) = a := funext (NearbyData.extendByZero_castLE E a)
  have hsame : IsInSameBlock S' hj a 0 := by
    have h0 : IsInDomain (0 : Fin j → E.Q) := fun m => by simp
    refine (Y.st.sepE E S' hBCs a 0 ha h0).1 fun m => ?_
    rw [hw m, NearbyData.eval_zero, constantCoeff_map, (Y.st.quot.1 m).2, map_zero]
  have hgN : ∀ c' : Fin r → E.Q, blockBound S' hj 0 (fun s => g (c' s)) h' = blockBound S' hj 0 c' h' := by
    intro c'
    have h1 := hBC K E.Q v (E.i.comp η) hF.vff hF.thick
      (fun x => by rw [AlgHom.comp_apply, E.iso]; exact hv x) n t j hj S' E.big hF.sep (baseFieldExtensionData n a) g
      (NearbyData.mem_extendByZero E ha) hgiso hΦ r c' h'
    rw [hext] at h1
    rw [← h1, hsame.2]
  let γ : E.Q ≃ₐ[k] E.Q := σ.trans g.symm
  have hγ : IsIsoOver (E.i '' Y.Kj) γ := by
    refine ⟨fun x => ?_, ?_⟩
    · show ‖g.symm (σ x)‖ = ‖x‖
      rw [← hgiso (g.symm (σ x)), AlgEquiv.apply_symm_apply, hσ.1]
    · rintro _ ⟨y, hy, rfl⟩
      show g.symm (σ (E.i y)) = E.i y
      rw [← hKj y hy, AlgEquiv.symm_apply_apply]
  have hK := (blockField_of_chartTargetRing (k := k) (p := p) .inv (exists_root_of_taylor_bound .inv) K P v η n t s j hj hv hF hs Y E S'
    hBCs).2.2 γ hγ r c h'
  have e : (fun s => σ (c s)) = fun s => g (γ (c s)) := by
    funext s
    show σ (c s) = g (g.symm (σ (c s)))
    rw [AlgEquiv.apply_symm_apply]
  rw [e, hgN, hK]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
