import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedDerivative
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorRootExistence
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem restrictedHull_exists {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : ExtensionKind) (hKj : blockField k p κ) (hRF : ResidueFieldProperties k p) : BlockHull k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y E S' hBC r c h'
  classical
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have htj := (exists_root_of_taylor_bound (k := k) (p := p) κ K P v η n t s j hj hv hfr hsj Y).2.1
  obtain ⟨hK1, hK2, -⟩ := hKj K P v η n t s j hj hv hfr hsj Y E S' hBC
  obtain ⟨hR1, hR2, hRestrictedBound, -⟩ := hRF K P η n 0 j (n - j) Y.T hfr.vff.1
  obtain ⟨y', hy, hind⟩ := RestrictedHull.derivative_isRestricted Y E S' hBC hK1 hK2 (fun x y => (hR1 x y).1)
    (fun x y => (hR1 x y).2) (fun x => (hR2 x).2.2) hRestrictedBound
  have hM : ∀ s, (h' s : K) ∈ Y.S.M := fun s => by rw [← hBC.1]; exact (h' s).2
  set h : Fin r → Y.S.M := fun s => ⟨h' s, hM s⟩
  have key := RestrictedHull.hull_eq E.big.onto (RestrictedHull.inclusionMap Y E) (RestrictedHull.projectionMap Y E)
    (fun x => (RestrictedHull.subst_conditions Y htj E S' hBC hK1 x).1)
    (fun x => (RestrictedHull.subst_conditions Y htj E S' hBC hK1 x).2.1)
    (fun x => (RestrictedHull.subst_conditions Y htj E S' hBC hK1 x).2.2) y' hy hind (∑ s, c s ⊗ₜ[k] h s)
  rw [RestrictedHull.sum_eq_left, RestrictedHull.sum_eq_right] at key
  rw [hK1 r c h h' (fun s => rfl), key]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
