import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DisplacementComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma charP_of_algebra [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

lemma isMaximallyComplete_of_largeAction (h : LargeAction k P) : IsMaximallyComplete P := ⟨h.ac, h.sph, h.onto⟩

theorem finite_pairs [CharP k p] (hT : towerOfExtensions.{u} p) (hb : LargeAction k P) (S : ChartPredatum p ι t j) (hj : j ≤ n)
    {κ : ExtensionKind} {w β' : Fin j → series j P} (hst : IsTowerLevel S hj κ w β') (hF : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber β').Finite) :
    {a | pairing S hj 0 a}.Finite := by
  have : CharP P p := charP_of_algebra (k := k)
  have : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete hb.sph
  obtain ⟨r, htow⟩ := hst.tow
  have hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0 := hst.quot.1
  have hT' := ((hT j P (isMaximallyComplete_of_largeAction hb) r w htow).2.2.2 P (RingHom.id P) (fun x => rfl)).2.1
  have hsub : {a | pairing S hj 0 a} ⊆ ⋃ z ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber β',
      {a | IsInDomain a ∧ ∀ m, evalAt a (map (RingHom.id P) (w m)) = (z : Fin j → P) m} := by
    intro a ha
    obtain ⟨-, ha1, ha2⟩ := ha
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine ⟨point w a, ⟨mem_disk_point (FlatTower.adjoint_of_w hw) ha1, fun m => ?_⟩, ha1, fun m => by simp [point]⟩
    have h1 := ha2 m
    rw [(hst.fac m).2, FlatTower.eval_subst hw zero_mem_disk (hst.fac m).1,
      FlatTower.eval_subst hw ha1 (hst.fac m).1, FlatTower.point_w_zero hw, eval_zero_point] at h1
    exact h1.symm
  refine Set.Finite.subset (Set.Finite.biUnion hF fun z _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (hT' z)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases
