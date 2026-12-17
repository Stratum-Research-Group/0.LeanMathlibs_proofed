import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

def InvariantFiber (k : Type u) [Field k] (p : ℕ) : Prop := AllWeightedModels k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformationProperties S hj → ∀ (E : FieldExtensionData k P) (L : FieldTower S hj w E) (Y : TowerLayer L) (E' : FieldExtensionData k E.Q)
    (S'' : ChartPredatum p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, IsInDomain a → IsInDomain a' →
    (∀ m, evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = evalAt a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    IsInSameBlock S'' hj a a'

def BlockFiber (k : Type u) [Field k] (p : ℕ) : Prop := AllWeightedModels k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformationProperties S hj → ∀ (E : FieldExtensionData k P) (L : FieldTower S hj w E) (Y : TowerLayer L) (E' : FieldExtensionData k E.Q)
    (S'' : ChartPredatum p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, IsInDomain a → IsInDomain a' →
    (∀ m, evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = evalAt a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M), blockBound S'' hj a c h = blockBound S'' hj a' c h

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem mem_fiber_inv (hTL : HullDynamics.towerOfExtensions.{u} p) (hB : BlockFiber k p) : InvariantFiber k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨r, hr⟩ := hst.tow
  have hq : IsQuotient p Y.w := (hTL j E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ r Y.w (Y.tow r hr)).1
  exact ⟨flat_of_sub Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 (fun m => hq.1 m) a a' ha ha' heq,
    hB K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq⟩

theorem exists_lift_of (hConj : StandardFormConjecture k p) (hBC : StandardBaseChange k p) (hLC : TowerLayerConjecture k p) (hTL : HullDynamics.towerOfExtensions.{u} p)
    (hU : HullDynamics.universalExtension.{u}) (hinv : InvariantFiber k p) : towerLayerAt k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hdeck E L Y
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hEM : HullDynamics.IsMaximallyComplete E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  have hq : IsQuotient p Y.w := (hTL j E.Q hEM r Y.w (Y.tow r hr)).1
  obtain ⟨g, hg, hgη⟩ := hLC K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y
  have hsE : ∀ (E' : FieldExtensionData k E.Q) (S'' : ChartPredatum p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' →
      ∀ a a' : Fin j → E'.Q, IsInDomain a → IsInDomain a' →
      ((∀ m, evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = evalAt a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) ↔
        IsRelated S'' hj κ a a') := by
    intro E' S'' hBC'' a a' ha ha'
    have : CompleteSpace E'.Q := completeSpace_of_sphericallyComplete E'.big.sph
    obtain ⟨g', hg', hg'i⟩ := aut_ext hU ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩ E'.i E'.iso g hg
    refine isSeparable hConj hBC hTL v ι n t s j hj S κ w β hv hF hP hst E L Y E'.Q E'.big E'.i E'.iso g' hg'
      (fun h => by rw [hg'i, hgη]) (E'.i.comp L.η) (fun h => rfl) S'' hBC''.1 ?_ a a' ha ha'
    intro hκ
    cases κ
    · exact absurd rfl hκ
    · exact hinv K P v ι n t s j hj S .inv w β hv hF hsj hP hJ hst rfl (hdeck rfl) E L Y E' S'' hBC''
    · exact flat_of_sub Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 fun m => (hq.1 m)
  refine ⟨mem_ideal_of hConj hBC hLC v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y,
    ⟨hq, ⟨r, Y.tow r hr⟩, Y.fac, fun a a' ha ha' => ?_, hsE⟩⟩
  let E0 : FieldExtensionData k E.Q := { Q := E.Q, big := E.big, i := AlgHom.id k E.Q, iso := fun _ => rfl }
  have h0 := hsE E0 Y.S ⟨rfl, fun h h' hh => by
    obtain rfl : h' = h := Subtype.ext hh
    ext I; simp [E0]⟩ a a' ha ha'
  simpa [E0] using h0

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
