import Desingularization.LogResolution.OrthonormalFrames.QuotientRelationFlatness
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def HasSameBlockOnFibers (k : Type u) [Field k] (p : ℕ) : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    SameBlock S'' hj a a'

def HasBlockNormConstantOnFibers (k : Type u) [Field k] (p : ℕ) : Prop := ForallInductionState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckTransformProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M), blockNorm S'' hj a c h = blockNorm S'' hj a' c h

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem sameBlockOnFibers_of_blockNormConstantOnFibers (hTL : FiberSystems.TowerProperties.{u} p) (hB : HasBlockNormConstantOnFibers k p) : HasSameBlockOnFibers k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha'
    heq
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ r Y.w (Y.tow r hr)).1
  exact ⟨quotientRel_flat_of_evalTsum_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 (fun m => hq.1 m) a a' ha ha' heq,
    hB K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq⟩

theorem taylorDataTransportsState_of_sameBlockOnFibers [Fact p.Prime] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p) (hTL : FiberSystems.TowerProperties.{u} p)
    (hU : FiberSystems.IsometryExtends.{u}) (hinv : HasSameBlockOnFibers k p) : TaylorDataTransportsState k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hdeck E L Y
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hEM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q hEM r Y.w (Y.tow r hr)).1
  obtain ⟨g, hg, hgη⟩ := hLC K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y
  have hsE : ∀ (E' : BigIsometricExtension k E.Q) (S'' : TangentModelData p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' →
      ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) ↔
        QuotientRel S'' hj κ a a') := by
    intro E' S'' hBC'' a a' ha ha'
    have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
    obtain ⟨g', hg', hg'i⟩ := exists_isIsometric_algEquiv_extension hU ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩ E'.i E'.iso g hg
    refine evalTsum_tower_eq_iff_quotientRel hConj hBC hTL v G ι n t s e' j hj S κ w β hv hF hP hsm hst E L Y E'.Q E'.big E'.i E'.iso g' hg'
      (fun h => by rw [hg'i, hgη]) (E'.i.comp L.η) (fun h => rfl) S'' hBC''.1 ?_ a a' ha ha'
    intro hκ
    cases κ
    · exact absurd rfl hκ
    · exact hinv K P v G ι n t s e' j hj S .inv w β hv hF hsj hP hJ hsm hH3 hst rfl (hdeck rfl) E L Y E' S'' hBC''
    · exact quotientRel_flat_of_evalTsum_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 fun m => (hq.1 m)
  refine ⟨state_hasNormDetectingFibers hConj hBC hLC v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y,
    ⟨hq, ⟨r, Y.tow r hr⟩, Y.fac, fun a a' ha ha' => ?_, hsE⟩⟩
  let E0 : BigIsometricExtension k E.Q := { Q := E.Q, big := E.big, i := AlgHom.id k E.Q, iso := fun _ => rfl }
  have h0 := hsE E0 Y.S ⟨rfl, fun h h' hh => by
    obtain rfl : h' = h := Subtype.ext hh
    ext I; simp [E0]⟩ a a' ha ha'
  simpa [E0] using h0

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
