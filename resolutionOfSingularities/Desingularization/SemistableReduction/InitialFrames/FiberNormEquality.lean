import Desingularization.SemistableReduction.InitialFrames.IsometricExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def SameFiberNormOfTowerEvalEq (k : Type u) [Field k] (p : ℕ) : Prop := ForallTowerState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : PowerSeriesModel p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    HasSameFiberSupNorms S'' hj a a'

def FiberNormEqOfTowerEvalEq (k : Type u) [Field k] (p : ℕ) : Prop := ForallTowerState k p fun {_ P _ _ _ _ _ _ _ t j} hj S κ w =>
  κ = .inv → DeckProperties S hj → ∀ (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    (S'' : PowerSeriesModel p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
    ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M), fiberCombinationSupNorm S'' hj a c h = fiberCombinationSupNorm S'' hj a' c h

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem sameFiberNormOfTowerEvalEq_of_fiberNormEqOfTowerEvalEq (hTL : UniversalPolydiscs.TowerProperties.{u} p) (hB : FiberNormEqOfTowerEvalEq k p) : SameFiberNormOfTowerEvalEq k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q ⟨E.big.ac, E.big.sph, E.big.onto⟩ r Y.w (Y.tow r hr)).1
  exact ⟨discQuotientRel_flat_of_evalAt_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 (fun m => hq.1 m) a a' ha ha' heq,
    hB K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha' heq⟩

theorem taylorExpansionPreservesState_of_sameFiberNorm (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataPointConjugate k p) (hTL : UniversalPolydiscs.TowerProperties.{u} p)
    (hU : UniversalPolydiscs.IsometryExtends.{u}) (hinv : SameFiberNormOfTowerEvalEq k p) : TaylorExpansionPreservesState k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hdeck E L Y
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hEM : UniversalPolydiscs.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q hEM r Y.w (Y.tow r hr)).1
  obtain ⟨g, hg, hgη⟩ := hLC K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y
  have hsE : ∀ (E' : BigIsometricExtension k E.Q) (S'' : PowerSeriesModel p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' →
      ∀ a a' : Fin j → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) ↔
        DiscQuotientRel S'' hj κ a a') := by
    intro E' S'' hBC'' a a' ha ha'
    have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
    obtain ⟨g', hg', hg'i⟩ := exists_isIsometric_algEquiv_extending hU ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩ E'.i E'.iso g hg
    refine evalAt_tower_eq_iff_discQuotientRel hConj hBC hTL v ι n t s j hj S κ w β hv hF hP hst E L Y E'.Q E'.big E'.i E'.iso g' hg'
      (fun h => by rw [hg'i, hgη]) (E'.i.comp L.η) (fun h => rfl) S'' hBC''.1 ?_ a a' ha ha'
    intro hκ
    cases κ
    · exact absurd rfl hκ
    · exact hinv K P v ι n t s j hj S .inv w β hv hF hsj hP hJ hst rfl (hdeck rfl) E L Y E' S'' hBC''
    · exact discQuotientRel_flat_of_evalAt_tower_eq Y (E'.i : E.Q →+* E'.Q) (fun x => E'.iso x) S'' hBC''.2 fun m => (hq.1 m)
  refine ⟨state_hasNormPreservingFiberCoords_of_isQuotientCoordinates hConj hBC hLC v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y,
    ⟨hq, ⟨r, Y.tow r hr⟩, Y.fac, fun a a' ha ha' => ?_, hsE⟩⟩
  let E0 : BigIsometricExtension k E.Q := { Q := E.Q, big := E.big, i := AlgHom.id k E.Q, iso := fun _ => rfl }
  have h0 := hsE E0 Y.S ⟨rfl, fun h h' hh => by
    obtain rfl : h' = h := Subtype.ext hh
    ext I; simp [E0]⟩ a a' ha ha'
  simpa [E0] using h0

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
