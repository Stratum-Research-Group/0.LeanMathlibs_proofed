import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GermGluing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Set
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {tp : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem gluingCondition_of_stepEq_of_local (h : BaseGermAxioms V tp B T) (HS : ExistsPrincipalizingStableModels V tp B T) (HL : WeightedSumModelLocallyEquivalent V tp B T) : StableModelGluesAlongLevelIdeals V tp B T := by
  intro i α β s t hα hβ
  have hπ := h.stab_pi i
  let J : Fin 4 → IdealSheaf k (T.Kf i) :=
    ![α, β, idealAdd α (idealMul β (T.X' i).F.π), idealAdd (idealMul α (T.X' i).F.π) β]
  have hJ : ∀ l, IsStableOnCube V tp B T i (J l) := by
    intro l; fin_cases l
    exacts [hα, hβ, h.stab_add _ _ _ hα (h.stab_mul _ _ _ hβ hπ), h.stab_add _ _ _ (h.stab_mul _ _ _ hα hπ) hβ]
  obtain ⟨B₁, B₂, hB⟩ := HS i 4 J s t hJ
  obtain ⟨M, hM⟩ := HL i B₁.1 B₂.1 α β B₁.2 B₂.2 hα hβ
  have hr : IsStableOnCube V tp B T i (idealAdd (idealMul B₁.1 (idealPow β M)) (idealMul B₂.1 (idealPow α M))) :=
    h.stab_add _ _ _ (h.stab_mul _ _ _ B₁.2 (h.stab_pow _ _ _ hβ)) (h.stab_mul _ _ _ B₂.2 (h.stab_pow _ _ _ hα))
  let r : CubeStableModel V tp B T i := ⟨_, hr⟩
  refine ⟨r, fun w => ?_⟩
  have allJ : ∀ m : CubeStableModel V tp B T i, LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 α w.1 →
      LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 β w.1 →
      LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 unitIdeal w.1 ∧ ∀ l, LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F m.1 (J l) w.1 := by
    intro m ea eb
    have e1 := h.ps_sub i m α hα w ea
    have eπ := h.ps_pi i m w e1
    refine ⟨e1, fun l => ?_⟩
    fin_cases l
    · exact ea
    · exact eb
    · exact h.ps_sup i m _ _ hα (h.stab_mul _ _ _ hβ hπ) w ea ((h.ps_mul i m _ _ hβ hπ w).2 ⟨eb, eπ⟩)
    · exact h.ps_sup i m _ _ (h.stab_mul _ _ _ hα hπ) hβ w ((h.ps_mul i m _ _ hα hπ w).2 ⟨ea, eπ⟩) eb
  refine ⟨fun hle ea eb => ?_, fun hle ea eb => ?_, fun ea eb ea' eb' est => ?_⟩
  · obtain ⟨o, aJ⟩ := allJ s ea eb
    obtain ⟨e1, R, cR, hP⟩ := (hB w).1 o aJ
    have pa := h.ps_trans i s B₁ α hα w e1.1 ea
    have pb := h.ps_trans i s B₁ β hβ w e1.1 eb
    have x := (hM w).1 R cR (hP 0) (hP 1) (hP 2) pa pb hle
    exact pointwiseEqv_trans h r B₁ s w x e1
  · obtain ⟨o, aJ⟩ := allJ t ea eb
    obtain ⟨e2, R, cR, hP⟩ := (hB w).2.1 o aJ
    have pa := h.ps_trans i t B₂ α hα w e2.1 ea
    have pb := h.ps_trans i t B₂ β hβ w e2.1 eb
    have x := (hM w).2.1 R cR (hP 0) (hP 1) (hP 3) pa pb hle
    exact pointwiseEqv_trans h r B₂ t w x e2
  · obtain ⟨o, aJ⟩ := allJ s ea eb
    obtain ⟨o', aJ'⟩ := allJ t ea' eb'
    obtain ⟨e1, -⟩ := (hB w).1 o aJ
    obtain ⟨e2, -⟩ := (hB w).2.1 o' aJ'
    obtain ⟨R, c1, c2, hP⟩ := (hB w).2.2 o o' aJ aJ' est
    have pa := h.ps_trans i s B₁ α hα w e1.1 ea
    have pb := h.ps_trans i s B₁ β hβ w e1.1 eb
    have pa' := h.ps_trans i t B₂ α hα w e2.1 ea'
    have pb' := h.ps_trans i t B₂ β hβ w e2.1 eb'
    have e12 : ModelsSeeEachOther B₁ B₂ w :=
      pointwiseEqv_trans h B₁ s B₂ w e1 (pointwiseEqv_trans h s t B₂ w est ((pointwiseEqv_comm B₂ t w).1 e2))
    obtain ⟨x1, x2⟩ := (hM w).2.2 R c1 c2 (hP 0) (hP 1) pa pb pa' pb' e12
    exact ⟨pointwiseEqv_trans h r B₁ s w x1 e1, pointwiseEqv_trans h r B₂ t w x2 e2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
