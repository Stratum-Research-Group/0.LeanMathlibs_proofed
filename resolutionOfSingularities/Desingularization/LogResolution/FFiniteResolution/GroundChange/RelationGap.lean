import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def CharPBigField : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ => CharP P p

def NumVarPBasisEq : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j _} s e' Y => j = s → j < n →
  Y.T.an.e'' = e'

def ExistsOrthoPBasisScaling : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η n _ j _} s _ Y => j = s → j < n →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), ∃ z t lam : Fin Δ.Fr.j → Y.T.K', Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z ∧
    (∀ a, (t a : P) = η (Y.T.tb (Fin.cast Y.T.l_eqj.symm <| Fin.cast Δ.ej a))) ∧ (∀ a, lam a ∈ Δ.Fr.P ∧ lam a ≠ 0 ∧ t a = lam a * z a) ∧
    ∀ i, ∃ a, Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩ = t a

def RelationGapHypotheses : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j _} s _ Y => j = s → j < n →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
    IsFrameValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) ∧
    IsPIndependentOverRestrictedValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) ∧
    (∀ i, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.relationsAtZero i) = 0) ∧
    ∀ G : MvPowerSeries (Fin Δ.Fr.m) Y.T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted G →
      (evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) G = 0 ↔ Δ.Fr.MemIdealRelationsAtZeroWithUnit G)

def ExistsGaussExtensionInBigField : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η n _ j _} s e' Y => 1 ≤ e' → j = s → j < n →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
  ∀ t : Fin Δ.Fr.j → Y.T.K', (∀ a, (t a : P) = η (Y.T.tb (Fin.cast Y.T.l_eqj.symm <| Fin.cast Δ.ej a))) →
  ∀ ρ' : ℝ, Y.T.an.ρ < ρ' → 0 < ρ' → ρ' < 1 →
  ∃ (Yv : Fin Δ.Fr.e'' → P) (alp : Y.T.an.kst →+* P) (Eplus : Subfield P),
    (∀ b, ‖Yv b‖ = ρ') ∧
    (∀ b (m : ℕ) (g : Fin m → Y.T.K'), ‖∑ i, (g i : P) * Yv b ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ρ' ^ (i : ℕ)) ∧
    (∀ b, alp (Δ.Fr.ss b) = ((Δ.Fr.al (Δ.Fr.ss b) : Y.T.K') : P) + Yv b) ∧
    (∀ i, alp (Δ.Fr.s0 i) = ((Δ.Fr.al (Δ.Fr.s0 i) : Y.T.K') : P)) ∧
    (∀ x, ‖alp x - ((Δ.Fr.al x : Y.T.K') : P)‖ ≤ ρ') ∧
    IsClosed (Eplus : Set P) ∧ (∀ a, ((t a : Y.T.K') : P) ∈ Eplus) ∧ (∀ x, alp x ∈ Eplus) ∧
    (∃ x ∈ Eplus, x ≠ 0 ∧ ‖x‖ ≠ 1) ∧
    ∀ b ∈ Eplus, b ≠ 0 → ∃ b' ∈ Y.T.K', ‖b - b'‖ < ‖b‖

def ExistsIsometricPairMovingGaussElement : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] (K' Eplus : Subfield P) (Y₁ θ : P) (ρ' : ℝ),
    0 < ρ' → ρ' < 1 → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) →
    (∀ b ∈ Eplus, b ≠ 0 → ∃ b' ∈ K', ‖b - b'‖ < ‖b‖) →
    ‖Y₁‖ = ρ' → (∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * Y₁ ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ρ' ^ (i : ℕ)) →
    IsSeparable Eplus θ →
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (i₁ i₂ : P →+* Ω),
      (∀ x, ‖i₁ x‖ = ‖x‖ ∧ ‖i₂ x‖ = ‖x‖) ∧ (∀ x ∈ Eplus ⊔ Subfield.closure {θ}, i₁ x = i₂ x) ∧ ‖i₁ Y₁ - i₂ Y₁‖ = ρ'

def NormAnchorValueDiffLeRadius : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ _ n _ j _} s _ Y => j = s → j < n →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (i₁ i₂ : P →+* Ω) (t : Fin Δ.Fr.j → Y.T.K'),
    (∀ x, ‖i₁ x‖ = ‖x‖ ∧ ‖i₂ x‖ = ‖x‖) →
    PairAgreesWithRelationCoeffs (fun a => ((t a : Y.T.K') : P)) (Δ.Fr.a.map Y.T.K'.subtype) (fun a => ‖((Δ.Fr.M a a : Y.T.K') : P)‖⁻¹)
      ((Matrix.of fun a l => ((Δ.Fr.M a a)⁻¹ * Δ.Fr.M a l : Y.T.K')).map Y.T.K'.subtype) i₁ i₂ →
    ∀ b, ‖i₂ ((Δ.Fr.al (Δ.Fr.ss b) : Y.T.K') : P) - i₁ ((Δ.Fr.al (Δ.Fr.ss b) : Y.T.K') : P)‖ ≤ Y.T.an.ρ

theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

theorem embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq (hR : AnchorsEqOfClosePIndepValues.{u} p) {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    [CompleteSpace E] [NormedField Pf] [IsUltrametricDist Pf] [CompleteSpace Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) (hsph : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E)) (hι : ∀ y, ‖ι y‖ = ‖y‖)
    (hFV : IsFrameValues p F ι x) (hInd : IsPIndependentOverRestrictedValues p F ι x) (hF0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (hN : ∀ G : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalFrame ι x G = 0 ↔ F.MemIdealRelationsAtZeroWithUnit G)) : EmbeddingPairsAgreeOnRelationCoeffs p F :=
  hR E Pf κ F ι x hsph hι hFV hInd hF0 hN

theorem notWoundOfRemovedPos_of_anchorsEqOfClosePIndepValues (hCh : CharPBigField k p) (hEpp : NumVarPBasisEq k p) (hOrthoScaling : ExistsOrthoPBasisScaling k p) (hRelationGap : RelationGapHypotheses k p)
    (hKP : ExistsGaussExtensionInBigField k p) (hMP : ExistsIsometricPairMovingGaussElement.{u}) (hEx : NormAnchorValueDiffLeRadius k p) (hEP : SeparablePairAgreementDiagonalNormalized.{u} p) (hRG : AnchorsEqOfClosePIndepValues.{u} p)
    (hOS : OrthonormalXZeroEqOneOfIsometry.{u} p) : NotWoundOfRemovedPos k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y he' hjs hjn hD F Δ hO hW
  have : CharP P p := hCh K P v G η n t s e' j hj hη hFr hsj Y
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hKc : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have : CharP Y.T.K' p := inferInstance
  have hKcl : IsClosed (Y.T.K' : Set P) := (completeSpace_coe_iff_isComplete.mp hKc).isClosed
  have hsphT := sphericallyComplete_top Y.T.sph
  obtain ⟨z, tt, lam, hz, htt, hlam, htI⟩ := hOrthoScaling K P v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ
  obtain ⟨hFV, hInd, hF0, hnorm⟩ := hRelationGap K P v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO
  have hRel : EmbeddingPairsAgreeOnRelationCoeffs p Δ.Fr :=
    embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq p hRG Δ.Fr Y.T.K'.subtype _ hsphT (fun _ => rfl) hFV hInd hF0 hnorm
  let F' : FrobeniusFiniteFrame p Y.T.K' Y.T.an.kst := { Δ.Fr with u := z, opb := hz }
  have hρl := Y.T.an.ρ_lt
  have hm1 : max Y.T.an.ρ 0 < 1 := max_lt hρl one_pos
  have hm2 : Y.T.an.ρ ≤ max Y.T.an.ρ 0 := le_max_left _ _
  have hm3 : (0 : ℝ) ≤ max Y.T.an.ρ 0 := le_max_right _ _
  obtain ⟨Yv, alp, Eplus, hYn, hYg, halss, hals0, halc, hEcl, htE, halE, hEnt, hEa⟩ :=
    hKP K P v G η n t s e' j hj hη hFr hsj Y he' hjs hjn F Δ hO hW tt htt ((max Y.T.an.ρ 0 + 1) / 2)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨θ, hθ, hpairs⟩ := hEP P Y.T.an.kst Y.T.K' F' tt lam alp ((max Y.T.an.ρ 0 + 1) / 2) Eplus hKcl
    Δ.Ibar_eq hW hRel (fun H _ _ _ T hT => hOS Y.T.K' Y.T.an.kst F' hsphT H T hT) hlam htI (by linarith)
    hals0 halc hEcl htE halE hEnt
  have hb : 0 < Δ.Fr.e'' := by
    rw [Δ.e''_eq, hEpp K P v G η n t s e' j hj hη hFr hsj Y hjs hjn]; omega
  have hKval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.T.K', ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
    exact ⟨x, Y.T.le₁ hx, hxr⟩
  obtain ⟨Ω, _, _, i₁, i₂, hiso, hagree, hmove⟩ := hMP P Y.T.K' Eplus (Yv ⟨0, hb⟩) θ
    ((max Y.T.an.ρ 0 + 1) / 2) (by linarith) (by linarith) hKval hEa (hYn _) (hYg _) hθ
  have hZC := hpairs Ω i₁ i₂ hiso hagree
  have hex := hEx K P v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO Ω i₁ i₂ tt hiso hZC ⟨0, hb⟩
  have h1 := hagree _ (le_sup_left (a := Eplus) (halE (Δ.Fr.ss ⟨0, hb⟩)))
  rw [halss, map_add, map_add] at h1
  have h2 : i₁ (Yv ⟨0, hb⟩) - i₂ (Yv ⟨0, hb⟩) =
      i₂ ((Δ.Fr.al (Δ.Fr.ss ⟨0, hb⟩) : Y.T.K') : P) - i₁ ((Δ.Fr.al (Δ.Fr.ss ⟨0, hb⟩) : Y.T.K') : P) := by
    linear_combination h1
  rw [h2] at hmove
  linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
