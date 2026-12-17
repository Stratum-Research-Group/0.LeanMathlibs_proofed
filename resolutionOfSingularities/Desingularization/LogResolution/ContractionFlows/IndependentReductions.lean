import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.TaylorSubstitution
import Desingularization.LogResolution.ContractionFlows.AevalMonomialExpansion
import Desingularization.LogResolution.ContractionFlows.BasisCoordinateSums
import Desingularization.LogResolution.ContractionFlows.StartAnchor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

namespace FiberSystemReductions
open Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma coeffNormLeOne_bind₁ {σ τ' : Type} (f : σ → MvPolynomial τ' Q) (hf : ∀ b, Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne (f b))
    (G : MvPolynomial σ Q) (hG : Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne G) : Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.CoeffNormLeOne (MvPolynomial.bind₁ f G) := by
  classical
  have e : MvPolynomial.bind₁ f G =
      ∑ α ∈ G.support, MvPolynomial.C (G.coeff α) * ∏ b ∈ α.support, f b ^ α b := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => MvPolynomial.bind₁_monomial f α _
  rw [e]
  exact coeffNormLeOne_sum _ _ fun α _ => coeffNormLeOne_mul (coeffNormLeOne_C (hG α)) (coeffNormLeOne_prod _ _ fun b _ => coeffNormLeOne_pow (hf b) _)

lemma aeval_map_map {P : Type u} [NormedField P] {σ τ' : Type} (i : P →+* Q)
    (g : σ → MvPowerSeries τ' P) (G : MvPolynomial σ P) :
    MvPolynomial.aeval (fun b => MvPowerSeries.map i (g b)) (G.map i) =
      MvPowerSeries.map i (MvPolynomial.aeval g G) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_comp_left]
  have h : (algebraMap Q (MvPowerSeries τ' Q)).comp i =
      (MvPowerSeries.map i).comp (algebraMap P (MvPowerSeries τ' P)) :=
    RingHom.ext fun c => by simp [MvPowerSeries.algebraMap_apply]
  rw [h]
  rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

theorem independentReductions_of_isFiberSystem [Fact p.Prime] [CharP k p] (hT3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsEtaleExtensionContainingFrame.{u} p)
    (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p) (hAbs : ExistsNormDetectingResidueCoords.{u})
    (hres : (∀ x y, Y.T.restrictTaylor (x + y) = Y.T.restrictTaylor x + Y.T.restrictTaylor y ∧ Y.T.restrictTaylor (x * y) = Y.T.restrictTaylor x * Y.T.restrictTaylor y) ∧
      (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.T.restrictTaylor x) ∧ constantCoeff (Y.T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Y.T.restrictTaylor x) = ‖x‖) ∧
      (∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restrictTaylor x = C x.1) ∧ (∀ x ∈ Y.T.toUltrametricSetting.adjoinRangeClosure, x ∈ Y.T.KK) ∧
      ∀ x : Y.T.KK, x.1 ∈ Y.T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.T.restrictTaylor x))
    (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hw : Δ.IsWound)
    (hRel : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusion p Δ.Fr)
    (hZle : ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K', (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
      ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
        Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M)
    (Z : FlowStartData W) (halc : ∃ alc : Y.T.an.kst →+* Z.Kb, IsStartAnchor Z F Δ alc) {m : ℕ} (hm : m = n - (j + 1) + 1)
    (yb : Fin m → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hfib : IsFiberSystem (baseSubfield k t j) yb η Ψ)
    (hdisp : ∃ I, ‖coeff I (normalizedDisplacement Ψ (lastCoord t hj) (W.lam : P))‖ = 1)
    (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l) :
    Z.HasIndependentReductions fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  subst hm
  classical
  obtain ⟨τ, hτ, hτΨ⟩ := hfib.univ Z.E.Q Z.E.i Z.E.iso (Fin (n - (j + 1))) (hullExpansionInExt Z) (isContractingPolydisc_hullExpansionInExt Z)
  set R := lineSubstTaylor Z Ψ l hl with hR
  obtain ⟨ze, hze, hrow⟩ := hZle
  obtain ⟨alc, halc⟩ := halc
  obtain ⟨M', hMu, hMW, halg⟩ := exists_isUnit_det_near_embedding_isAlgebraic Z hT3 hON F Δ hw hRel ze hze hrow alc halc
  obtain ⟨x, V, hV, hx, hxV⟩ := exists_coords_basis_eq_sum_mul Z F Δ M' hMu hMW halg
  obtain ⟨yP, hyI, hyind, hyapp⟩ :=
    exists_coeffNormLeOne_independent_approx_basis Y.T F hres (fun b => ⟨F.x b, basis_mem_ambientField F b⟩) (fun _ => rfl)
  have hyQind := exists_norm_coeff_le_aeval_map_of_isometry (Z.E.i : P →+* Z.E.Q) Z.E.iso yP hyI hyind
  have hKsN : Z.κ.fieldRange ≤ Z.N := by rintro _ ⟨g, rfl⟩; exact coeffFieldEmbedding_mem_ambientField Z g
  have hLrN : groundImageSubring Z ≤ Z.N.toSubring := by rintro _ ⟨h, rfl⟩; exact embedding_mem_ambientField Z (Y.T.L_le h)
  have honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Z.κ.fieldRange, ‖c‖ = ρ := by
    intro ρ hρ
    obtain ⟨x₀, hx₀P, hx₀⟩ := Y.T.P₀_onto ρ hρ
    exact ⟨Z.κ ⟨x₀, Y.T.le₁ hx₀P⟩, ⟨_, rfl⟩, by rw [Z.κ_iso]; exact hx₀⟩
  have hRKs : ∀ a : Z.N, (a : Z.E.Q) ∈ Z.κ.fieldRange → R a = C (a : Z.E.Q) := by
    rintro a ⟨g, hg⟩; exact lineSubstTaylor_of_eq_coeffFieldEmbedding Z Ψ l hl a g hg.symm
  have hb0le : ‖Z.b₀‖ ≤ 1 := by
    have h0 := (Z.opbN.2 (fun _ => 0) (fun _ => 0)).2 (.inr 0)
    rwa [Z.ε_eq.2 0] at h0
  have hb0unit : ∃ I, I ≠ 0 ∧ ‖coeff I (R Z.b₀)‖ = 1 := by
    obtain ⟨I, hI⟩ := hdisp
    have hI0 : I ≠ 0 := by
      rintro rfl
      simp [normalizedDisplacement] at hI
    refine ⟨I, hI0, ?_⟩
    have e1 : coeff I (R Z.b₀) = (Z.E.i W.lam)⁻¹ * Z.E.i (coeff I (Ψ (lastCoord t hj))) := by
      rw [hR, lineSubstTaylor_variableImage]; simp [coeff_C, hI0, coeff_map]
    have e2 : coeff I (normalizedDisplacement Ψ (lastCoord t hj) (W.lam : P)) = (W.lam : P)⁻¹ * coeff I (Ψ (lastCoord t hj)) := by
      simp [normalizedDisplacement, coeff_C, hI0]
    rw [e1, norm_mul, norm_inv, Z.E.iso, Z.E.iso, ← norm_inv, ← norm_mul, ← e2, hI]
  have hb0τ : (subst τ (R Z.b₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q) = C (Z.b₀ : Z.E.Q) :=
    (doubleSubstTaylor_apply Z Ψ l hl τ hτ _).symm.trans (doubleSubstTaylor_variableImage Z Ψ l hl τ hτ hτΨ)
  have hyQapp : ∀ l', ∃ G : MvPolynomial (Fin Δ.Fr.m) Z.E.Q, (∀ I, ‖G.coeff I‖ ≤ 1) ∧
      ∀ I, ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (yP l') -
        MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q)) G)‖ < 1 := by
    intro l'
    obtain ⟨Gl, hGl, hGapp⟩ := hyapp l'
    let subs : Fin F.M → MvPolynomial (Fin Δ.Fr.m) Z.E.Q := fun b =>
      ∑ a, MvPolynomial.C ((V (Fin.cast Δ.em.symm b) a : Z.Kb) : Z.E.Q) * MvPolynomial.X a
    refine ⟨MvPolynomial.bind₁ subs (Gl.map (Z.E.i : P →+* Z.E.Q)), ?_, fun I => ?_⟩
    · exact coeffNormLeOne_bind₁ subs (fun b => coeffNormLeOne_sum _ _ fun a _ => coeffNormLeOne_mul (coeffNormLeOne_C (hV _ a)) (coeffNormLeOne_X a))
        _ (fun I => by rw [MvPolynomial.coeff_map]; exact (Z.E.iso _).trans_le (hGl I).2)
    · have hsubs : ∀ b, MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q))
            (subs b) = map (Z.E.i : P →+* Z.E.Q) (Y.T.restrictTaylor ⟨F.x b, basis_mem_ambientField F b⟩) := by
        intro b
        set b' := Fin.cast Δ.em.symm b with hb'
        let w : Z.N := ∑ a, (⟨((V b' a : Z.Kb) : Z.E.Q), Z.Kb_le (V b' a).2⟩ : Z.N) * x a
        have hw : (w : Z.E.Q) = Z.E.i (F.x b) := by
          have h1 := hxV b'
          rw [show Fin.cast Δ.em b' = b by simp [hb']] at h1
          rw [h1]; simp [w]
        rw [← doubleSubstTaylor_of_eq_basis Z Ψ l hl τ hτ hτΨ hres.2.2.1 F b w hw]
        simp only [subs, w, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [doubleSubstTaylor_of_mem_coeffSubfield Z Ψ l hl τ hτ hτΨ _ (V b' a).2, doubleSubstTaylor_apply]
        simp [MvPowerSeries.algebraMap_apply]
        rfl
      rw [MvPolynomial.aeval_bind₁, funext hsubs, aeval_map_map, ← map_sub, coeff_map]
      show ‖Z.E.i _‖ < 1
      rw [Z.E.iso]; exact hGapp I
  obtain ⟨z, hz, hzind⟩ := hAbs Z.E.Q Z.κ.fieldRange Z.N (groundImageSubring Z) (n - (j + 1)) Δ.Fr.m R τ Z.b₀ x
    (fun l' => map (Z.E.i : P →+* Z.E.Q) (yP l')) hKsN hLrN honto (fun a I => norm_coeff_lineSubstTaylor_le Z Ψ l hl a I)
    (fun a => constantCoeff_lineSubstTaylor Z Ψ l hl a) hRKs (fun a => hτ a) hb0le hb0unit hb0τ (variableImage_mem_compositumSubfield Z) hx hyQapp hyQind
  refine ⟨fun l' => R (z l'), fun l' => ⟨?_, fun I => (norm_coeff_lineSubstTaylor_le Z Ψ l hl _ I).trans (hz l').2⟩, hzind⟩
  exact mem_span_range_of_mem_closure Z.κ.fieldRange Z.N (groundImageSubring Z) hKsN hLrN R
    ((Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.mapAlgHom Z.E.i).toRingHom.comp Ψ.toRingHom) hRKs
    (by rintro a ⟨h, hh⟩; exact ⟨h, lineSubstTaylor_of_eq_embedding_comp Z Ψ l hl a h hh.symm⟩) (z l') (hz l').1

end

end FiberSystemReductions

open Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.FiberSystemReductions Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor in
theorem independentReductionsOfGoodFiber_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsEtaleExtensionContainingFrame.{u} p) (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p)
    (hRelC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtFlatLevels p k) (hZleC : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsSmallFrameCoordsAtFlatLevels p k)
    (hAlc : StartAnchorExists k p) (hAbs : ExistsNormDetectingResidueCoords.{u}) (hLift : ExistsLiftOfCentred k p) (hRes : DeckTransformations.RestrictionIsometricRingHom k p) :
    IndependentReductionsOfGoodFiber k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw W Z y Ψ hG
  obtain ⟨-, hfib, hdisp⟩ := hG
  let Ψ₂ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q := (Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.mapAlgHom Z.E.i).comp Ψ
  have hctr : IsContractingPolydisc (baseSubfield k t j) (Z.E.i.comp η) Ψ₂ := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · show constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Ψ h)) = _
      rw [constantCoeff_map, hfib.ctr.const]; rfl
    · show ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (Ψ h))‖ ≤ ‖Z.E.i (η h)‖
      rw [coeff_map]
      show ‖Z.E.i _‖ ≤ _
      rw [Z.E.iso, Z.E.iso]; exact hfib.ctr.contr h I
    · show map (Z.E.i : P →+* Z.E.Q) (Ψ b) = _
      rw [hfib.ctr.cst b hb, map_C]; rfl
  obtain ⟨l, hl⟩ := hLift K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap W Z (n - j) Ψ₂ hctr
  exact independentReductions_of_isFiberSystem hT3 hON hAbs (hRes K P η n 0 (j + 1) (n - (j + 1)) Y.T) F Δ hw
    (hRelC K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw)
    (hZleC K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw) Z
    (hAlc K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap F Δ hw W Z) (by omega)
    y Ψ hfib hdisp l hl

end Desingularization.LogResolution.ArtinSchreierFlows
