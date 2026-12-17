import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.TaylorSubstLine
import Desingularization.SemistableReduction.PthRootSeries.AevalCoeffBounds
import Desingularization.SemistableReduction.PthRootSeries.NormalizedCoords
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs

namespace TaylorLineSubstitution

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma polyCoeffsNormLeOne_bind₁ {σ τ' : Type} (f : σ → MvPolynomial τ' Q) (hf : ∀ b, PolyCoeffsNormLeOne (f b))
    (G : MvPolynomial σ Q) (hG : PolyCoeffsNormLeOne G) : PolyCoeffsNormLeOne (MvPolynomial.bind₁ f G) := by
  classical
  have e : MvPolynomial.bind₁ f G =
      ∑ α ∈ G.support, MvPolynomial.C (G.coeff α) * ∏ b ∈ α.support, f b ^ α b := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => MvPolynomial.bind₁_monomial f α _
  rw [e]
  exact polyCoeffsNormLeOne_sum _ _ fun α _ =>
    polyCoeffsNormLeOne_mul (polyCoeffsNormLeOne_C (hG α)) (polyCoeffsNormLeOne_prod _ _ fun b _ => polyCoeffsNormLeOne_pow (hf b) _)

lemma aeval_map_eq_map_aeval {P : Type u} [NormedField P] {σ τ' : Type} (i : P →+* Q)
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
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y}

theorem hasIndependentReductions_of_isLiftToDisc [Fact p.Prime] [CharP k p] (hT3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hAbs : ExistsResidueCoordinates.{u})
    (hres : (∀ x y, Y.T.restriction (x + y) = Y.T.restriction x + Y.T.restriction y ∧ Y.T.restriction (x * y) = Y.T.restriction x * Y.T.restriction y) ∧
      (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.T.restriction x) ∧ constantCoeff (Y.T.restriction x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Y.T.restriction x) = ‖x‖) ∧
      (∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restriction x = C x.1) ∧ (∀ x ∈ Y.T.toTangentSetting.adjoinClosure, x ∈ Y.T.KK) ∧
      ∀ x : Y.T.KK, x.1 ∈ Y.T.toTangentSetting.adjoinClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.T.restriction x))
    (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (hw : Δ.IsWound) (Z : FlowStartData W) {m : ℕ} (hm : m = n - (j + 1) + 1)
    (yb : Fin m → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hfib : IsUniversalPolydiscFiber (adjoinInitial k t j) yb η Ψ)
    (hdisp : ∃ I, ‖coeff I (normalizedDisplacement Ψ (lastInitialCoord t hj) (W.lam : P))‖ = 1)
    (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToDisc (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l) :
    Z.HasIndependentReductions fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  subst hm
  classical
  obtain ⟨τ, hτ, hτΨ⟩ := hfib.univ Z.E.Q Z.E.i Z.E.iso (Fin (n - (j + 1))) (hullInCarrier Z) (hullInCarrier_isContractiveFiberMap Z)
  set R := taylorSubstLine Z Ψ l hl with hR
  obtain ⟨M', hMu, hMW, halg⟩ := exists_isUnit_det_matrixDistLe_isAlgebraic Z hT3 F Δ hw
  obtain ⟨x, V, hV, hx, hxV⟩ := exists_normalized_coords_of_basis Z F Δ M' hMu hMW halg
  obtain ⟨yP, hyI, hyind, hyapp⟩ :=
    exists_independent_approx_by_restriction Y.T F hres (fun b => ⟨F.x b, basis_mem_ambientField F b⟩) (fun _ => rfl)
  have hyQind := exists_norm_coeff_le_aeval_map_of_isometry (Z.E.i : P →+* Z.E.Q) Z.E.iso yP hyI hyind
  have hKsN : Z.κ.fieldRange ≤ Z.N := by
    rintro _ ⟨g, rfl⟩
    exact coeffEmbedding_mem_seriesField Z g
  have hLrN : imageSubring Z ≤ Z.N.toSubring := by
    rintro _ ⟨h, rfl⟩
    exact embedding_mem_seriesField Z (Y.T.L_le h)
  have honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Z.κ.fieldRange, ‖c‖ = ρ := by
    intro ρ hρ
    obtain ⟨x₀, hx₀P, hx₀⟩ := Y.T.P₀_onto ρ hρ
    exact ⟨Z.κ ⟨x₀, Y.T.le₁ hx₀P⟩, ⟨_, rfl⟩, by rw [Z.κ_iso]; exact hx₀⟩
  have hRKs : ∀ a : Z.N, (a : Z.E.Q) ∈ Z.κ.fieldRange → R a = C (a : Z.E.Q) := by
    rintro a ⟨g, hg⟩
    exact taylorSubstLine_coeffEmbedding Z Ψ l hl a g hg.symm
  have hb0le : ‖Z.b₀‖ ≤ 1 := by
    have h0 := (Z.opbN.2 (fun _ => 0) (fun _ => 0)).2 (.inr 0)
    rwa [Z.ε_eq.2 0] at h0
  have hb0unit : ∃ I, I ≠ 0 ∧ ‖coeff I (R Z.b₀)‖ = 1 := by
    obtain ⟨I, hI⟩ := hdisp
    have hI0 : I ≠ 0 := by
      rintro rfl
      simp [normalizedDisplacement] at hI
    refine ⟨I, hI0, ?_⟩
    have e1 : coeff I (R Z.b₀) = (Z.E.i W.lam)⁻¹ * Z.E.i (coeff I (Ψ (lastInitialCoord t hj))) := by
      rw [hR, taylorSubstLine_variableValue]
      simp [coeff_C, hI0, coeff_map]
    have e2 : coeff I (normalizedDisplacement Ψ (lastInitialCoord t hj) (W.lam : P)) = (W.lam : P)⁻¹ * coeff I (Ψ (lastInitialCoord t hj)) := by
      simp [normalizedDisplacement, coeff_C, hI0]
    rw [e1, norm_mul, norm_inv, Z.E.iso, Z.E.iso, ← norm_inv, ← norm_mul, ← e2, hI]
  have hb0τ : (subst τ (R Z.b₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q) = C (Z.b₀ : Z.E.Q) :=
    (taylorSubstLineVertical_apply Z Ψ l hl τ hτ _).symm.trans (taylorSubstLineVertical_variableValue Z Ψ l hl τ hτ hτΨ)
  have hyQapp : ∀ l', ∃ G : MvPolynomial (Fin Δ.Fr.m) Z.E.Q, (∀ I, ‖G.coeff I‖ ≤ 1) ∧
      ∀ I, ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (yP l') -
        MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q)) G)‖ < 1 := by
    intro l'
    obtain ⟨Gl, hGl, hGapp⟩ := hyapp l'
    let subs : Fin F.M → MvPolynomial (Fin Δ.Fr.m) Z.E.Q := fun b =>
      ∑ a, MvPolynomial.C ((V (Fin.cast Δ.em.symm b) a : Z.Kb) : Z.E.Q) * MvPolynomial.X a
    refine ⟨MvPolynomial.bind₁ subs (Gl.map (Z.E.i : P →+* Z.E.Q)), ?_, fun I => ?_⟩
    · exact polyCoeffsNormLeOne_bind₁ subs
        (fun b => polyCoeffsNormLeOne_sum _ _ fun a _ => polyCoeffsNormLeOne_mul (polyCoeffsNormLeOne_C (hV _ a)) (polyCoeffsNormLeOne_X a))
        _ (fun I => by rw [MvPolynomial.coeff_map]; exact (Z.E.iso _).trans_le (hGl I).2)
    · have hsubs : ∀ b, MvPolynomial.aeval (fun a => (subst τ (R (x a)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q))
            (subs b) = map (Z.E.i : P →+* Z.E.Q) (Y.T.restriction ⟨F.x b, basis_mem_ambientField F b⟩) := by
        intro b
        set b' := Fin.cast Δ.em.symm b with hb'
        let w : Z.N := ∑ a, (⟨((V b' a : Z.Kb) : Z.E.Q), Z.Kb_le (V b' a).2⟩ : Z.N) * x a
        have hw : (w : Z.E.Q) = Z.E.i (F.x b) := by
          have h1 := hxV b'
          rw [show Fin.cast Δ.em b' = b by simp [hb']] at h1
          rw [h1]
          simp [w]
        rw [← taylorSubstLineVertical_basis_eq_map_restriction Z Ψ l hl τ hτ hτΨ hres.2.2.1 F b w hw]
        simp only [subs, w, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [taylorSubstLineVertical_of_mem_baseField Z Ψ l hl τ hτ hτΨ _ (V b' a).2, taylorSubstLineVertical_apply]
        simp [MvPowerSeries.algebraMap_apply]
        rfl
      rw [MvPolynomial.aeval_bind₁, funext hsubs, aeval_map_eq_map_aeval, ← map_sub, coeff_map]
      show ‖Z.E.i _‖ < 1
      rw [Z.E.iso]
      exact hGapp I
  obtain ⟨z, hz, hzind⟩ := hAbs Z.E.Q Z.κ.fieldRange Z.N (imageSubring Z) (n - (j + 1)) Δ.Fr.m R τ Z.b₀ x
    (fun l' => map (Z.E.i : P →+* Z.E.Q) (yP l')) hKsN hLrN honto (fun a I => norm_coeff_taylorSubstLine_le Z Ψ l hl a I)
    (fun a => constantCoeff_taylorSubstLine Z Ψ l hl a) hRKs (fun a => hτ a) hb0le hb0unit hb0τ (variableValue_mem_compositumField Z) hx
    hyQapp hyQind
  refine ⟨fun l' => R (z l'), fun l' => ⟨?_, fun I => (norm_coeff_taylorSubstLine_le Z Ψ l hl _ I).trans (hz l').2⟩, hzind⟩
  exact mem_span_range_of_mem_closure Z.κ.fieldRange Z.N (imageSubring Z) hKsN hLrN R
    ((mapAlgHom Z.E.i).toRingHom.comp Ψ.toRingHom) hRKs
    (by rintro a ⟨h, hh⟩; exact ⟨h, taylorSubstLine_eq_map_of_eq_embedding Z Ψ l hl a h hh.symm⟩) (z l') (hz l').1

end

end TaylorLineSubstitution

open Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution in
theorem woundFiberIndependent_of_fiberSystemLifts {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hAbs : ExistsResidueCoordinates.{u}) (hLift : ExistsLiftToDiscOfContractive k p) (hRes : AffinoidFrames.RestrictionIsometric k p) :
    HasIndependentReductionsOfWound k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y F Δ hw W Z y Ψ hG
  obtain ⟨-, hfib, hdisp⟩ := hG
  let Ψ₂ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q := (Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution.mapAlgHom Z.E.i).comp Ψ
  have hctr : IsContractivePolydiscMap (adjoinInitial k t j) (Z.E.i.comp η) Ψ₂ := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · show constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Ψ h)) = _
      rw [constantCoeff_map, hfib.ctr.const]
      rfl
    · show ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (Ψ h))‖ ≤ ‖Z.E.i (η h)‖
      rw [coeff_map]
      show ‖Z.E.i _‖ ≤ _
      rw [Z.E.iso, Z.E.iso]
      exact hfib.ctr.contr h I
    · show map (Z.E.i : P →+* Z.E.Q) (Ψ b) = _
      rw [hfib.ctr.cst b hb, map_C]
      rfl
  obtain ⟨l, hl⟩ := hLift K P v η n t s j hj hv hfr hsj Y W Z (n - j) Ψ₂ hctr
  exact hasIndependentReductions_of_isLiftToDisc hT3 hAbs (hRes K P η n 0 (j + 1) (n - (j + 1)) Y.T hfr.vff.1) F Δ hw Z (by omega)
    y Ψ hfib hdisp l hl

end Desingularization.SemistableReduction.ArtinSchreierDiscs
