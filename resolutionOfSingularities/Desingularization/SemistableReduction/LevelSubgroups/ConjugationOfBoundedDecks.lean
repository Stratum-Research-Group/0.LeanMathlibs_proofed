import Desingularization.SemistableReduction.LevelSubgroups.InverseTransportConjugation
import Desingularization.SemistableReduction.LevelSubgroups.DisplacementEstimates
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

lemma displacementNorm_map {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    displacementNorm (fun m => map i (δ m)) = displacementNorm δ := by
  unfold displacementNorm
  congr 1
  funext m
  rw [← map_X i m, ← map_sub, supNorm_map i hi]

lemma norm_map_sub_map_eq {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (u v : Fin j → P) :
    ‖(fun m => i (u m)) - fun m => i (v m)‖ = ‖u - v‖ := by
  have h : ((fun m => i (u m)) - fun m => i (v m)) = fun m => i ((u - v) m) :=
    funext fun m => by simp
  rw [h, norm_pi_map_eq hi]

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {S' : PowerSeriesModel p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hM hΦ honto hsph hontoQ

theorem exists_ringEquiv_conj_bounded_decks (hA : HasAnalyticFrames S hj) (hE : DeckExistsAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) (hHom' : IsFiberTransitiveUnderIsometries S' hj) (hG' : PointsAreGenericValues S') (ρ : ℝ) {a : Fin j → Q}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map i (baseMap S hj m)) (fun m => map i (baseMap S hj m))
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ displacementNorm δ ≤ ρ})
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ displacementNorm δ ≤ ρ}) := by
  have hA' := hasPointwiseOrthonormalFrames_baseChange hi hM hΦ honto hsph hA
  have hbc := isDeckTransformation_baseChange_and_sameFiberNorm_iff hi hM hΦ honto hsph hontoQ hA hE hac hFZ hJ hHom' hG'
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun m => by simp
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → Q, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]
    split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG' at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := norm_algEquiv_apply hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom' g at' hg hat1 hgh
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hβeq : ∀ m, baseMap S' hj m = map i (baseMap S hj m) := baseMap_baseChange hΦ
  have hmg : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (g.toRingEquiv : Q →+* Q) f = map (g : Q →+* Q) f := fun f => by
    ext I
    simp [coeff_map]
  have hpreTr : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i))) = x := fun x hx => by
    funext i
    have h := congr_fun (evalAt_transport hg hτ hσ hτσ hx) i
    rw [h]
    simp
  refine ⟨g.toRingEquiv, τ, fun m => ?_, ⟨hg, hτ, fun m => ?_, ?_, ?_⟩⟩
  · rw [hτ0 m, hat, dif_pos (by simp)]
    rfl
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (baseMap S hj m)) = map (g.toRingEquiv : Q →+* Q) (map i (baseMap S hj m))
    rw [← hβeq, hτβ m, hmg]
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    have hD := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ
    have hDs := fun x (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) => sameFiberNorm_of_isDeckTransformation hontoQ hA' hD hx
    obtain ⟨hC, hCeq, hCval⟩ := isDeckTransformation_conj_transport hg hτ hτβ hbl hσ hτσ hστ hontoQ hD.1 hD.2.1 hDs
    obtain ⟨δ', hδ', hCδ'⟩ := (hbc.1 _).1 hC
    have hC' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i_1 => map (g : Q →+* Q) (map i (δ i_1))) (τ m)) = map i (δ' m) :=
      fun m => congr_fun hCδ' m
    refine ⟨fun m => map i (δ' m), ⟨δ', ⟨hδ', ?_⟩, rfl⟩, fun m => ?_⟩
    · set w : Fin j → Q := fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (σ i)) with hw
      have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inD_symm_evalAt hg hσ h0D
      have hTw : transport g τ w = 0 := transport_symm_evalAt_eq hg hτ hσ hστ h0D
      have hv := hCval w hwD
      rw [hTw] at hv
      simp only [hC'] at hv
      calc displacementNorm δ' ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ' m)‖ := displacementNorm_le_norm_evalAt_zero honto hA hE hJ hδ'
        _ = ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ' m))‖ := by
            simp only [evalAt_zero_map]
            exact (norm_pi_map_eq hi _).symm
        _ = ‖transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m))) - transport g τ w‖ := by rw [hv, hTw, sub_zero]
        _ ≤ ‖(fun m => g (Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m)))) - fun m => g (w m)‖ :=
            norm_evalAt_sub_evalAt_le (fun m => (hτ.1 m).1) (mem_polydisc_algEquiv_apply hg (mem_polydisc_eval_of_isAutomorphism hD.1 hwD)) (mem_polydisc_algEquiv_apply hg hwD)
        _ = ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum w (map i (δ m))) - w‖ := norm_map_sub_map_eq (i := (g : Q →+* Q)) hg _ _
        _ ≤ displacementNorm (fun m => map i (δ m)) := norm_evalAt_sub_le_displacementNorm hD.1 hwD
        _ = displacementNorm δ := displacementNorm_map hi δ
        _ ≤ ρ := hδρ
    · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ' m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [← hC' m, hCeq m]
      congr 1
  · rintro _ ⟨δ', ⟨hδ', hδ'ρ⟩, rfl⟩
    have hE' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ'
    have hEs := fun x (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) => sameFiberNorm_of_isDeckTransformation hontoQ hA' hE' hx
    obtain ⟨hDd, hDeq, hDval⟩ := isDeckTransformation_conj_transport_symm hg hτ hτβ hbl hσ hτσ hστ hontoQ hE'.1 hE'.2.1 hEs
    obtain ⟨δ, hδ, hDδ⟩ := (hbc.1 _).1 hDd
    have hD' : ∀ m, map (g.symm : Q →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ' m)) (σ m))) = map i (δ m) :=
      fun m => congr_fun hDδ m
    refine ⟨fun m => map i (δ m), ⟨δ, ⟨hδ, ?_⟩, rfl⟩, fun m => ?_⟩
    · set a0 := transport g τ 0 with ha0
      have ha0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a0 := mem_polydisc_transport hg hτ h0D
      have hv := hDval 0 h0D
      simp only [hD'] at hv
      have hD0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ m))) =
          fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i')) := by
        rw [← hv, hpreTr _ (mem_polydisc_eval_of_isAutomorphism (isAutomorphism_map i hi hδ.1) h0D)]
      have h00 : (0 : Fin j → Q) = fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i')) := (hpreTr 0 h0D).symm
      calc displacementNorm δ ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ := displacementNorm_le_norm_evalAt_zero honto hA hE hJ hδ
        _ = ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map i (δ m))‖ := by
            simp only [evalAt_zero_map]
            exact (norm_pi_map_eq hi _).symm
        _ = ‖(fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i'))) -
              fun i' => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i'))‖ := by rw [hD0, ← h00, sub_zero]
        _ = ‖(fun i' => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) (σ i')) - fun i' => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (σ i')‖ :=
            norm_map_sub_map_eq (i := (g.symm : Q →+* Q)) (norm_symm_apply_eq hg) _ _
        _ ≤ ‖(fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a0 (map i (δ' m))) - a0‖ :=
            norm_evalAt_sub_evalAt_le (fun m => (hσ.1 m).1) (mem_polydisc_eval_of_isAutomorphism hE'.1 ha0D) ha0D
        _ ≤ displacementNorm (fun m => map i (δ' m)) := norm_evalAt_sub_le_displacementNorm hE'.1 ha0D
        _ = displacementNorm δ' := displacementNorm_map hi δ'
        _ ≤ ρ := hδ'ρ
    · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ' m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [show (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) = fun a => map (g : Q →+* Q)
          (map (g.symm : Q →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ' m)) (σ a)))) from funext fun a => by
        rw [hmg, hD' a]]
      exact (hDeq m).symm

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
