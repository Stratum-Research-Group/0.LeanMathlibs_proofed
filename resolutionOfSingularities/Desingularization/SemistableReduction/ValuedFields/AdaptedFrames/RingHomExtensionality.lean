import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ConjugationSymmetry
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightLipschitz
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

lemma supNorm_restrict_map {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → series j P) :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (fun m => map i (δ m)) = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  congr 1
  funext m
  rw [← map_X i m, ← map_sub, supNorm_map i hi]

lemma norm_sub_pi {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (u v : Fin j → P) :
    ‖(fun m => i (u m)) - fun m => i (v m)‖ = ‖u - v‖ := by
  have h : ((fun m => i (u m)) - fun m => i (v m)) = fun m => i ((u - v) m) :=
    funext fun m => by simp
  rw [h, norm_pi_map hi]

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {S' : ChartPredatum p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk Q))]
include hi hM hΦ honto hsph hontoQ

theorem ringHom_ext (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hac : IsAlgClosed P) (hFZ : FiniteZeros.{u})
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj))) (hHom' : ballHom S' hj) (hG' : invariantPoints S') (ρ : ℝ) {a : Fin j → Q}
    (ha : IsInDomain a) : ∃ (g : Q ≃+* Q) (τ : Fin j → series j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      IsConjugate g τ (fun m => map i (beta S hj m)) (fun m => map i (beta S hj m))
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ ρ})
        ((fun δ m => map i (δ m)) '' {δ | IsDeckTransformation S hj δ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ ρ}) := by
  have hA' := hasFrame_baseChange hi hM hΦ honto hsph hA
  have hbc := baseChange_arbitrary hi hM hΦ honto hsph hontoQ hA hE hac hFZ hJ hHom' hG'
  have h0D : IsInDomain (0 : Fin j → Q) := fun m => by simp
  obtain ⟨at', hat⟩ : ∃ at' : Fin n → Q, ∀ i, at' i = if hi : (i : ℕ) < j then a ⟨i, hi⟩ else 0 :=
    ⟨_, fun i => rfl⟩
  have hat1 : ∀ i, ‖at' i‖ < 1 := fun i => by
    rw [hat i]; split_ifs
    · exact ha _
    · simp
  obtain ⟨g, hgG, hgh⟩ := hG' at' hat1
  have hg : ∀ x, ‖g x‖ = ‖x‖ := mem_group_of_iso hgG
  obtain ⟨τ, hτ, hτ0, hτβ, hbl⟩ := hHom' g at' hg hat1 hgh
  obtain ⟨σ, hσ, hτσ, hστ⟩ := SeriesComposition.isAutomorphism_inv hτ
  have hβeq : ∀ m, beta S' hj m = map i (beta S hj m) := comparisonMap_baseChange hΦ
  have hmg : ∀ f : series j Q, map (g.toRingEquiv : Q →+* Q) f = map (g : Q →+* Q) f := fun f => by
    ext I; simp [coeff_map]
  have hpreTr : ∀ x, IsInDomain x → (fun i => g.symm (evalAt (trace g τ x) (σ i))) = x := fun x hx => by
    funext i
    have h := congr_fun (sign_translate hg hτ hσ hτσ hx) i
    rw [h]; simp
  refine ⟨g.toRingEquiv, τ, fun m => ?_, ⟨hg, hτ, fun m => ?_, ?_, ?_⟩⟩
  · rw [hτ0 m, hat, dif_pos (by simp)]; rfl
  · show comparison τ (map i (beta S hj m)) = map (g.toRingEquiv : Q →+* Q) (map i (beta S hj m))
    rw [← hβeq, hτβ m, hmg]
  · rintro _ ⟨δ, ⟨hδ, hδρ⟩, rfl⟩
    have hD := deck_baseChange hi hM hΦ honto hsph hontoQ hA hδ
    have hDs := fun x (hx : IsInDomain x) => isInSameBlock_of_isDeckTransformation hontoQ hA' hD hx
    obtain ⟨hC, hCeq, hCval⟩ := conj_apply hg hτ hτβ hbl hσ hτσ hστ hontoQ hD.1 hD.2.1 hDs
    obtain ⟨δ', hδ', hCδ'⟩ := (hbc.1 _).1 hC
    have hC' : ∀ m, comparison σ (comparison (fun i_1 => map (g : Q →+* Q) (map i (δ i_1))) (τ m)) = map i (δ' m) :=
      fun m => congr_fun hCδ' m
    refine ⟨fun m => map i (δ' m), ⟨δ', ⟨hδ', ?_⟩, rfl⟩, fun m => ?_⟩
    · set w : Fin j → Q := fun i => g.symm (evalAt 0 (σ i)) with hw
      have hwD : IsInDomain w := mem_domain_preimage hg hσ h0D
      have hTw : trace g τ w = 0 := translate_preimage hg hτ hσ hστ h0D
      have hv := hCval w hwD
      rw [hTw] at hv
      simp only [hC'] at hv
      calc Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ' ≤ ‖fun m => evalAt 0 (δ' m)‖ := displacement_le honto hA hE hJ hδ'
        _ = ‖fun m => evalAt 0 (map i (δ' m))‖ := by
            simp only [evalAt_zero_map]; exact (norm_pi_map hi _).symm
        _ = ‖trace g τ (fun m => evalAt w (map i (δ m))) - trace g τ w‖ := by rw [hv, hTw, sub_zero]
        _ ≤ ‖(fun m => g (evalAt w (map i (δ m)))) - fun m => g (w m)‖ :=
            lipschitz (fun m => (hτ.1 m).1) (mem_domain_deck hg (mem_domain_eval hD.1 hwD)) (mem_domain_deck hg hwD)
        _ = ‖(fun m => evalAt w (map i (δ m))) - w‖ := norm_sub_pi (i := (g : Q →+* Q)) hg _ _
        _ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (fun m => map i (δ m)) := displacement_apply_point hD.1 hwD
        _ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := supNorm_restrict_map hi δ
        _ ≤ ρ := hδρ
    · show comparison τ (map i (δ' m)) = comparison (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [← hC' m, hCeq m]
      congr 1
  · rintro _ ⟨δ', ⟨hδ', hδ'ρ⟩, rfl⟩
    have hE' := deck_baseChange hi hM hΦ honto hsph hontoQ hA hδ'
    have hEs := fun x (hx : IsInDomain x) => isInSameBlock_of_isDeckTransformation hontoQ hA' hE' hx
    obtain ⟨hDd, hDeq, hDval⟩ := conj_symm hg hτ hτβ hbl hσ hτσ hστ hontoQ hE'.1 hE'.2.1 hEs
    obtain ⟨δ, hδ, hDδ⟩ := (hbc.1 _).1 hDd
    have hD' : ∀ m, map (g.symm : Q →+* Q) (comparison τ (comparison (fun m => map i (δ' m)) (σ m))) = map i (δ m) :=
      fun m => congr_fun hDδ m
    refine ⟨fun m => map i (δ m), ⟨δ, ⟨hδ, ?_⟩, rfl⟩, fun m => ?_⟩
    · set a0 := trace g τ 0 with ha0
      have ha0D : IsInDomain a0 := mem_domain_translate hg hτ h0D
      have hv := hDval 0 h0D
      simp only [hD'] at hv
      have hD0 : (fun m => evalAt 0 (map i (δ m))) = fun i' => g.symm (evalAt (fun m => evalAt a0 (map i (δ' m))) (σ i')) := by
        rw [← hv, hpreTr _ (mem_domain_eval (isAutomorphism_map i hi hδ.1) h0D)]
      have h00 : (0 : Fin j → Q) = fun i' => g.symm (evalAt a0 (σ i')) := (hpreTr 0 h0D).symm
      calc Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ ‖fun m => evalAt 0 (δ m)‖ := displacement_le honto hA hE hJ hδ
        _ = ‖fun m => evalAt 0 (map i (δ m))‖ := by
            simp only [evalAt_zero_map]; exact (norm_pi_map hi _).symm
        _ = ‖(fun i' => g.symm (evalAt (fun m => evalAt a0 (map i (δ' m))) (σ i'))) -
              fun i' => g.symm (evalAt a0 (σ i'))‖ := by rw [hD0, ← h00, sub_zero]
        _ = ‖(fun i' => evalAt (fun m => evalAt a0 (map i (δ' m))) (σ i')) - fun i' => evalAt a0 (σ i')‖ :=
            norm_sub_pi (i := (g.symm : Q →+* Q)) (deck_symm_iso hg) _ _
        _ ≤ ‖(fun m => evalAt a0 (map i (δ' m))) - a0‖ :=
            lipschitz (fun m => (hσ.1 m).1) (mem_domain_eval hE'.1 ha0D) ha0D
        _ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (fun m => map i (δ' m)) := displacement_apply_point hE'.1 ha0D
        _ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ' := supNorm_restrict_map hi δ'
        _ ≤ ρ := hδ'ρ
    · show comparison τ (map i (δ' m)) = comparison (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) (τ m)
      rw [show (fun a => map (g.toRingEquiv : Q →+* Q) (map i (δ a))) = fun a => map (g : Q →+* Q)
          (map (g.symm : Q →+* Q) (comparison τ (comparison (fun m => map i (δ' m)) (σ a)))) from funext fun a => by
        rw [hmg, hD' a]]
      exact (hDeq m).symm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
