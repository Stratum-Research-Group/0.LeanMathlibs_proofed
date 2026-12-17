import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.PolydiscAutomorphismInvariance
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms Desingularization.NonarchimedeanAnalysis.PolydiscRecentering

lemma PolydiscAutomorphisms.formalPartialDeriv_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (MvPowerSeries.map i f) = MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext K; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]

lemma PolydiscAutomorphisms.hasConstantNorm_jacobian_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map i (β m)) := by
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => MvPowerSeries.map i (β m)) = MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
    congr 1; ext a b
    simp [PolydiscAutomorphisms.formalPartialDeriv_map]
  rw [e]
  refine ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 hJ.1, fun I => ?_⟩
  rw [coeff_map, constantCoeff_map, hi, hi]; exact hJ.2 I

theorem firstBreakFiniteDeckGroup_of_finiteSeparableCommonZeros {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)
    (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hFE : Desingularization.LogResolution.FiberSystems.FibersUnderBaseChange k p) : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p := by
  intro j P _ _ _ G β hH a ha ha0
  have hP := hH.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : IsAlgClosed P := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : PerfectRing P p := IsAlgClosed.perfectRing P p
  set βs : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβs
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βs m) := fun m => (G.O_eq _).1 (β m).2
  have hJ := hH.jc
  have ha1 : ‖a‖ < 1 := (pi_norm_lt_iff one_pos).2 ha.1
  obtain ⟨hF1, hF2, -, -⟩ := hFE j P G β hH
  set S : Set (Fin j → P) := {b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs | ‖b‖ ≤ ‖a‖} \ {0} with hSdef
  have hSfin : S.Finite := (hF2 ‖a‖ ha1).subset Set.diff_subset
  have haS : a ∈ S := ⟨⟨ha, le_rfl⟩, ha0⟩
  obtain ⟨b₀, hb₀S, hb₀min⟩ := Set.exists_min_image S (fun b => ‖b‖) hSfin ⟨a, haS⟩
  set ρ := ‖b₀‖ with hρdef
  have hb₀0 : b₀ ≠ 0 := hb₀S.2
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb₀0
  have hρa : ρ ≤ ‖a‖ := hb₀min a haS
  have hρ1 : ρ < 1 := hρa.trans_lt ha1
  have hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs, b ≠ 0 → ρ ≤ ‖b‖ := fun b hb hb0 => by
    by_cases h : ‖b‖ ≤ ‖a‖
    · exact hb₀min b ⟨⟨hb, h⟩, hb0⟩
    · exact hρa.trans (le_of_not_ge h)
  set Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    {δ | IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (βs m) = βs m} with hΔdef
  have EX : ∀ c ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs, ‖c‖ ≤ ρ → ∃ D ∈ Δ, ∀ m, constantCoeff (D m) = c m := fun c hc hcρ => by
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_isPolydiscAutomorphism_comp_eq_self hH hFZ hFB hTay hN hFE hρ0 hρ1 hρ hc hcρ
    exact ⟨D, ⟨h1, h2, h3⟩, h4⟩
  have hX : (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ :=
    ⟨isPolydiscAutomorphism_X, fun m => by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hρ0.le], fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _⟩
  have hdet : ∀ δ₁ ∈ Δ, ∀ δ₂ ∈ Δ, (∀ m, constantCoeff (δ₁ m) = constantCoeff (δ₂ m)) → δ₁ = δ₂ :=
    fun δ₁ h₁ δ₂ h₂ hc => eq_of_constantCoeff_eq_of_comp_eq_self hN hP.onto hβ hJ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h₁.1) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h₂.1) hc
      h₁.2.2 h₂.2.2
  have hcnorm : ∀ {F : Type u} [NormedField F] [IsUltrametricDist F] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F),
      Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ → (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) → ‖fun m => constantCoeff (δ m)‖ ≤ ρ :=
    fun δ hδ hd => (pi_norm_le_iff_of_nonneg hρ0.le).2 fun m => by
      have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) 0
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at h
      exact h.trans (hd m)
  have hconst : ∀ δ ∈ Δ, (fun m => constantCoeff (δ m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs ∧
      ‖fun m => constantCoeff (δ m)‖ ≤ ρ := fun δ h =>
    ⟨⟨fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1 m).2, evalTsum_constantCoeff_eq_of_comp_eq_self hβ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1) h.2.2⟩,
      hcnorm δ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1) h.2.1⟩
  refine ⟨Δ, ρ, hρa, ?_, hX, ?_, fun δ => Iff.rfl, ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := fun δ m => constantCoeff (δ m))
      ((hF2 ρ hρ1).subset ?_) ?_
    · rintro _ ⟨δ, hδ, rfl⟩; exact ⟨(hconst δ hδ).1, (hconst δ hδ).2⟩
    · intro δ₁ h₁ δ₂ h₂ h
      exact hdet δ₁ h₁ δ₂ h₂ fun m => congrFun h m
  · obtain ⟨D, hD, hDc⟩ := EX b₀ hb₀S.1.1 le_rfl
    intro h
    have : D ∈ ({fun m => X m} : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := h ▸ hD
    rw [Set.mem_singleton_iff] at this
    apply hb₀0
    funext m
    rw [← hDc m, this]; simp
  · intro δ hδ h0
    exact hdet δ hδ _ hX fun m => by rw [h0 m]; simp
  · intro Q _ _ _ i hQ hi a' ha'
    have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
    obtain ⟨g, τ, hτa, hC⟩ := hH.all Q i hQ hi a' ha'
    have hg := hC.1
    have hτ := hC.2.1
    set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (βs m) with hβQdef
    have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (βQ m) = map (g : Q →+* Q) (βQ m) := hC.2.2.1
    have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
    have hF1Q := hF1 Q i hi
    have himg : ∀ D ∈ Δ, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne (fun m => MvPowerSeries.map i (D m)) ∧
        (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => MvPowerSeries.map i (D m)) (βQ m) = βQ m) ∧
        ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map i (D m) - X m) ≤ ρ := fun D hD => by
      have hD1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hD.1
      refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map i hi hD1, fun m => ?_, fun m => ?_⟩
      · rw [hβQdef]; simp only
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.map_comp i hi hD1 (hβ m), hD.2.2 m]
      · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0.le fun I => ?_
        have e1 : MvPowerSeries.map i (D m) - X m = MvPowerSeries.map i (D m - X m) := by
          rw [map_sub, map_X]
        rw [e1, coeff_map, hi]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hD1.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) I).trans (hD.2.1 m)
    have memQ : ∀ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (βQ m) = βQ m) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) → δ' ∈ (fun δ m => MvPowerSeries.map i (δ m)) '' Δ := by
      intro δ' h1 hdeck hdisp
      have hc'F : (fun m => constantCoeff (δ' m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ :=
        ⟨fun m => (h1 m).2, evalTsum_constantCoeff_eq_of_comp_eq_self hβQ h1 hdeck⟩
      rw [hF1Q] at hc'F
      obtain ⟨c, hcF, hce⟩ := hc'F
      have hcρ : ‖c‖ ≤ ρ := by
        rw [← norm_comp_of_norm_map_eq i hi c]
        have hce' : (fun l => i (c l)) = fun m => constantCoeff (δ' m) := hce
        rw [hce']; exact hcnorm δ' h1 hdisp
      obtain ⟨D, hD, hDc⟩ := EX c hcF hcρ
      refine ⟨D, hD, ?_⟩
      obtain ⟨hD1, hDdeck, -⟩ := himg D hD
      have hce' : (fun l => i (c l)) = fun m => constantCoeff (δ' m) := hce
      refine eq_of_constantCoeff_eq_of_comp_eq_self hN hQ.onto hβQ (hasConstantNorm_jacobian_map i hi hβ hJ) hD1 h1 (fun m => ?_) hDdeck hdeck
      rw [constantCoeff_map, hDc m]; exact congrFun hce' m
    refine ⟨g, τ, hτa, hg, hτ, hconj, ?_, ?_⟩
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨h1, hdeck, hdisp⟩ := himg D hD
      obtain ⟨δ', h1', hdeck', hdisp', hid⟩ :=
        exists_conjugate_comp_eq_self hQ g hg hτ hβQ hβQ hconj h1 hdeck hρ0.le hdisp
      exact ⟨δ', memQ δ' h1' hdeck' hdisp', hid⟩
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨h1, hdeck, hdisp⟩ := himg D hD
      obtain ⟨κ, h1', hdeck', hdisp', hid⟩ :=
        exists_comp_eq_self_of_conjugate hQ g hg hτ hβQ hβQ hconj h1 hdeck hρ0.le hdisp
      exact ⟨κ, memQ κ h1' hdeck' hdisp', hid⟩

end Desingularization.LogResolution.AlgClosedValuedFields
