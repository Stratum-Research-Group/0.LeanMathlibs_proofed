import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FreeAdmissibility
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem admissible_generic (hTL : towerOfExtensions.{u} p) (hIB : invariantBaseChange.{u} p) (hSigmaExtension : sigmaExtension.{u} k p) {j : ℕ}
    {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [Algebra k P]
    [PerfectRing P p] (hPbig : LargeAction k P) (G : GlobalFrame p j P) (β β' w : Fin j → G.O)
    (Δ : Set (Fin j → G.O)) {ρ : ℝ} {r : ℕ} (hρ : ρ < 1)
    (hfree : FreeFiniteAction ((fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ) ρ) (hgen : genericDivisor k p G β Δ)
    (htow : IsTower p r (fun m => (w m : series j P)))
    (hcard : ((fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ).encard = (p ^ r : ℕ))
    (hinv : IsInvariantUnder ((fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ) (fun m => (w m : series j P)))
    (hβeq : ∀ m, (β m : series j P) = subst (fun a => (w a : series j P)) (β' m : series j P)) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → series j Q), LargeAction k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
      (∀ m, constantCoeff (τ m) = 0) ∧
      IsConjugate g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β' m : series j P))
        (fun m => map ξ (G.taylor (G.ψ (β' m)))) ∅ ∅ := by
  have : CharP P p := charP_of_algebra (k := k) P
  have hPmax := isMaximallyComplete_of_largeAction hPbig
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, hτ0, hg, hτ, hτβ, hΔ1, -⟩ := hgen
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have : CharP Q p := charP_of_algebra (k := k) Q
  have hQmax := isMaximallyComplete_of_largeAction hQ
  obtain ⟨-, σ, hσ, -⟩ := hSigmaExtension j P G hPbig r w htow
  set wS : Fin j → series j P := fun m => (w m : series j P) with hwS
  set iQ : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hiQ
  have hiQn : ∀ x, ‖iQ x‖ = ‖x‖ := by
    intro x
    rw [hiQ, RingHom.comp_apply, RingHom.comp_apply, hξ, G.iso]
    show supNorm (algebraMap P (series j P) x) = _
    rw [algebraMap_powerSeries, supNorm_C]
  set i'' : P →+* Q := (g : Q →+* Q).comp iQ with hi''def
  have hi'' : ∀ x, ‖i'' x‖ = ‖x‖ := equiv_comp iQ hiQn g hg
  have hmap : ∀ f : series j P, map i'' f = map (g : Q →+* Q) (map iQ f) := fun f => map_comp_eq iQ _ f
  obtain ⟨hquot, -, -, hbc⟩ := hTL j P hPmax r wS htow
  have hw0 := admissibleZero_of_quotient hquot
  obtain ⟨hinvQ, -⟩ := hIB j P hPmax _ ρ r wS hρ hfree htow hcard hinv Q i'' hQmax hi''
  have htowQ : IsTower p r (fun m => map i'' (wS m)) := (hbc Q i'' hi'').1
  obtain ⟨-, hsupQ, -, -⟩ := hTL j Q hQmax r _ htowQ
  set WE : Fin j → series j G.E := fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m)) with hWEdef
  have hWE : IsAdmissible 0 WE := by
    intro m
    constructor
    · intro I
      simp only [WE]
      rw [map_sub, coeff_C]
      split_ifs with hI
      · subst hI; rw [coeff_zero_eq_constantCoeff_apply, G.taylor_coeff, sub_self, norm_zero]; exact zero_le_one
      · rw [sub_zero]
        exact (G.taylor_le _ I).trans (by rw [G.iso]; exact supNorm_le zero_le_one (hw0 m).1)
    · simp only [WE]; rw [map_sub, constantCoeff_C, G.taylor_coeff, sub_self, norm_zero]
  set V : Fin j → series j Q := fun m => map ξ (WE m) with hVdef
  have hV : IsAdmissible 0 V := isAdmissible_map ξ hξ hWE
  have hWt : IsAdmissible 0 (fun m => map i'' (wS m)) := isAdmissible_map i'' hi'' hw0
  have hjw := hquot.2.1
  obtain ⟨ρτ, hρτ0, hρτ1, hτA⟩ := isAdmissible_of_isAutomorphism hτ
  have hτz : (fun m => constantCoeff (τ m)) = fun _ => (0 : Q) := funext hτ0
  have hjW : constantCoeff (jacobian fun m => map i'' (wS m)) ≠ 0 := by
    rw [← map_jacobian, constantCoeff_map]; exact (map_ne_zero i'').2 hjw.1
  have hjac : ‖constantCoeff (comparison τ (jacobian V))‖ = ‖constantCoeff (jacobian fun m => map i'' (wS m))‖ := by
    rw [constantCoeff_comp hτA hρτ0 hρτ1 (isBounded_jacobian hV.isBounded), hτz, evalAt_zero, hVdef,
      ← map_jacobian, constantCoeff_map, hξ, ← map_jacobian, constantCoeff_map, hi'', hWEdef, jacobian_taylor G w,
      norm_substHom, supNorm_const hjw]
  have hρ0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hρ1 : max ρ 0 < 1 := max_lt hρ (by norm_num)
  have hinvC : ∀ a', ∃ h : series j Q, IsBounded h ∧ comparison τ (V a') = subst (fun m => map i'' (wS m)) h := by
    intro a'
    have hF : IsBounded (comparison τ (V a')) := hasBoundedCoeffs_comp hτA hρτ0 hρτ1.le (hV.isBounded a')
    obtain ⟨h, hh, he⟩ := (hinvQ _ hF).1 (by
      rintro _ ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩
      obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hδeq⟩ := hΔ1 _ ⟨d₀, hd₀, rfl⟩
      have hd₁' : (fun m => (d₁ m : series j P)) ∈ (fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ := ⟨d₁, hd₁, rfl⟩
      have hd₀' : (fun m => (d₀ m : series j P)) ∈ (fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ := ⟨d₀, hd₀, rfl⟩
      obtain ⟨hA1, hC1⟩ := admissible_free (hfree.aut _ hd₁')
      have hT := admissible_derivative G hρ0 hρ1 hA1 hC1
      have hTeq : (fun m => map ξ (G.taylor (G.ψ (d₁ m))) - C (ξ (G.ψ (G.u m)))) =
          fun m => map ξ (derivative G hA1.isBounded m) := by
        funext m; simp only [derivative, map_sub, map_C]; rfl
      have hTA : IsAdmissible (max ρ 0) (fun m => map ξ (derivative G hA1.isBounded m)) := isAdmissible_map ξ hξ hT
      have hA0 : IsAutomorphism (fun m => map i'' (d₀ m : series j P)) := isAutomorphism_map i'' hi'' (hfree.aut _ hd₀').1
      obtain ⟨r0, h00, h01, hB0⟩ := isAdmissible_of_isAutomorphism hA0
      have hR0 : 0 ≤ max ρτ (max r0 (max ρ 0)) := le_max_of_le_left hρτ0
      have hR1 : max ρτ (max r0 (max ρ 0)) < 1 := max_lt hρτ1 (max_lt h01 hρ1)
      show comparison (fun m => map i'' (d₀ m : series j P)) (comparison τ (V a')) = comparison τ (V a')
      rw [comp_comp (isAdmissible_mono hB0 (le_trans (le_max_left r0 _) (le_max_right _ _)))
        (isAdmissible_mono hτA (le_max_left _ _)) hR0 hR1 (hV.isBounded a')]
      have e : (fun m => comparison (fun a => map i'' (d₀ a : series j P)) (τ m)) =
          fun m => comparison τ (map ξ (derivative G hA1.isBounded m)) := by
        funext m
        have h := hδeq m
        simp only at h
        rw [show map ξ (G.taylor (G.ψ (d₁ m))) - C (ξ (G.ψ (G.u m))) = map ξ (derivative G hA1.isBounded m) from
          congrFun hTeq m] at h
        rw [h]; simp only [hmap]
      rw [e, ← comp_comp (isAdmissible_mono hτA (le_max_left _ _))
        (isAdmissible_mono hTA (le_trans (le_max_right r0 _) (le_max_right _ _))) hR0 hR1 (hV.isBounded a')]
      congr 1
      have hWEb : IsBounded (WE a') := hWE.isBounded a'
      rw [hVdef]; dsimp only
      rw [← map_comp ξ hξ hT hρ0 hρ1 hWEb, hWEdef]; dsimp only
      rw [comp_sub_C hT hρ0 hρ1 (hasBoundedCoeffs_taylor G _)]
      have h1 := taylor_comp G hρ0 hρ1 hA1 hC1 (hasBoundedCoeffs_of_isBigO G (w a'))
      have h2 : chartMap G (comparison (fun m => (d₁ m : series j P)) (w a' : series j P))
          (hasBoundedCoeffs_comp hA1 hρ0 hρ1.le (hasBoundedCoeffs_of_isBigO G (w a'))) = G.ψ (w a') :=
        substHom_congr G _ (hasBoundedCoeffs_of_isBigO G (w a')) (invariant_of_isInvariantBy hinv hw0 a' _ hd₁')
      rw [substHom_coe] at h1
      rw [h1, h2])
    exact ⟨h, hh, he⟩
  have hsW : HasSubst WE := hasSubst_of_constantCoeff_zero (admissible_zero_const hWE)
  have hsw : HasSubst wS := hasSubst_of_constantCoeff_zero (admissible_zero_const hw0)
  have hB : ∀ m, comparison τ (comparison V (map (ξ.comp σ) (G.taylor (G.ψ (β' m))))) =
      subst (fun m => map i'' (wS m)) (map i'' (β' m : series j P)) := by
    intro m
    have h1 : comparison V (map (ξ.comp σ) (G.taylor (G.ψ (β' m)))) = map ξ (G.taylor (G.ψ (β m))) := by
      rw [comp_eq_subst_zero hV, map_comp_eq σ ξ, hVdef]
      rw [← map_subst hsW, ← hσ.2.2, hσ.2.1 (β' m) (β m) (hβeq m)]
    rw [h1, hτβ m]
    show map (g : Q →+* Q) (map iQ (β m : series j P)) = _
    rw [← hmap, hβeq, map_subst hsw]
  obtain ⟨τ', hτ'A, hτ'c, hτ'e⟩ := exists_admissible_lift hV hτ hWt (fun g hg => (hsupQ g hg).2) hjW hinvC hjac
    (fun m => isBounded_map (ξ.comp σ) (fun x => by rw [RingHom.comp_apply, hξ]; exact hσ.1 x)
      (hasBoundedCoeffs_taylor G _)) (fun m => isBounded_map i'' hi'' (hasBoundedCoeffs_of_isBigO G (β' m))) hB
  have hiQ' : (((ξ.comp σ).comp G.ψ).comp (algebraMap P G.O)) = iQ := by
    ext c
    simp only [hiQ, RingHom.comp_apply]
    congr 1
    apply hσ.2.1
    show algebraMap P (series j P) c = subst wS (algebraMap P (series j P) c)
    rw [algebraMap_powerSeries, subst_C]
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ.comp σ, g, τ', hQ,
    fun x => by rw [RingHom.comp_apply, hξ]; exact hσ.1 x, fun m => ?_, hg, hτ'A, fun m => ?_,
    by simp, by simp⟩
  · rw [hτ'c, constantCoeff_comp hτA hρτ0 hρτ1 (hV.isBounded m), hτz, evalAt_zero]
    exact admissible_zero_const hV m
  · rw [hτ'e, hiQ', hmap]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
