import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleLift
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q]

lemma norm_constantCoeff_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (map i f) :=
  ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 h.1, fun I => by
    rw [norm_coeff_map i hi, constantCoeff_map, hi]; exact h.2 I⟩

lemma admissibleZero_of_quotient {p : ℕ} {w : Fin j → series j P} (h : IsQuotient p w) : IsAdmissible 0 w :=
  fun m => ⟨(h.1 m).1, by rw [(h.1 m).2, norm_zero]⟩

lemma invariant_of_isInvariantBy [IsUltrametricDist P] {Δ : Set (Fin j → series j P)} {w : Fin j → series j P}
    (hinv : IsInvariantUnder Δ w) (hw0 : IsAdmissible 0 w) (a : Fin j) : ∀ δ ∈ Δ, comparison δ (w a) = w a :=
  (hinv (w a) (hw0.isBounded a)).2
    ⟨X a, hasBoundedCoeffs_X a, (subst_X (hasSubst_of_constantCoeff_zero fun m => norm_le_zero_iff.1 (hw0 m).2) a).symm⟩

lemma map_comp_eq {R : Type u} [NormedField R] (i : P →+* Q) (g : Q →+* R) (f : series j P) :
    map (g.comp i) f = map g (map i f) := by
  ext I; simp [coeff_map]

lemma equiv_comp (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    ∀ x, ‖((g : Q →+* Q).comp i) x‖ = ‖x‖ := fun x => by
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hg, hi]

end

section
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma charP_of_algebra (Q : Type u) [NormedField Q] [Algebra k Q] : CharP Q p :=
  charP_of_injective_algebraMap (algebraMap k Q).injective p

lemma isMaximallyComplete_of_largeAction {Q : Type u} [NormedField Q] [Algebra k Q] (h : LargeAction k Q) : IsMaximallyComplete Q :=
  ⟨h.ac, h.sph, h.onto⟩

theorem admissible_all_degrees (hTL : towerOfExtensions.{u} p) (hIB : invariantBaseChange.{u} p) {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (hPbig : LargeAction k P)
    {β β' w : Fin j → series j P} {Δ' : Set (Fin j → series j P)} {ρ : ℝ} {r : ℕ} (hρ : ρ < 1)
    (hfree : FreeFiniteAction Δ' ρ) (hhom : AllHomsAgree k β Δ') (htow : IsTower p r w)
    (hcard : Δ'.encard = (p ^ r : ℕ)) (hinv : IsInvariantUnder Δ' w) (hβ' : ∀ m, IsBounded (β' m))
    (hβeq : ∀ m, β m = subst w (β' m)) : AllHomsAgree k β' ∅ := by
  have : CharP P p := charP_of_algebra (k := k) P
  have hPmax := isMaximallyComplete_of_largeAction hPbig
  intro Q _ _ _ i hQ hi a ha
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have : CharP Q p := charP_of_algebra (k := k) Q
  have hQmax := isMaximallyComplete_of_largeAction hQ
  obtain ⟨hquot, -, -, hbc⟩ := hTL j P hPmax r w htow
  have hw0 := admissibleZero_of_quotient hquot
  obtain ⟨-, -, hpts⟩ := hbc Q i hi
  have hne : ∃ a₀ : Fin j → Q, IsInDomain a₀ ∧ ∀ m, evalAt a₀ (map i (w m)) = a m := by
    by_contra hc
    have hempty : {a₀ : Fin j → Q | IsInDomain a₀ ∧ ∀ m, evalAt a₀ (map i (w m)) = a m} = ∅ := by
      ext a₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨a₀, h⟩
    have h2 := hpts hQ.ac a ha
    rw [hempty, Set.encard_empty] at h2
    have h3 : ((p ^ r : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast pow_ne_zero r hp.out.ne_zero
    exact h3 h2.symm
  obtain ⟨a₀, ha₀, ha₀e⟩ := hne
  obtain ⟨g, τ, hτc, hg, hτ, hτβ, hΔ1, -⟩ := hhom Q i hQ hi a₀ ha₀
  set i' : P →+* Q := (g : Q →+* Q).comp i with hi'def
  have hi' : ∀ x, ‖i' x‖ = ‖x‖ := equiv_comp i hi g hg
  have hmap : ∀ f : series j P, map i' f = map (g : Q →+* Q) (map i f) := fun f => map_comp_eq i _ f
  obtain ⟨hinvQ, -⟩ := hIB j P hPmax Δ' ρ r w hρ hfree htow hcard hinv Q i' hQmax hi'
  have htowQ : IsTower p r (fun m => map i' (w m)) := (hbc Q i' hi').1
  obtain ⟨-, hsupQ, -, -⟩ := hTL j Q hQmax r _ htowQ
  have hV : IsAdmissible 0 (fun m => map i (w m)) := isAdmissible_map i hi hw0
  have hWt : IsAdmissible 0 (fun m => map i' (w m)) := isAdmissible_map i' hi' hw0
  have hjw := hquot.2.1
  obtain ⟨ρτ, hρτ0, hρτ1, hτA⟩ := isAdmissible_of_isAutomorphism hτ
  have hjW : constantCoeff (jacobian fun m => map i' (w m)) ≠ 0 := by
    rw [← map_jacobian, constantCoeff_map]; exact (map_ne_zero i').2 hjw.1
  have hτa : (fun m => constantCoeff (τ m)) = a₀ := funext hτc
  have hjac : ‖constantCoeff (comparison τ (jacobian fun m => map i (w m)))‖ =
      ‖constantCoeff (jacobian fun m => map i' (w m))‖ := by
    rw [constantCoeff_comp hτA hρτ0 hρτ1 (isBounded_jacobian hV.isBounded), hτa, ← map_jacobian, ← map_jacobian,
      norm_evalAt_const (norm_constantCoeff_map i hi hjw) ha₀, constantCoeff_map, constantCoeff_map, hi, hi']
  have hinvC : ∀ a', ∃ h : series j Q, IsBounded h ∧ comparison τ (map i (w a')) = subst (fun m => map i' (w m)) h := by
    intro a'
    have hF : IsBounded (comparison τ (map i (w a'))) := hasBoundedCoeffs_comp hτA hρτ0 hρτ1.le (hV.isBounded a')
    obtain ⟨h, hh, he⟩ := (hinvQ _ hF).1 (by
      rintro _ ⟨δ₀, hδ₀, rfl⟩
      obtain ⟨_, ⟨δ₁, hδ₁, rfl⟩, hδeq⟩ := hΔ1 _ ⟨δ₀, hδ₀, rfl⟩
      have hA0 : IsAutomorphism (fun m => map i' (δ₀ m)) := isAutomorphism_map i' hi' (hfree.aut δ₀ hδ₀).1
      have hA1 : IsAutomorphism (fun m => map i (δ₁ m)) := isAutomorphism_map i hi (hfree.aut δ₁ hδ₁).1
      obtain ⟨r0, h00, h01, hB0⟩ := isAdmissible_of_isAutomorphism hA0
      obtain ⟨r1, h10, h11, hB1⟩ := isAdmissible_of_isAutomorphism hA1
      obtain ⟨r2, h20, h21, hB2⟩ := isAdmissible_of_isAutomorphism (hfree.aut δ₁ hδ₁).1
      have hR0 : 0 ≤ max ρτ (max r0 r1) := le_max_of_le_left hρτ0
      have hR1 : max ρτ (max r0 r1) < 1 := max_lt hρτ1 (max_lt h01 h11)
      rw [comp_comp (isAdmissible_mono hB0 (le_trans (le_max_left r0 r1) (le_max_right _ _)))
        (isAdmissible_mono hτA (le_max_left _ _)) hR0 hR1 (hV.isBounded a')]
      have e : (fun m => comparison (fun a => map i' (δ₀ a)) (τ m)) = fun m => comparison τ (map i (δ₁ m)) := by
        funext m; rw [hδeq m]; simp only [hmap]
      rw [e, ← comp_comp (isAdmissible_mono hτA (le_max_left _ _))
        (isAdmissible_mono hB1 (le_trans (le_max_right r0 r1) (le_max_right _ _))) hR0 hR1 (hV.isBounded a'),
        ← map_comp i hi hB2 h20 h21 (hw0.isBounded a'), invariant_of_isInvariantBy hinv hw0 a' δ₁ hδ₁])
    exact ⟨h, hh, he⟩
  have hB : ∀ m, comparison τ (comparison (fun m => map i (w m)) (map i (β' m))) =
      subst (fun m => map i' (w m)) (map i' (β' m)) := by
    intro m
    have hs := hasSubst_of_constantCoeff_zero (admissible_zero_const hw0)
    have h1 : comparison (fun m => map i (w m)) (map i (β' m)) = map i (β m) := by
      rw [comp_eq_subst_zero hV, hβeq, map_subst hs]
    rw [h1, hτβ m]
    show (map (g : Q →+* Q)) (map i (β m)) = _
    rw [hβeq, ← hmap, map_subst hs]
  obtain ⟨τ', hτ'A, hτ'c, hτ'e⟩ := exists_admissible_lift hV hτ hWt (fun g hg => (hsupQ g hg).2) hjW hinvC hjac
    (fun m => isBounded_map i hi (hβ' m)) (fun m => isBounded_map i' hi' (hβ' m)) hB
  refine ⟨g, τ', fun m => ?_, hg, hτ'A, fun m => ?_, by simp, by simp⟩
  · rw [hτ'c, constantCoeff_comp hτA hρτ0 hρτ1 (hV.isBounded m), hτa]; exact ha₀e m
  · rw [hτ'e, hmap]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
