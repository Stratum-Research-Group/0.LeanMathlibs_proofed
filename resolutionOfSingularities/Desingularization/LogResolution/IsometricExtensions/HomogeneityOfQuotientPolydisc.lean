import Desingularization.LogResolution.IsometricExtensions.AdmissibleSubstAtZero
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q]

lemma hasConstantNorm_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) :=
  ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 h.1, fun I => by
    rw [norm_coeff_map i hi, constantCoeff_map, hi]; exact h.2 I⟩

lemma isAdmissibleSubst_zero_of_isQuotientPolydisc {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w :=
  fun m => ⟨(h.1 m).1, by rw [(h.1 m).2, norm_zero]⟩

lemma comp_eq_self_of_invariantsAreSeriesIn [IsUltrametricDist P] {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hinv : InvariantsAreSeriesIn Δ w) (hw0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (a : Fin j) : ∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w a) = w a :=
  (hinv (w a) (hw0.hasBoundedCoeffs a)).2
    ⟨X a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a, (subst_X (hasSubst_of_constantCoeff_zero fun m => norm_le_zero_iff.1 (hw0 m).2) a).symm⟩

lemma map_comp_eq_map_map {R : Type u} [NormedField R] (i : P →+* Q) (g : Q →+* R) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g.comp i) f = map g (map i f) := by
  ext I; simp [coeff_map]

lemma norm_ringEquiv_comp_apply (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    ∀ x, ‖((g : Q →+* Q).comp i) x‖ = ‖x‖ := fun x => by
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hg, hi]

end

section
variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma charP_of_algebra (Q : Type u) [NormedField Q] [Algebra k Q] : CharP Q p :=
  charP_of_injective_algebraMap (algebraMap k Q).injective p

lemma isMaximalValuedField_of_isLargeValuedField {Q : Type u} [NormedField Q] [Algebra k Q] (h : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) : IsMaximalValuedField Q :=
  ⟨h.ac, h.sph, h.onto⟩

theorem isHomogeneousEverywhere_of_eq_subst_of_isArtinSchreierTower (hTL : TowerProperties.{u} p) (hIB : InvariantsBaseChange.{u} p) {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] (hPbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    {β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ' : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} {r : ℕ} (hρ : ρ < 1)
    (hfree : IsFreeAutGroup Δ' ρ) (hhom : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ') (htow : IsArtinSchreierTower p r w)
    (hcard : Δ'.encard = (p ^ r : ℕ)) (hinv : InvariantsAreSeriesIn Δ' w) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
    (hβeq : ∀ m, β m = subst w (β' m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β' ∅ := by
  have : CharP P p := charP_of_algebra (k := k) P
  have hPmax := isMaximalValuedField_of_isLargeValuedField hPbig
  intro Q _ _ _ i hQ hi a ha
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : CharP Q p := charP_of_algebra (k := k) Q
  have hQmax := isMaximalValuedField_of_isLargeValuedField hQ
  obtain ⟨hquot, -, -, hbc⟩ := hTL j P hPmax r w htow
  have hw0 := isAdmissibleSubst_zero_of_isQuotientPolydisc hquot
  obtain ⟨-, -, hpts⟩ := hbc Q i hi
  have hne : ∃ a₀ : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (map i (w m)) = a m := by
    by_contra hc
    have hempty : {a₀ : Fin j → Q | InOpenUnitPolydisc a₀ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (map i (w m)) = a m} = ∅ := by
      ext a₀; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc ⟨a₀, h⟩
    have h2 := hpts hQ.ac a ha
    rw [hempty, Set.encard_empty] at h2
    have h3 : ((p ^ r : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast pow_ne_zero r hp.out.ne_zero
    exact h3 h2.symm
  obtain ⟨a₀, ha₀, ha₀e⟩ := hne
  obtain ⟨g, τ, hτc, hg, hτ, hτβ, hΔ1, -⟩ := hhom Q i hQ hi a₀ ha₀
  set i' : P →+* Q := (g : Q →+* Q).comp i with hi'def
  have hi' : ∀ x, ‖i' x‖ = ‖x‖ := norm_ringEquiv_comp_apply i hi g hg
  have hmap : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map i' f = map (g : Q →+* Q) (map i f) := fun f => map_comp_eq_map_map i _ f
  obtain ⟨hinvQ, -⟩ := hIB j P hPmax Δ' ρ r w hρ hfree htow hcard hinv Q i' hQmax hi'
  have htowQ : IsArtinSchreierTower p r (fun m => map i' (w m)) := (hbc Q i' hi').1
  obtain ⟨-, hsupQ, -, -⟩ := hTL j Q hQmax r _ htowQ
  have hV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => map i (w m)) := isAdmissibleSubst_map i hi hw0
  have hWt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => map i' (w m)) := isAdmissibleSubst_map i' hi' hw0
  have hjw := hquot.2.1
  obtain ⟨ρτ, hρτ0, hρτ1, hτA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  have hjW : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i' (w m)) ≠ 0 := by
    rw [← map_jacobian, constantCoeff_map]; exact (map_ne_zero i').2 hjw.1
  have hτa : (fun m => constantCoeff (τ m)) = a₀ := funext hτc
  have hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (w m)))‖ =
      ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i' (w m))‖ := by
    rw [constantCoeff_comp hτA hρτ0 hρτ1 (hasBoundedCoeffs_jacobian hV.hasBoundedCoeffs), hτa, ← map_jacobian, ← map_jacobian,
      norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hjw) ha₀, constantCoeff_map, constantCoeff_map, hi, hi']
  have hinvC : ∀ a', ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (w a')) = subst (fun m => map i' (w m)) h := by
    intro a'
    have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (w a'))) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτA hρτ0 hρτ1.le (hV.hasBoundedCoeffs a')
    obtain ⟨h, hh, he⟩ := (hinvQ _ hF).1 (by
      rintro _ ⟨δ₀, hδ₀, rfl⟩
      obtain ⟨_, ⟨δ₁, hδ₁, rfl⟩, hδeq⟩ := hΔ1 _ ⟨δ₀, hδ₀, rfl⟩
      have hA0 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => map i' (δ₀ m)) := isPolydiscAutomorphism_map i' hi' (hfree.aut δ₀ hδ₀).1
      have hA1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => map i (δ₁ m)) := isPolydiscAutomorphism_map i hi (hfree.aut δ₁ hδ₁).1
      obtain ⟨r0, h00, h01, hB0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA0
      obtain ⟨r1, h10, h11, hB1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA1
      obtain ⟨r2, h20, h21, hB2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism (hfree.aut δ₁ hδ₁).1
      have hR0 : 0 ≤ max ρτ (max r0 r1) := le_max_of_le_left hρτ0
      have hR1 : max ρτ (max r0 r1) < 1 := max_lt hρτ1 (max_lt h01 h11)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB0 (le_trans (le_max_left r0 r1) (le_max_right _ _)))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _)) hR0 hR1 (hV.hasBoundedCoeffs a')]
      have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map i' (δ₀ a)) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map i (δ₁ m)) := by
        funext m; rw [hδeq m]; simp only [hmap]
      rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτA (le_max_left _ _))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB1 (le_trans (le_max_right r0 r1) (le_max_right _ _))) hR0 hR1 (hV.hasBoundedCoeffs a'),
        ← map_comp i hi hB2 h20 h21 (hw0.hasBoundedCoeffs a'), comp_eq_self_of_invariantsAreSeriesIn hinv hw0 a' δ₁ hδ₁])
    exact ⟨h, hh, he⟩
  have hB : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (w m)) (map i (β' m))) =
      subst (fun m => map i' (w m)) (map i' (β' m)) := by
    intro m
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_eq_zero_of_isAdmissibleSubst_zero hw0)
    have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (w m)) (map i (β' m)) = map i (β m) := by
      rw [comp_eq_subst_of_isAdmissibleSubst_zero hV, hβeq, map_subst hs]
    rw [h1, hτβ m]
    show (map (g : Q →+* Q)) (map i (β m)) = _
    rw [hβeq, ← hmap, map_subst hs]
  obtain ⟨τ', hτ'A, hτ'c, hτ'e⟩ := exists_isPolydiscAutomorphism_comp_eq_of_subst hV hτ hWt (fun g hg => (hsupQ g hg).2) hjW hinvC hjac
    (fun m => hasBoundedCoeffs_map i hi (hβ' m)) (fun m => hasBoundedCoeffs_map i' hi' (hβ' m)) hB
  refine ⟨g, τ', fun m => ?_, hg, hτ'A, fun m => ?_, by simp, by simp⟩
  · rw [hτ'c, constantCoeff_comp hτA hρτ0 hρτ1 (hV.hasBoundedCoeffs m), hτa]; exact ha₀e m
  · rw [hτ'e, hmap]

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity
