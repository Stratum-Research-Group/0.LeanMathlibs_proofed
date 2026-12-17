import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CoeffDerivation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma isAutomorphism_X : IsAutomorphism (fun m => (X m : series j P)) :=
  ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [jacobian_X]; simp⟩

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) := fun I => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

lemma isIntegral_sub {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f - g) := fun I => by
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma hasBoundedCoeffs_sub_X {δ : Fin j → series j P} (hδ : IsAutomorphism δ) (m : Fin j) : IsBounded (δ m - X m) :=
  hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (hasBoundedCoeffs_X m)

lemma isAdmissible_of_displacement {δ : Fin j → series j P} {ρ : ℝ} (hδ : IsAutomorphism δ) (h : ∀ m, supNorm (δ m - X m) ≤ ρ) :
    IsAdmissible ρ δ := fun m =>
  ⟨(hδ.1 m).1, by
    have := norm_coeff_le_supNorm (hasBoundedCoeffs_sub_X hδ m) 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at this
    exact this.trans (h m)⟩

lemma mem_filtration_of_constantCoeff_eq_zero {h : series j P} (hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral h) (h0 : constantCoeff h = 0) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) : filtration ρ 1 1 h := fun J => by
  by_cases hJ : J = 0
  · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]; positivity
  · have h1 : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    have : 1 - J.degree = 0 := by omega
    rw [this, pow_zero, mul_one]; exact hh J

variable [CompleteSpace P]

lemma norm_constantCoeff_le_norm {τ : Fin j → series j P} {ρ : ℝ} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) (h1 : ‖constantCoeff g‖ = 1) :
    ‖constantCoeff (comparison τ g)‖ = 1 := by
  set g0 := constantCoeff g with hg0
  have hh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g - C g0) := isIntegral_sub hg (isIntegral_C h1.le)
  have e : comparison τ g = C g0 + comparison τ (g - C g0) := by
    conv_lhs => rw [show g = C g0 + (g - C g0) by ring]
    rw [comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_C _) ⟨1, hh⟩, comp_C]
  have hsmall : ‖constantCoeff (comparison τ (g - C g0))‖ ≤ ρ := by
    have := mem_filtration_comp hτ hρ0 hρ1.le zero_le_one
      (mem_filtration_of_constantCoeff_eq_zero hh (by rw [map_sub, constantCoeff_C, hg0, sub_self]) hρ0) 0
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  rw [e, map_add, constantCoeff_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
  · exact max_eq_left (hsmall.trans hρ1.le)
  · rw [h1]; exact (hsmall.trans_lt hρ1).ne'

lemma displacement_comp {δ δ' : Fin j → series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : IsAutomorphism δ)
    (hd : ∀ m, supNorm (δ m - X m) ≤ ρ) (hδ' : IsAutomorphism δ') (hd' : ∀ m, supNorm (δ' m - X m) ≤ ρ) :
    IsAutomorphism (fun m => comparison δ (δ' m)) ∧ ∀ m, supNorm (comparison δ (δ' m) - X m) ≤ ρ := by
  have hA := isAdmissible_of_displacement hδ hd
  have hA' := isAdmissible_of_displacement hδ' hd'
  refine ⟨isAutomorphism_of_isAdmissible hρ1 (isAdmissible_comp hA hA' hρ0 hρ1.le) ?_, fun m => ?_⟩
  · rw [jacobian_comp hA hA' hρ0 hρ1, map_mul, norm_mul,
      norm_constantCoeff_le_norm hA hρ0 hρ1 (isIntegral_jacobian fun m => (hδ'.1 m).1) hδ'.2, hδ.2, one_mul]
  · have e : comparison δ (δ' m) - X m = comparison δ (δ' m - X m) + (δ m - X m) := by
      conv_lhs => rw [show δ' m = (δ' m - X m) + X m by ring]
      rw [comp_add hA hρ0 hρ1 (hasBoundedCoeffs_sub_X hδ' m) (hasBoundedCoeffs_X m), comp_X]; ring
    rw [e]
    refine (supNorm_add_le (hasBoundedCoeffs_comp hA hρ0 hρ1.le (hasBoundedCoeffs_sub_X hδ' m)) (hasBoundedCoeffs_sub_X hδ m)).trans
      (max_le ?_ (hd m))
    exact (supNorm_comp_le hA hρ0 hρ1.le (hasBoundedCoeffs_sub_X hδ' m)).trans (hd' m)

lemma comp_invariant {δ δ' : Fin j → series j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : IsAdmissible ρ δ)
    (hA' : IsAdmissible ρ δ') {f : series j P} (hf : IsBounded f) (h1 : comparison δ f = f) (h2 : comparison δ' f = f) :
    comparison (fun m => comparison δ (δ' m)) f = f := by
  rw [← comp_comp hA hA' hρ0 hρ1 hf, h2, h1]

end

lemma norm_lt_one_of_mem_disk {j : ℕ} {P : Type u} [NormedField P] {a : Fin j → P} (ha : IsInDomain a) :
    ‖a‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 ha

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GlobalFrame p j P)

lemma charP_polynomial (K : Type u) [Field K] [Algebra K P] [CharP K p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap K P).injective p

lemma coe_uniformizer : (fun m => (G.u m : series j P)) = fun m => X m := funext G.u_eq

theorem exists_succ_level (hBD : BreaksDeckGroup k p) (hQuotientTower : quotientTower k p) (hQuotientPropertyDatum : quotientPropertyDatum k p) (hFE : fiberExtension k p)
    (hTL : towerOfExtensions.{u} p) (b : Fin j → G.O) (hb : PropertyDatum k p G b) :
    ∃ (r' : ℕ) (w' b' : Fin j → G.O), IsTower p r' (fun m => (w' m : series j P)) ∧ PropertyDatum k p G b' ∧
      (∀ m, (b m : series j P) = subst (fun a => (w' a : series j P)) (b' m : series j P)) ∧
      ∀ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (b m : series j P)), a ≠ 0 →
        ‖linearPart fun m => (w' m : series j P)‖ ≤ ‖a‖ ^ (p - 1) := by
  classical
  have hbig := hb.big
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_polynomial k
  have hmaxi : IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  by_cases hex : ∃ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (b m : series j P)), a ≠ 0
  swap
  · push Not at hex
    refine ⟨0, G.u, b, ?_, hb, fun m => ?_, fun a ha hne => absurd (hex a ha) hne⟩
    · rw [coe_uniformizer]; exact IsTower.base _ ⟨isAutomorphism_X, fun m => by simp⟩
    · rw [coe_uniformizer, subst_X_self]
  obtain ⟨a₀, ha₀, hne₀⟩ := hex
  have hfin := (hFE j P G b hb).2.1 ‖a₀‖ (norm_lt_one_of_mem_disk ha₀.1)
  set S := {a | a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (b m : series j P)) ∧ ‖a‖ ≤ ‖a₀‖ ∧ a ≠ 0} with hS
  have hSfin : S.Finite := hfin.subset fun a ha => ⟨ha.1, ha.2.1⟩
  obtain ⟨amin, ⟨hamF, hamle, hamne⟩, hmin⟩ :=
    Set.exists_min_image S (fun a => ‖a‖) hSfin ⟨a₀, ha₀, le_rfl, hne₀⟩
  have hminall : ∀ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (b m : series j P)), a ≠ 0 → ‖amin‖ ≤ ‖a‖ :=
    fun a ha hne => by
      by_cases h : ‖a‖ ≤ ‖a₀‖
      · exact hmin a ⟨ha, h, hne⟩
      · exact hamle.trans (le_of_not_ge h)
  obtain ⟨Δ, ρ, hρa, hfinΔ, hone, hneΔ, hchar, hfree, hhom⟩ := hBD j P G b hb amin hamF hamne
  have hρ1 : ρ < 1 := hρa.trans_lt (norm_lt_one_of_mem_disk hamF.1)
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨m, -⟩ := Function.ne_iff.1 hamne
    have := ((hchar _).1 hone).2.1 m
    simpa [supNorm_zero] using this
  have hfg : FreeFiniteAction Δ ρ :=
    { fin := hfinΔ
      one := hone
      aut := fun δ hδ => ⟨((hchar δ).1 hδ).1, ((hchar δ).1 hδ).2.1⟩
      mul := fun δ hδ δ' hδ' => by
        obtain ⟨a1, d1, f1⟩ := (hchar δ).1 hδ
        obtain ⟨a2, d2, f2⟩ := (hchar δ').1 hδ'
        obtain ⟨ha, hd⟩ := displacement_comp hρ0 hρ1 a1 d1 a2 d2
        exact (hchar _).2 ⟨ha, hd, fun m => comp_invariant hρ0 hρ1 (isAdmissible_of_displacement a1 d1)
          (isAdmissible_of_displacement a2 d2) ((G.O_eq _).1 (b m).2) (f1 m) (f2 m)⟩
      free := hfree }
  obtain ⟨r', w', htw, henc, hinv, hlin⟩ :=
    hQuotientTower j P hbig (fun m => (b m : series j P)) Δ ρ hρ1 hfg hhom
  have hr' : r' ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.cast_one] at henc
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 henc
    apply hneΔ
    rw [hx] at hone ⊢
    rw [Set.mem_singleton_iff.1 hone]
  have hwint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w' m) ∧ constantCoeff (w' m) = 0 := (hTL j P hmaxi r' w' htw).1.1
  let w'O : Fin j → G.O := fun m => ⟨w' m, (G.O_eq _).2 ⟨1, (hwint m).1⟩⟩
  have hb' : ∀ m, ∃ g : series j P, IsBounded g ∧ (b m : series j P) = subst w' g := fun m =>
    (hinv _ ((G.O_eq _).1 (b m).2)).1 fun δ hδ => ((hchar δ).1 hδ).2.2 m
  choose g hg hgeq using hb'
  let b'O : Fin j → G.O := fun m => ⟨g m, (G.O_eq _).2 (hg m)⟩
  let ΔO : Set (Fin j → G.O) := {δ | (fun m => (δ m : series j P)) ∈ Δ}
  have hΔ : (fun (δ : Fin j → G.O) m => (δ m : series j P)) '' ΔO = Δ := by
    ext δ; constructor
    · rintro ⟨δO, hδO, rfl⟩; exact hδO
    · intro hδ
      exact ⟨fun m => ⟨δ m, (G.O_eq _).2 ⟨1, (((hchar δ).1 hδ).1.1 m).1⟩⟩, hδ, rfl⟩
  have hgen : genericDivisor k p G b ΔO := (hFE j P G b hb).2.2.2 ρ ΔO hρ1 fun δ => hchar _
  have hhpd : PropertyDatum k p G b'O := by
    have h := hQuotientPropertyDatum j P G b hb ΔO ρ r' w'O b'O hρ1
    dsimp only at h
    rw [hΔ] at h
    exact h hfg hhom hgen htw henc hinv hgeq
  refine ⟨r', w'O, b'O, htw, hhpd, hgeq, fun a ha hne => ?_⟩
  calc ‖linearPart (fun m => (w'O m : series j P))‖ = ‖linearPart w'‖ := rfl
    _ ≤ ρ ^ (p - 1) := hlin hr'
    _ ≤ ‖amin‖ ^ (p - 1) := pow_le_pow_left₀ hρ0 hρa _
    _ ≤ ‖a‖ ^ (p - 1) := pow_le_pow_left₀ (norm_nonneg _) (hminall a ha hne) _

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect
