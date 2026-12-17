import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RenameVariables
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity

lemma isIntegral_X {n : ℕ} {E : Type u} [NormedField E] (l : Fin n) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X l : series n E) := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_map {n : ℕ} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1) {f : series n E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map φ f) := by
  intro I; rw [coeff_map]; exact hφ _ (hf I)

lemma pow_injective_of_charP {F : Type u} [Field F] (p e : ℕ) [Fact p.Prime] [CharP F p] {x y : F}
    (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  have : (x - y) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero) |>.1 this)

theorem surjective_of_radical {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {E F : Type u} [NormedField E]
    [IsUltrametricDist E] [Algebra k E] [CharP E p] [NormedField F] [IsUltrametricDist F] [Algebra k F]
    [CharP F p] (hE : LargeAction k E) (hF : LargeAction k F) (ι : E →+* F) (hι : ∀ x, ‖ι x‖ = ‖x‖) {c' : Fin n → series n E}
    (hR : UniversalSplitting.IsRadical p c') {b : Fin n → F} (hb : IsInDomain b) :
    ∃ a : Fin n → F, IsInDomain a ∧ ∀ l, evalAt a (map ι (c' l)) = b l := by
  have : CompleteSpace E := completeSpace_of_sphericallyComplete hE.sph
  have : CompleteSpace F := completeSpace_of_sphericallyComplete hF.sph
  have : IsAlgClosed F := hF.ac
  obtain ⟨hcw, ⟨e, he⟩, -⟩ := hR
  have hcI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' m) ∧ constantCoeff (c' m) = 0 := fun m => ⟨fun I => (hcw.1 m).1 I, (hcw.1 m).2⟩
  set q := p ^ e with hq
  have hq0 : q ≠ 0 := pow_ne_zero e hp.out.ne_zero
  choose g hgI hgeq using fun l : Fin n => he (X l) (isIntegral_X l)
  have h00 : IsInDomain (0 : Fin n → E) := fun m => by simp
  have hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g m) ∧ constantCoeff (g m) = 0 := by
    intro m
    refine ⟨hgI m, ?_⟩
    have h1 := congrArg (evalAt (0 : Fin n → E)) (hgeq m)
    rw [eval_pow h00 (hasBoundedCoeffs_X m), eval_X, eval_subst hcI h00 (hgI m).isBounded] at h1
    have h2 : (fun m' => evalAt (0 : Fin n → E) (c' m')) = 0 := funext fun m' => by
      rw [eval_zero, (hcI m').2]; rfl
    rw [h2, eval_zero] at h1
    rw [← h1]; simp [hq0]
  have hfrE : ∀ x : E, ‖x‖ ≤ 1 → ‖iterateFrobenius E p e x‖ ≤ 1 := fun x hx => by
    rw [iterateFrobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hMI : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map (iterateFrobenius E p e) (c' l)) := fun l => isIntegral_map _ hfrE (hcI l).1
  have hgA : IsAdmissible 0 g := fun m => ⟨(hG m).1, by rw [(hG m).2, norm_zero]⟩
  have hcA : IsAdmissible 0 c' := fun m => ⟨(hcI m).1, by rw [(hcI m).2, norm_zero]⟩
  have hsb : ∀ {h : series n E}, IsBounded h → IsBounded (subst g h) := fun hh => by
    rw [← comp_eq_subst (fun m => (hG m).2)]; exact hasBoundedCoeffs_comp hgA le_rfl zero_le_one hh
  have hsc : ∀ {h : series n E}, IsBounded h → IsBounded (subst c' h) := fun hh => by
    rw [← comp_eq_subst (fun m => (hcI m).2)]; exact hasBoundedCoeffs_comp hcA le_rfl zero_le_one hh
  have hid : ∀ l, subst g (map (iterateFrobenius E p e) (c' l)) = X l ^ q := by
    intro l
    set T := subst g (map (iterateFrobenius E p e) (c' l)) - X l ^ q
    have hTb : IsBounded T := hasBoundedCoeffs_sub (hsb (hMI l).isBounded) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X l) q)
    have hz : subst c' T = 0 := by
      refine eq_zero_of_forall_evalAt_eq_zero_of_large hE (hsc hTb) (fun x hx => ?_)
      have hy := mem_subst hcI hx
      rw [eval_subst hcI hx hTb, eval_sub hy (hsb (hMI l).isBounded) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X l) q),
        eval_subst hG hy (hMI l).isBounded, eval_pow hy (hasBoundedCoeffs_X l), eval_X]
      have hgx : (fun m => evalAt (fun m' => evalAt x (c' m')) (g m)) = fun m => x m ^ q := by
        funext m
        rw [← eval_subst hcI hx (hgI m).isBounded, ← hgeq m, eval_pow hx (hasBoundedCoeffs_X m), eval_X]
      rw [hgx, eval_frobenius p e hx (hcI l).1.isBounded, sub_self]
    rw [← sub_eq_zero]
    ext I
    obtain ⟨I', hI'⟩ := hcw.2 T hTb I
    rw [hz, map_zero, norm_zero] at hI'
    rw [map_zero]; exact norm_le_zero_iff.1 hI'
  have hιle : ∀ x : E, ‖x‖ ≤ 1 → ‖ι x‖ ≤ 1 := fun x hx => by rw [hι]; exact hx
  have hIntegralNoConstCoeff : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map ι (g m)) ∧ constantCoeff (map ι (g m)) = 0 := fun m =>
    ⟨isIntegral_map ι hιle (hG m).1, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, (hG m).2, map_zero]⟩
  have hidF : ∀ l, subst (fun m => map ι (g m)) (map (iterateFrobenius F p e) (map ι (c' l))) =
      (X l : series n F) ^ q := by
    intro l
    have h1 := congrArg (map ι) (hid l)
    rw [map_subst (hasSubst_of_constantCoeff_zero fun m => (hG m).2), map_pow, map_X] at h1
    have e2 : map ι (map (iterateFrobenius E p e) (c' l)) = map (iterateFrobenius F p e) (map ι (c' l)) := by
      ext I; simp [coeff_map, iterateFrobenius_def]
    rw [e2] at h1
    exact h1
  set y : Fin n → F := fun m => evalAt b (map ι (g m))
  have hy : IsInDomain y := mem_subst hIntegralNoConstCoeff hb
  have hroot : ∀ m, ∃ r : F, r ^ q = y m := fun m => IsAlgClosed.exists_pow_nat_eq (y m) (Nat.pos_of_ne_zero hq0)
  choose a ha using hroot
  have haD : IsInDomain a := by
    intro m
    have h1 : ‖a m‖ ^ q < 1 := by rw [← norm_pow, ha m]; exact hy m
    by_contra h2
    push Not at h2
    exact absurd h1 (not_lt.2 (one_le_pow₀ h2))
  refine ⟨a, haD, fun l => ?_⟩
  have hcF : IsBounded (map ι (c' l)) := (isIntegral_map ι hιle (hcI l).1).isBounded
  apply pow_injective_of_charP p e
  rw [← eval_frobenius p e haD hcF]
  have : (fun m => a m ^ p ^ e) = y := funext ha
  rw [this]
  have hFrobMapBounded : IsBounded (map (iterateFrobenius F p e) (map ι (c' l))) := by
    have hfrF : ∀ x : F, ‖x‖ ≤ 1 → ‖iterateFrobenius F p e x‖ ≤ 1 := fun x hx => by
      rw [iterateFrobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    exact (isIntegral_map _ hfrF (isIntegral_map ι hιle (hcI l).1)).isBounded
  rw [← eval_subst hIntegralNoConstCoeff hb hFrobMapBounded, hidF l, eval_pow hb (hasBoundedCoeffs_X l), eval_X]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity
