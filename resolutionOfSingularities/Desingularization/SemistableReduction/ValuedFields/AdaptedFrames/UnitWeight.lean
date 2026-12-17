import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionEmbedding
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U)

noncomputable def taylorSeries : U.K' →+* series j P := (U.O.val : U.O →+* series j P).comp U.taylorExpansion

noncomputable def unitWeight (i : Fin j) : PowerSeries (series j P) :=
  PowerSeries.map (taylorSeries U) (substitutionFieldHom U B (U.u i))

lemma unitWeight_zero (i : Fin j) : PowerSeries.coeff 0 (unitWeight U B i) =
    MvPowerSeries.C ((U.u i : U.K') : P) + MvPowerSeries.X i := by
  rw [unitWeight, PowerSeries.coeff_map, constantCoeff_substMapField]; exact U.taylorExpansion_unit i

lemma norm_unit_le (i : Fin j) : ‖((U.u i : U.K') : P)‖ ≤ 1 :=
  (U.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_substMapUnit_lt (i : Fin j) (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff n (B.ψ (fieldInclusion U (U.u i)))‖ < 1 := by
  by_cases h : fieldInclusion U (U.u i) = 0
  · rw [h, map_zero, map_zero, norm_zero]; exact zero_lt_one
  · exact lt_of_lt_of_le ((B.base _ (U.u i).2 n hn).2 h) (norm_unit_le U i)

lemma unitWeight_le (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (unitWeight U B i))‖ ≤
      ‖PowerSeries.coeff n (B.ψ (fieldInclusion U (U.u i)))‖ := by
  rw [unitWeight, PowerSeries.coeff_map, ← coe_coeff_substMapField]
  exact U.taylorExpansion_le _ I

lemma unitWeight_one (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) (_ : 0 < n) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (unitWeight U B i))‖ ≤ 1 :=
  (unitWeight_le U B i n I).trans (((B.mem _ n).2).trans (norm_unit_le U i))

lemma unitWeight_rho (N : ℕ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i n I, 0 < n → n ≤ N →
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (unitWeight U B i))‖ ≤ ρ := by
  classical
  let s : Finset (Fin j × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N
  let F : Fin j × ℕ → NNReal := fun x => ‖PowerSeries.coeff x.2 (B.ψ (fieldInclusion U (U.u x.1)))‖₊
  refine ⟨(s.sup F : NNReal), NNReal.coe_nonneg _, ?_, ?_⟩
  · have : s.sup F < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro x hx
      have hx2 : 0 < x.2 := by simp [s] at hx; omega
      have := norm_coeff_substMapUnit_lt U B x.1 x.2 hx2
      rw [← NNReal.coe_lt_coe]; simpa [F] using this
    exact_mod_cast this
  · intro i n I hn hN
    refine (unitWeight_le U B i n I).trans ?_
    have hmem : (i, n) ∈ s := by simp [s]; omega
    have := Finset.le_sup (f := F) hmem
    rw [← NNReal.coe_le_coe] at this
    simpa [F] using this

noncomputable def substitutionUnit : series j P →+* PowerSeries (series j P) :=
  substitutionMap (unitWeight U B) (fun i => ((U.u i : U.K') : P)) (unitWeight_zero U B)

lemma substMapUnit_le (f : series j P) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ C)
    (n : ℕ) (I : Fin j →₀ ℕ) : ‖MvPowerSeries.coeff I (PowerSeries.coeff n (substitutionUnit U B f))‖ ≤ C :=
  (norm_coeff_substMap_le (unitWeight U B) _ (unitWeight_zero U B) (unitWeight_one U B) zero_le_one le_rfl (N := 0)
    (fun _ _ _ h1 h2 => absurd h2 (by omega)) hC hf n I).1

lemma substMapUnit_lt (f : series j P) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (n : ℕ) (hn : 0 < n) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ I, ‖MvPowerSeries.coeff I (PowerSeries.coeff n (substitutionUnit U B f))‖ ≤ ρ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := unitWeight_rho U B n
  refine ⟨1 * ρ, by linarith, fun I => ?_⟩
  exact (norm_coeff_substMap_le (unitWeight U B) _ (unitWeight_zero U B) (unitWeight_one U B) hρ0 hρ1.le hρ zero_le_one hf n I).2 hn le_rfl

lemma bddAbove_coeff_substMapUnit (f : U.O) (n : ℕ) : IsBounded (PowerSeries.coeff n (substitutionUnit U B (f : series j P))) := by
  obtain ⟨C, hC⟩ := isBounded_of_integers U f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, fun I => substMapUnit_le U B _ hC0 hC n I⟩

noncomputable def substitutionStalkHom : U.O →+* PowerSeries U.O :=
  liftSeries (U.O.val : U.O →+* series j P) (fun _ _ h => Subtype.ext h) ((substitutionUnit U B).comp U.O.val)
    (fun f n => ⟨PowerSeries.coeff n (substitutionUnit U B (f : series j P)), (U.O_eq _).2 (bddAbove_coeff_substMapUnit U B f n)⟩)
    (fun _ _ => rfl)

lemma coe_coeff_substMapIntegers (f : U.O) (n : ℕ) :
    ((PowerSeries.coeff n (substitutionStalkHom U B f) : U.O) : series j P) = PowerSeries.coeff n (substitutionUnit U B f) := by
  unfold substitutionStalkHom liftSeries
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_substMapIntegers (f : U.O) :
    PowerSeries.map (U.O.val : U.O →+* series j P) (substitutionStalkHom U B f) = substitutionUnit U B f := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_substMapIntegers U B f n

lemma constantCoeff_substMapIntegers (f : U.O) : PowerSeries.coeff 0 (substitutionStalkHom U B f) = f :=
  Subtype.ext (by rw [coe_coeff_substMapIntegers]; exact constantCoeff_substMap _ _ _ _)

lemma substMapIntegers_algebraMap (a : P) :
    substitutionStalkHom U B (algebraMap P U.O a) = PowerSeries.C (algebraMap P U.O a) := by
  apply map_injective_of_injective (U.O.val : U.O →+* series j P) (fun _ _ h => Subtype.ext h)
  rw [map_substMapIntegers, PowerSeries.map_C]
  change substitutionUnit U B ((algebraMap P U.O a : U.O) : series j P) = _
  rw [coe_algebraMap_integers]; exact substMap_C _ _ _ a

lemma supNorm_coeff_substMapIntegers_lt (f : U.O) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P)) (n : ℕ) (hn : 0 < n) :
    supNorm ((PowerSeries.coeff n (substitutionStalkHom U B f) : U.O) : series j P) < 1 := by
  obtain ⟨ρ, hρ1, hρ⟩ := substMapUnit_lt U B _ hf n hn
  rw [coe_coeff_substMapIntegers]
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  exact lt_of_le_of_lt (supNorm_le hρ0 hρ) hρ1

lemma substMapIntegers_taylor : (substitutionStalkHom U B).comp U.taylorExpansion = (PowerSeries.map U.taylorExpansion).comp (substitutionFieldHom U B) := by
  have := charP_powerSeries_integers U
  refine hom_ext_pullback p (R := U.O) U.u U.opb.1 _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_substMapIntegers, PowerSeries.coeff_map, constantCoeff_substMapField]
  · apply map_injective_of_injective (U.O.val : U.O →+* series j P) (fun _ _ h => Subtype.ext h)
    rw [RingHom.comp_apply, RingHom.comp_apply, map_substMapIntegers]
    have e : ∀ F : PowerSeries U.K', PowerSeries.map (U.O.val : U.O →+* series j P)
        (PowerSeries.map U.taylorExpansion F) = PowerSeries.map (taylorSeries U) F := by
      intro F; ext n : 1; simp [taylorSeries]
    rw [e, show ((U.taylorExpansion (U.u i) : U.O) : series j P) = _ from U.taylorExpansion_unit i]
    exact substMap_taylor _ _ _ i

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
