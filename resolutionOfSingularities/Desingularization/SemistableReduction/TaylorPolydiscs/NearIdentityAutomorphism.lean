import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralCompositionEstimates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {r : ℝ}

lemma monomialSubst_map (i : P →+* Q) (A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (A m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

theorem map_comp (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (A m)) (map i f) := by
  ext J
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine (Eq.trans ?_ h.tsum_eq).symm
  congr 1; funext I
  simp [coeff_map, monomialSubst_map]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma constantCoeff_partialDeriv (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_partialDeriv]; simp

lemma norm_det_eq_one_of_near_one (M : Matrix (Fin j) (Fin j) P) (h1 : ∀ a b, ‖M a b‖ ≤ 1)
    (h2 : ∀ a b, ‖M a b - (1 : Matrix (Fin j) (Fin j) P) a b‖ < 1) : ‖M.det‖ = 1 := by
  classical
  let N : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := Matrix.of fun a b => ⟨M a b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (h1 a b)⟩
  have hN : ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = M.det := by
    rw [show ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype N.det from rfl, RingHom.map_det]; rfl
  have hres : N.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = 1 := by
    ext a b
    simp only [Matrix.map_apply]
    have hsub : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
        (N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b) = 0 := by
      by_contra hne0
      have hne := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne0
      have : ((N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) =
          M a b - (1 : Matrix (Fin j) (Fin j) P) a b := by
        simp only [Matrix.one_apply]; split_ifs <;> simp [N]
      rw [this] at hne
      exact absurd hne (h2 a b).ne
    rw [map_sub, sub_eq_zero] at hsub
    rw [hsub, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdet : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) N.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one]; exact one_ne_zero
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one, hN] at hdet
  exact hdet

theorem isAutomorphism_of_supNorm_sub_X_lt_one {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ1 : ρ < 1) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := by
  classical
  have hc : ∀ m I, ‖coeff I (δ m - X m)‖ ≤ ρ := fun m I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) I).trans (hd m)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m) := fun m I => by
    have e : coeff I (δ m) = coeff I (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + coeff I (δ m - X m) := by
      rw [map_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hc m I).trans hρ1.le))
    rw [coeff_X]; split_ifs <;> simp
  have hconst : ∀ m, ‖constantCoeff (δ m)‖ ≤ ρ := fun m => by
    have := hc m 0
    rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at this
  refine ⟨⟨fun m => ⟨hint m, (hconst m).trans_lt hρ1⟩, ?_⟩, fun m => ⟨hint m, hconst m⟩⟩
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  apply norm_det_eq_one_of_near_one
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_partialDeriv]
    exact hint a _
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_partialDeriv]
    have h := hc a (Finsupp.single b 1)
    rw [map_sub, coeff_X] at h
    have e : (1 : Matrix (Fin j) (Fin j) P) a b =
        if (Finsupp.single b 1 : Fin j →₀ ℕ) = Finsupp.single a 1 then 1 else 0 := by
      rw [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg]
        intro h'
        exact hab (Finsupp.single_left_injective one_ne_zero h').symm
    rw [e]; exact lt_of_le_of_lt h hρ1

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
