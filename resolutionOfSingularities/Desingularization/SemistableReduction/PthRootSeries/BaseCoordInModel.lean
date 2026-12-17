import Desingularization.SemistableReduction.PthRootSeries.CoordInCoeffField
import Desingularization.SemistableReduction.PthRootSeries.HasseExpansion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

lemma constantCoeff_subst_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ]
    {a : σ → MvPowerSeries τ R} (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero ha0), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, ha0 i, zero_pow hi]), smul_zero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

def baseCoordInModel (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) : Y.S.M :=
  ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩

theorem exists_taylorCompleted_eq_embedding [Fact p.Prime] [CharP k p] (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    ∃ x : Y.KKj, (x : P) = η (t (Fin.castLE hj m)) ∧ Y.tayj x = Y.S.Φ (baseCoordInModel Y m) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  let h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  let f : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have hf : Y.ξ f = η (t (Fin.castLE hj m)) := Y.ξ_L h₀ f rfl
  refine ⟨⟨Y.ξ f, Y.O_le f⟩, hf, ?_⟩
  ext I
  rw [coeff_taylor_eq_hasseDeriv p Y.O Y.O_eq Y.ξ Y.KKj Y.O_le Y.tayj Y.tayj_c ?_ f I]
  · exact (Y.Φ_eq h₀ (baseCoordInModel Y m) I _ rfl rfl).symm
  · intro i g hg
    have he : (⟨Y.ξ g, Y.O_le g⟩ : Y.KKj) = Y.εj i := Subtype.ext (Y.εj_eq i g hg).symm
    rw [he, Y.tayj_ε, ← Y.εj_eq i g hg]

end
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

theorem taylorImmediate_coordInCoeffField [Fact p.Prime] [CharP k p] (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    Y.tay' (coordInCoeffField Y m) = Y.β' m := by
  obtain ⟨x, hx, htx⟩ := exists_taylorCompleted_eq_embedding Y m
  have hxKK : (x : P) ∈ Y.T.KK := by rw [hx]; exact Y.T.L_le _
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hX : HasSubst (fun i : Fin (j + 1) => (X (Fin.castLE hj i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  have hw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun i => (Y.st.quot.1 i).2
  have hw' : HasSubst (fun i => subst (fun i : Fin (j + 1) => (X (Fin.castLE hj i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (Y.w i)) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun i => constantCoeff_X _)]; exact (Y.st.quot.1 i).2
  have hst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero fun i => by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]
  have h2 : Y.S.Φ (baseCoordInModel Y m) = extendVars hj (baseMap Y.S hj m) := by
    rw [BaseChangeJacobian.extendVars_eq_rename, baseMap, BaseChangeJacobian.fiberCoeff_zero_eq_killCompl_baseEmbedding,
      BaseChangeJacobian.rename_restrictToRange_of_vars_lt hj (Y.S.base ⟨Fin.castLE hj m, m.2⟩)]
    rfl
  have h4 : subst Y.c (extendVars hj (subst Y.w (Y.β' m))) = subst Y.T.st (Y.β' m) := by
    unfold extendVars
    rw [subst_comp_subst_apply hw hX, subst_comp_subst_apply hw' hc]
    congr 1
    funext i
    rw [Y.w_eq]; rfl
  have heq : subst Y.T.st (Y.tay' (coordInCoeffField Y m)) = subst Y.T.st (Y.β' m) := by
    rw [← Y.tay'_eq, ← h4, ← (Y.st.fac m).2, ← h2, ← htx, ← Y.taylor_eq_subst_coordSeries x hxKK]
    congr 1
    exact Subtype.ext hx.symm
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tay' (coordInCoeffField Y m) - Y.β' m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, Y.tay'_le _⟩ (Y.st.fac m).1
  have hd : subst Y.T.st (Y.tay' (coordInCoeffField Y m) - Y.β' m) = 0 := by rw [subst_sub hst, heq, sub_self]
  have hs := Y.T.st_iso _ hb
  rw [hd, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hs
  rw [← sub_eq_zero]
  ext I
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I
  rw [← hs] at this
  rw [map_zero]
  exact norm_le_zero_iff.1 this

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
