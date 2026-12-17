import Desingularization.SemistableReduction.PthRootSeries.DivisionQuotient
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def lineSubstitution : Option σ → PowerSeries P := fun o => o.elim PowerSeries.X fun _ => 0

lemma constantCoeffsZero_lineSubstitution : ConstantCoeffsZero (lineSubstitution (σ := σ) (P := P)) := fun o => by cases o <;> simp [lineSubstitution]

noncomputable def lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) : PowerSeries P :=
  PowerSeries.mk fun e => coeff (Finsupp.single none e) (φ m)

lemma coeff_lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) (e : ℕ) :
    PowerSeries.coeff e (lineSeries φ m) = coeff (Finsupp.single none e) (φ m) := PowerSeries.coeff_mk _ _

lemma coeff_subst_lineSubstitution (G : MvPowerSeries (Option σ) P) (e : ℕ) :
    PowerSeries.coeff e (subst (lineSubstitution (σ := σ)) G) = coeff (Finsupp.single none e) G := by
  classical
  rw [coeff_subst_eq_sum_coeff_mul constantCoeffsZero_lineSubstitution G e (insert (Finsupp.single none e) (multiIndicesDegreeLe (Option σ) e))
    (Finset.subset_insert _ _), Finset.sum_eq_single (Finsupp.single none e)]
  · rw [monomialOfFamily_single]; simp [lineSubstitution]
  · intro J _ hJ
    by_cases hs : ∃ s, J (some s) ≠ 0
    · obtain ⟨s, hs⟩ := hs
      have : monomialOfFamily (lineSubstitution (σ := σ) (P := P)) J = 0 := by
        rw [monomialOfFamily_eq_prod_pow]
        exact Finset.prod_eq_zero (i := some s) (Finsupp.mem_support_iff.2 hs) (by
          simp [lineSubstitution, zero_pow hs])
      rw [this, map_zero, mul_zero]
    · push Not at hs
      have hJ' : J = Finsupp.single none (J none) := by
        ext o; cases o with
        | none => simp
        | some s => simp [hs s]
      have hne : J none ≠ e := fun h => hJ (by rw [hJ', h])
      rw [hJ', monomialOfFamily_single]; simp [lineSubstitution, PowerSeries.coeff_X_pow, hne.symm]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma subst_lineSubstitution_eq_lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) :
    subst (lineSubstitution (σ := σ)) (φ m) = lineSeries φ m := by
  ext e; rw [coeff_subst_lineSubstitution, coeff_lineSeries]

lemma subst_zero_eq_C_constantCoeff (G : MvPowerSeries σ P) :
    subst (fun _ : σ => (0 : PowerSeries P)) G = PowerSeries.C (constantCoeff G) := by
  classical
  have hz : ConstantCoeffsZero (fun _ : σ => (0 : PowerSeries P)) := fun _ => by simp
  ext e
  rw [coeff_subst_eq_sum_coeff_mul hz G e (insert 0 (multiIndicesDegreeLe σ e)) (Finset.subset_insert _ _), Finset.sum_eq_single 0]
  · rw [monomialOfFamily_zero, PowerSeries.coeff_C, PowerSeries.coeff_one]
    split_ifs <;> simp
  · intro J _ hJ
    obtain ⟨s, hs⟩ : J.support.Nonempty := Finsupp.support_nonempty_iff.2 hJ
    have : monomialOfFamily (fun _ : σ => (0 : PowerSeries P)) J = 0 := by
      rw [monomialOfFamily_eq_prod_pow]; exact Finset.prod_eq_zero hs (by simp [zero_pow (Finsupp.mem_support_iff.1 hs)])
    rw [this, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma subst_lineSeries_of_isLineFlow {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P}
    (hF : IsLineFlow β i lam φ) (m : σ) :
    subst (lineSeries φ) (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hF.1 m).2
  have ha : HasSubst (lineSubstitution (σ := σ) (P := P)) := constantCoeffsZero_lineSubstitution.hasSubst
  have hsome : HasSubst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m' => by simp
  have e1 : subst (lineSubstitution (σ := σ)) (subst φ (β m)) = subst (lineSeries φ) (β m) := by
    rw [subst_comp_subst_apply hφ ha]
    congr 1; funext m'; exact subst_lineSubstitution_eq_lineSeries φ m'
  rw [← e1, hF.2.2 m, subst_add ha, subst_comp_subst_apply hsome ha]
  have e2 : (fun m' : σ => subst (lineSubstitution (σ := σ) (P := P)) (X (some m') : MvPowerSeries (Option σ) P)) =
      fun _ => 0 := by
    funext m'; rw [subst_X ha]; rfl
  rw [e2, subst_zero_eq_C_constantCoeff]
  congr 1
  split_ifs
  · rw [subst_mul ha, subst_X ha]
    congr 1
    · rw [subst_C]; rfl
  · rw [← coe_substAlgHom ha, map_zero]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
