import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitFactor
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def constantCoeff : Option σ → PowerSeries P := fun o => o.elim PowerSeries.X fun _ => 0

lemma eval_zero_eq_constantCoeff : zeroSet (constantCoeff (σ := σ) (P := P)) := fun o => by cases o <;> simp [constantCoeff]

noncomputable def linearTerm (φ : σ → MvPowerSeries (Option σ) P) (m : σ) : PowerSeries P :=
  PowerSeries.mk fun e => coeff (Finsupp.single none e) (φ m)

lemma coeff_linearPart (φ : σ → MvPowerSeries (Option σ) P) (m : σ) (e : ℕ) :
    PowerSeries.coeff e (linearTerm φ m) = coeff (Finsupp.single none e) (φ m) := PowerSeries.coeff_mk _ _

lemma subst_constantCoeff (G : MvPowerSeries (Option σ) P) (e : ℕ) :
    PowerSeries.coeff e (subst (constantCoeff (σ := σ)) G) = coeff (Finsupp.single none e) G := by
  classical
  rw [coeff_subst_eq_finsum eval_zero_eq_constantCoeff G e (insert (Finsupp.single none e) (substitution (Option σ) e))
    (Finset.subset_insert _ _), Finset.sum_eq_single (Finsupp.single none e)]
  · rw [monomial_single]; simp [constantCoeff]
  · intro J _ hJ
    by_cases hs : ∃ s, J (some s) ≠ 0
    · obtain ⟨s, hs⟩ := hs
      have : minOrder (constantCoeff (σ := σ) (P := P)) J = 0 := by
        rw [monomial_eq]
        exact Finset.prod_eq_zero (i := some s) (Finsupp.mem_support_iff.2 hs) (by
          simp [constantCoeff, zero_pow hs])
      rw [this, map_zero, mul_zero]
    · push Not at hs
      have hJ' : J = Finsupp.single none (J none) := by
        ext o; cases o with
        | none => simp
        | some s => simp [hs s]
      have hne : J none ≠ e := fun h => hJ (by rw [hJ', h])
      rw [hJ', monomial_single]; simp [constantCoeff, PowerSeries.coeff_X_pow, hne.symm]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma subst_constantCoeff_eq_linearPart (φ : σ → MvPowerSeries (Option σ) P) (m : σ) :
    subst (constantCoeff (σ := σ)) (φ m) = linearTerm φ m := by
  ext e; rw [subst_constantCoeff, coeff_linearPart]

lemma subst_zero_fun (G : MvPowerSeries σ P) :
    subst (fun _ : σ => (0 : PowerSeries P)) G = PowerSeries.C (MvPowerSeries.constantCoeff G) := by
  classical
  have hz : zeroSet (fun _ : σ => (0 : PowerSeries P)) := fun _ => by simp
  ext e
  rw [coeff_subst_eq_finsum hz G e (insert 0 (substitution σ e)) (Finset.subset_insert _ _), Finset.sum_eq_single 0]
  · rw [monomial_zero, PowerSeries.coeff_C, PowerSeries.coeff_one]
    split_ifs <;> simp
  · intro J _ hJ
    obtain ⟨s, hs⟩ : J.support.Nonempty := Finsupp.support_nonempty_iff.2 hJ
    have : minOrder (fun _ : σ => (0 : PowerSeries P)) J = 0 := by
      rw [monomial_eq]; exact Finset.prod_eq_zero hs (by simp [zero_pow (Finsupp.mem_support_iff.1 hs)])
    rw [this, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma exists_solution_on_line {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P}
    (hF : IsFlow β i lam φ) (m : σ) :
    subst (linearTerm φ) (β m) = PowerSeries.C (MvPowerSeries.constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hF.1 m).2
  have ha : HasSubst (constantCoeff (σ := σ) (P := P)) := eval_zero_eq_constantCoeff.hasSubst
  have hsome : HasSubst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m' => by simp
  have e1 : subst (constantCoeff (σ := σ)) (subst φ (β m)) = subst (linearTerm φ) (β m) := by
    rw [subst_comp_subst_apply hφ ha]
    congr 1; funext m'; exact subst_constantCoeff_eq_linearPart φ m'
  rw [← e1, hF.2.2 m, subst_add ha, subst_comp_subst_apply hsome ha]
  have e2 : (fun m' : σ => subst (constantCoeff (σ := σ) (P := P)) (X (some m') : MvPowerSeries (Option σ) P)) =
      fun _ => 0 := by
    funext m'; rw [subst_X ha]; rfl
  rw [e2, subst_zero_fun]
  congr 1
  split_ifs
  · rw [subst_mul ha, subst_X ha]
    congr 1
    · rw [subst_C]; rfl
  · rw [← coe_substAlgHom ha, map_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
