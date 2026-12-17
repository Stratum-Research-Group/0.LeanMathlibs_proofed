import Desingularization.SemistableReduction.PthRootSeries.TaylorSubValue
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem taylorSubValue_powerSeriesSubst_and_valueAt {S₀ : P} (h : ‖S₀‖ < 1) {e g : PowerSeries P} (he : CoeffsNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0) (hg : CoeffsNormLeOne g) :
    taylorSubValue S₀ (PowerSeries.subst e g) = PowerSeries.subst (taylorSubValue S₀ e) (taylorSubValue (valueAt S₀ e) g) ∧
      valueAt S₀ (PowerSeries.subst e g) = valueAt (valueAt S₀ e) g := by
  have hx := const_mem_disc_of_norm_lt_one (j := 1) h
  set G : Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P := fun _ => substVariable 0 e with hG
  have hGi : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun _ =>
    ⟨coeffsNormLeOne_substVariable 0 he, by rw [hG, constantCoeff_substVariable, he0]⟩
  have hE : substVariable 0 (PowerSeries.subst e g) = subst G (substVariable 0 g) := by
    rw [substVariable_powerSeriesSubst 0 he0, subst_substVariable 0 (fun m => (hGi m).2)]
  have hsi : CoeffsNormLeOne (PowerSeries.subst e g) :=
    coeffsNormLeOne_of_substVariable 0 (hE ▸ coeffsNormLeOne_subst_of_constantCoeff_eq_zero hGi (coeffsNormLeOne_substVariable 0 hg))
  obtain ⟨k1, k2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue hx 0 rfl hsi
  obtain ⟨e1, e2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue hx 0 rfl he
  obtain ⟨-, hr0, -, hv⟩ := taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h he
  obtain ⟨g1, g2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue (const_mem_disc_of_norm_lt_one (j := 1) (hv he0)) 0 rfl hg
  obtain ⟨s1, s2⟩ := mvTaylorSubValue_subst_and_evalAt_subst hx hGi (coeffsNormLeOne_substVariable 0 hg)
  constructor
  · apply substVariable_injective (0 : Fin 1)
    have hb := subst_substVariable (0 : Fin 1) (b := fun _ : Fin 1 => (substVariable 0 (taylorSubValue S₀ e) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P))
      (fun _ => by rw [constantCoeff_substVariable, hr0]) (taylorSubValue (valueAt S₀ e) g)
    rw [k1, hE, s1, substVariable_powerSeriesSubst 0 hr0, ← hb, g1, e1, e2]
  · rw [k2, hE, s2, g2, e2]

lemma eq_C_constantCoeff_of_fin_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) : F = C (constantCoeff F) := by
  ext I
  have : I = 0 := Finsupp.ext fun a => a.elim0
  subst this
  simp

theorem taylorSubValue_mvSubst_and_valueAt_mvSubst {S₀ : P} (h : ‖S₀‖ < 1) {u : Fin j → PowerSeries P}
    (hu : ∀ m, CoeffsNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffsNormLeOne F) :
    taylorSubValue S₀ (subst u F) = subst (fun m => taylorSubValue S₀ (u m)) (mvTaylorSubValue (fun m => valueAt S₀ (u m)) F) ∧
      valueAt S₀ (subst u F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => valueAt S₀ (u m)) F := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [eq_C_constantCoeff_of_fin_zero F]
    set c := constantCoeff F
    have h1 : subst u (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = PowerSeries.C c := subst_C c
    have hv : valueAt S₀ (PowerSeries.C c) = c := by
      rw [valueAt, taylorExpansionAt_C]; simp
    have hrc : mvTaylorSubValue (fun m => valueAt S₀ (u m)) (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = 0 := by
      rw [mvTaylorSubValue, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_self]
    have h0 : (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = C 0 := (map_zero _).symm
    rw [h1, hrc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hv, h0, subst_C]
    refine ⟨?_, rfl⟩
    rw [taylorSubValue, taylorExpansionAt_C, hv, sub_self, map_zero]
  · set i : Fin j := ⟨0, hj⟩
    have hx := const_mem_disc_of_norm_lt_one (j := j) h
    set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => substVariable i (u m) with hG
    have hGi : ∀ m, CoeffsNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun m =>
      ⟨coeffsNormLeOne_substVariable i (hu m).1, by rw [hG, constantCoeff_substVariable, (hu m).2]⟩
    have hE : substVariable i (subst u F) = subst G F := substVariable_subst i (fun m => (hu m).2) F
    have hsi : CoeffsNormLeOne (subst u F) := coeffsNormLeOne_of_substVariable i (hE ▸ coeffsNormLeOne_subst_of_constantCoeff_eq_zero hGi hF)
    obtain ⟨k1, k2⟩ := substVariable_taylorSubValue_eq_mvTaylorSubValue hx i rfl hsi
    obtain ⟨s1, s2⟩ := mvTaylorSubValue_subst_and_evalAt_subst hx hGi hF
    have hum : ∀ m, substVariable i (taylorSubValue S₀ (u m)) = mvTaylorSubValue (fun _ => S₀) (G m) ∧
        valueAt S₀ (u m) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => S₀) (G m) := fun m => substVariable_taylorSubValue_eq_mvTaylorSubValue hx i rfl (hu m).1
    have hr0 : ∀ m, PowerSeries.constantCoeff (taylorSubValue S₀ (u m)) = 0 :=
      fun m => (taylorSubValue_coeffsNormLeOne_and_norm_valueAt_le h (hu m).1).2.1
    constructor
    · apply substVariable_injective i
      rw [k1, hE, s1, substVariable_subst i hr0]
      congr 1
      · funext m
        exact (hum m).1.symm
      · congr 1
        funext m
        exact (hum m).2.symm
    · rw [k2, hE, s2]
      congr 1
      funext m
      exact (hum m).2.symm

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
