import Desingularization.SemistableReduction.TaylorPolydiscs.DerivationsAlongTranscendenceBasis
import Desingularization.SemistableReduction.TaylorPolydiscs.PthRootSeriesExpansion
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]

lemma charP_E (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : CharP G.E p :=
  charP_of_injective_ringHom (f := G.ψ.comp (algebraMap P G.O)) (RingHom.injective _) p

theorem taylorMap_algebraMap_eq_C (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : P) :
    G.taylor (G.ψ (algebraMap P G.O x)) = C (G.ψ (algebraMap P G.O x)) := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_E G
  have : ExpChar G.E p := ExpChar.prime hp
  classical
  ext K
  by_cases hK : K = 0
  · subst hK
    rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact hK (Finsupp.ext h)
    have hlt : K i < p ^ K i := Nat.lt_pow_self hp.one_lt
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos (K i))
    rw [coeff_C, if_neg hK, ← hy, map_pow, map_pow, map_pow,
      ← map_iterateFrobenius_expand p hp.ne_zero, coeff_map,
      coeff_expand_of_not_dvd _ _ _ (i := i) (fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h)
        (not_le.2 hlt)), map_zero]

noncomputable def taylorLinearCoeff (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => coeff (Finsupp.single b 1) (G.taylor (G.ψ F))) (by intro x y; simp)

noncomputable def partialDeriv (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (F : G.O) : G.O :=
  ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv ((G.O_eq _).1 F.2) b)⟩

noncomputable def gaussPartialDeriv (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => G.ψ (partialDeriv G b F)) (by
    intro x y; rw [← map_add]; congr 1; apply Subtype.ext
    simp only [partialDeriv, Subalgebra.coe_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add])

lemma taylorLinearCoeff_mul (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (x y : G.O) :
    taylorLinearCoeff G b (x * y) = G.ψ x * taylorLinearCoeff G b y + G.ψ y * taylorLinearCoeff G b x := by
  simp only [taylorLinearCoeff, AddMonoidHom.mk'_apply, map_mul, coeff_single_one_mul, G.constantCoeff_taylor]; ring

lemma gaussPartialDeriv_mul (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b : Fin j) (x y : G.O) :
    gaussPartialDeriv G b (x * y) = G.ψ x * gaussPartialDeriv G b y + G.ψ y * gaussPartialDeriv G b x := by
  simp only [gaussPartialDeriv, AddMonoidHom.mk'_apply]
  rw [← map_mul, ← map_mul, ← map_add]; congr 1; apply Subtype.ext
  simp only [partialDeriv, Subalgebra.coe_mul, Subalgebra.coe_add]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma taylorLinearCoeff_u_eq_gaussPartialDeriv (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (b m : Fin j) : taylorLinearCoeff G b (G.u m) = gaussPartialDeriv G b (G.u m) := by
  classical
  simp only [taylorLinearCoeff, gaussPartialDeriv, AddMonoidHom.mk'_apply, G.taylor_coordinate, map_add, coeff_single_one_C, zero_add, coeff_X]
  by_cases h : b = m
  · subst h
    rw [if_pos rfl, ← map_one G.ψ]; congr 1; apply Subtype.ext
    simp only [partialDeriv, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X_self, OneMemClass.coe_one]
  · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e)), ← map_zero G.ψ]
    congr 1; apply Subtype.ext
    simp only [partialDeriv, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X_of_ne (Ne.symm h),
      ZeroMemClass.coe_zero]

lemma exists_eq_sum_prod_u_pow_mul_pow_char (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (F : G.O) :
    ∃ g : (Fin j → Fin p) → G.O, F = ∑ I, (∏ m, G.u m ^ (I m : ℕ)) * g I ^ p := by
  have hp := (Fact.out : p.Prime)
  have hex : ∀ x : P, ∃ y, y ^ p = x := fun x => IsAlgClosed.exists_pow_nat_eq x hp.pos
  choose r hr using hex
  have hrn : ∀ x, ‖r x‖ ≤ max 1 ‖x‖ := by
    intro x
    by_cases h1 : ‖r x‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      calc ‖r x‖ ≤ ‖r x‖ ^ p := le_self_pow₀ (le_of_lt (not_le.1 h1)) hp.ne_zero
        _ = ‖x‖ := by rw [← norm_pow, hr]
  obtain ⟨Cb, hCb⟩ := (G.O_eq F).1 F.2
  refine ⟨fun I => ⟨pthRootSeries r I (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ⟨max 1 Cb, fun J => ?_⟩⟩, ?_⟩
  · rw [coeff_pthRootSeries]; exact (hrn _).trans (max_le_max le_rfl (hCb _))
  · apply Subtype.ext
    push_cast
    simp only [G.u_eq]
    conv_lhs => rw [eq_sum_monomial_mul_pthRootSeries_pow r hr (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← prod_X_pow_eq_monomial]
    simp only [finsuppOfFin_apply]

theorem coeff_single_one_taylorMap_eq_pd (hac : IsAlgClosed P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (F : G.O) (b : Fin j)
    (hF : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ G.O) :
    coeff (Finsupp.single b 1) (G.taylor (G.ψ F)) = G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hF⟩ := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_E G
  let D : G.O →+ G.E := taylorLinearCoeff G b - gaussPartialDeriv G b
  have hD : ∀ x y, D (x * y) = G.ψ x * D y + G.ψ y * D x := by
    intro x y
    simp only [D, AddMonoidHom.sub_apply, taylorLinearCoeff_mul, gaussPartialDeriv_mul]; ring
  have hu : ∀ m, D (G.u m) = 0 := by
    intro m; simp only [D, AddMonoidHom.sub_apply, taylorLinearCoeff_u_eq_gaussPartialDeriv, sub_self]
  obtain ⟨g, hg⟩ := exists_eq_sum_prod_u_pow_mul_pow_char hac G F
  have h0 : D F = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [hD, map_prod_pow_eq_zero_of_leibniz G.ψ D _ hD _ hu, map_pow_char_eq_zero_of_leibniz G.ψ D hp.ne_zero hD, mul_zero, mul_zero, add_zero]
  have : taylorLinearCoeff G b F = gaussPartialDeriv G b F := sub_eq_zero.1 h0
  exact this

end
end Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
