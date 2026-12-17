import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DerivationLeibnizRule
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootSeries
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]

lemma charP_field (G : GlobalFrames.GlobalFrame p j P) : CharP G.E p :=
  charP_of_injective_ringHom (f := G.ψ.comp (algebraMap P G.O)) (RingHom.injective _) p

theorem taylor_C (hac : IsAlgClosed P) (G : GlobalFrames.GlobalFrame p j P) (x : P) :
    G.taylor (G.ψ (algebraMap P G.O x)) = C (G.ψ (algebraMap P G.O x)) := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_field G
  have : ExpChar G.E p := ExpChar.prime hp
  classical
  ext K
  by_cases hK : K = 0
  · subst hK
    rw [coeff_zero_eq_constantCoeff_apply, G.taylor_coeff, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_C]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h
      push Not at h
      exact hK (Finsupp.ext h)
    have hlt : K i < p ^ K i := Nat.lt_pow_self hp.one_lt
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos (K i))
    rw [coeff_C, if_neg hK, ← hy, map_pow, map_pow, map_pow,
      ← map_iterateFrobenius_expand p hp.ne_zero, coeff_map,
      coeff_expand_of_not_dvd _ _ _ (i := i)
        (fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h) (not_le.2 hlt)), map_zero]

noncomputable def firstDerivation (G : GlobalFrames.GlobalFrame p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => coeff (Finsupp.single b 1) (G.taylor (G.ψ F))) (by intro x y; simp)

noncomputable def pairingRing (G : GlobalFrames.GlobalFrame p j P) (b : Fin j) (F : G.O) : G.O :=
  ⟨pairing b (F : GlobalFrames.series j P), (G.O_eq _).2 (SeriesComposition.isBounded_pderiv ((G.O_eq _).1 F.2) b)⟩

noncomputable def secondDerivation (G : GlobalFrames.GlobalFrame p j P) (b : Fin j) : G.O →+ G.E :=
  AddMonoidHom.mk' (fun F => G.ψ (pairingRing G b F)) (by
    intro x y; rw [← map_add]; congr 1; apply Subtype.ext
    simp only [pairingRing, Subalgebra.coe_add, SeriesComposition.pderiv_add])

lemma derivFst_mul (G : GlobalFrames.GlobalFrame p j P) (b : Fin j) (x y : G.O) :
    firstDerivation G b (x * y) = G.ψ x * firstDerivation G b y + G.ψ y * firstDerivation G b x := by
  simp only [firstDerivation, AddMonoidHom.mk'_apply, map_mul, coeff_single_one_mul, G.taylor_coeff]
  ring

lemma derivSnd_mul (G : GlobalFrames.GlobalFrame p j P) (b : Fin j) (x y : G.O) :
    secondDerivation G b (x * y) = G.ψ x * secondDerivation G b y + G.ψ y * secondDerivation G b x := by
  simp only [secondDerivation, AddMonoidHom.mk'_apply]
  rw [← map_mul, ← map_mul, ← map_add]
  congr 1
  apply Subtype.ext
  simp only [pairingRing, Subalgebra.coe_mul, Subalgebra.coe_add]
  rw [SeriesComposition.pderiv_eq, SeriesComposition.pderiv_eq, SeriesComposition.pderiv_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma derivFst_derivSnd_apply (G : GlobalFrames.GlobalFrame p j P) (b m : Fin j) : firstDerivation G b (G.u m) = secondDerivation G b (G.u m) := by
  classical
  simp only [firstDerivation, secondDerivation, AddMonoidHom.mk'_apply, G.taylor_unit, map_add, coeff_single_one_C, zero_add,
    coeff_X]
  by_cases h : b = m
  · subst h
    rw [if_pos rfl, ← map_one G.ψ]
    congr 1
    apply Subtype.ext
    simp only [pairingRing, G.u_eq, SeriesComposition.pderiv_eq, MvPowerSeries.pderiv_X_self, OneMemClass.coe_one]
  · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e)), ← map_zero G.ψ]
    congr 1
    apply Subtype.ext
    simp only [pairingRing, G.u_eq, SeriesComposition.pderiv_eq, MvPowerSeries.pderiv_X_of_ne (Ne.symm h),
      ZeroMemClass.coe_zero]

lemma decompose_of_mem_integers (hac : IsAlgClosed P) (G : GlobalFrames.GlobalFrame p j P) (F : G.O) :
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
  refine ⟨fun I => ⟨rootSeries r I (F : GlobalFrames.series j P), (G.O_eq _).2 ⟨max 1 Cb, fun J => ?_⟩⟩, ?_⟩
  · rw [coeff_rootSeries]
    exact (hrn _).trans (max_le_max le_rfl (hCb _))
  · apply Subtype.ext
    push_cast
    simp only [G.u_eq]
    conv_lhs => rw [decompose_pow_char r hr (F : GlobalFrames.series j P)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← prod_X_pow_eq]
    simp only [ofFin_apply]

theorem taylor_linear (hac : IsAlgClosed P) (G : GlobalFrames.GlobalFrame p j P) (F : G.O) (b : Fin j)
    (hF : pairing b (F : GlobalFrames.series j P) ∈ G.O) :
    coeff (Finsupp.single b 1) (G.taylor (G.ψ F)) = G.ψ ⟨pairing b (F : GlobalFrames.series j P), hF⟩ := by
  have hp := (Fact.out : p.Prime)
  have : CharP G.E p := charP_field G
  let D : G.O →+ G.E := firstDerivation G b - secondDerivation G b
  have hD : ∀ x y, D (x * y) = G.ψ x * D y + G.ψ y * D x := by
    intro x y
    simp only [D, AddMonoidHom.sub_apply, derivFst_mul, derivSnd_mul]
    ring
  have hu : ∀ m, D (G.u m) = 0 := by
    intro m
    simp only [D, AddMonoidHom.sub_apply, derivFst_derivSnd_apply, sub_self]
  obtain ⟨g, hg⟩ := decompose_of_mem_integers hac G F
  have h0 : D F = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [hD, deriv_prod_pow G.ψ D _ hD _ hu, deriv_pow_char G.ψ D hp.ne_zero hD, mul_zero, mul_zero,
      add_zero]
  have : firstDerivation G b F = secondDerivation G b F := sub_eq_zero.1 h0
  exact this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
