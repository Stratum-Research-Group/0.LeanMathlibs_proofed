import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuationRingMap
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

noncomputable def maximalIdealQuotient (β : Fin U.M →₀ ℕ) :
    MvPolynomial (Fin U.M) (residue U.K') ⧸ U.I.restrictScalars (residue U.K') :=
  (U.I.restrictScalars (residue U.K')).mkQ (MvPolynomial.monomial β 1)

lemma exists_basis (S : Finset (Fin U.M →₀ ℕ)) : ∃ (ι : Type u) (_ : Fintype ι) (e : ι → (Fin U.M →₀ ℕ)),
    LinearIndependent (residue U.K') (fun i => maximalIdealQuotient U (e i)) ∧
    ∀ β ∈ S, maximalIdealQuotient U β ∈ Submodule.span (residue U.K') (Set.range fun i => maximalIdealQuotient U (e i)) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (residue U.K') (maximalIdealQuotient U '' (S : Set _))
  have hfin : b.Finite := ((S.finite_toSet).image _).subset hbs
  letI : Fintype b := hfin.fintype
  have hex : ∀ v : b, ∃ β, maximalIdealQuotient U β = v := fun v => by
    obtain ⟨β, -, hβ⟩ := hbs v.2; exact ⟨β, hβ⟩
  choose e he using hex
  have hfe : (fun i => maximalIdealQuotient U (e i)) = (Subtype.val : b → _) := funext he
  refine ⟨b, this, e, by rw [hfe]; exact hli, fun β hβ => ?_⟩
  rw [hfe, Subtype.range_coe, hspan]
  exact Submodule.subset_span ⟨β, hβ, rfl⟩

def variableMod (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a n => variableInAlgebra U a ^ n

lemma algebraMonomial_coe (β : Fin U.M →₀ ℕ) : (variableMod U β : P) = β.prod fun a n => U.x a ^ n := by
  simp [variableMod, Finsupp.prod, variableInAlgebra]

lemma norm_algebraMonomial (β : Fin U.M →₀ ℕ) : ‖(variableMod U β : P)‖ ≤ 1 := by
  rw [algebraMonomial_coe, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2

lemma eval_monomial (β : Fin U.M →₀ ℕ) (c : U.K') :
    evalAtField U.K' U.x (MvPolynomial.monomial β c) = (c : P) * (variableMod U β : P) := by
  rw [evalAtField, eval₂_monomial, algebraMonomial_coe]; rfl

lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin U.M) U.K') :
    evalAtField U.K' U.x (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtField U.K' U.x (f i) := by
  simp only [evalAtField]
  exact _root_.map_sum (eval₂Hom U.K'.subtype U.x) f s

lemma reduction_sum {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (c : ι → U.K') (hc : ∀ i, ‖c i‖ ≤ 1) :
    reduction ((∑ i, MvPolynomial.monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (∑ i, MvPolynomial.monomial (e i) (restrictScalars (c i))) := by
  classical
  intro γ
  have hn : ‖MvPolynomial.coeff γ (∑ i, MvPolynomial.monomial (e i) (c i))‖ ≤ 1 := by
    rw [coeff_sum]
    exact norm_sum_le_one _ _ fun i _ => by
      rw [coeff_monomial]; split_ifs
      · exact hc i
      · simp
  refine ⟨⟨_, mem_valuationSubring.2 hn⟩, by rw [MvPolynomial.coeff_coe], ?_⟩
  rw [← residue_coe]
  change restrictScalars (MvPolynomial.coeff γ (∑ i, MvPolynomial.monomial (e i) (c i))) = _
  rw [coeff_sum, coeff_sum, map_sum _ _ fun i _ => by
    rw [coeff_monomial]; split_ifs
    · exact hc i
    · simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero

lemma mkQ_sum {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (r : ι → residue U.K') :
    (U.I.restrictScalars (residue U.K')).mkQ (∑ i, MvPolynomial.monomial (e i) (r i)) = ∑ i, r i • maximalIdealQuotient U (e i) := by
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [maximalIdealQuotient, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem orthonormal {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (residue U.K') (fun i => maximalIdealQuotient U (e i))) (c : ι → U.K') :
    ∀ i, ‖(c i : P)‖ ≤ ‖∑ i, (c i : P) * (variableMod U (e i) : P)‖ := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => ‖(c i : P)‖
  set m := c i₁
  have hm : 0 < ‖(m : P)‖ := lt_of_le_of_lt (norm_nonneg _) (hi₀.trans_le (hi₁ i₀))
  have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
  set c' : ι → U.K' := fun i => c i / m
  have hc' : ∀ i, ‖c' i‖ ≤ 1 := fun i => by
    change ‖((c i / m : U.K') : P)‖ ≤ 1
    rw [Subfield.coe_div, norm_div, div_le_one hm]; exact hi₁ i
  set Gp : MvPolynomial (Fin U.M) U.K' := ∑ i, MvPolynomial.monomial (e i) (c' i)
  have hev : ‖evalAtField U.K' U.x Gp‖ < 1 := by
    have e1 : evalAtField U.K' U.x Gp = (∑ i, (c i : P) * (variableMod U (e i) : P)) / (m : P) := by
      rw [eval_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial]; simp only [c', Subfield.coe_div]; ring
    rw [e1, norm_div, div_lt_one hm]
    exact hi₀.trans_le (hi₁ i₀)
  have hI : (∑ i, MvPolynomial.monomial (e i) (restrictScalars (c' i))) ∈ U.I := (U.I_eq _).2 ⟨Gp, reduction_sum U e c' hc', hev⟩
  have h0 : ∑ i, restrictScalars (c' i) • maximalIdealQuotient U (e i) = 0 := by
    rw [← mkQ_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI
  have := Fintype.linearIndependent_iff.1 hli _ h0 i₁
  have h1 : c' i₁ = 1 := div_self hm0
  rw [h1, residue_one] at this
  exact one_ne_zero this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
