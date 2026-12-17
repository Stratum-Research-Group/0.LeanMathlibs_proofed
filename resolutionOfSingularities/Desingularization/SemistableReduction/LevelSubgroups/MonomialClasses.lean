import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.ResidueMapOnBoundedSeries
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

noncomputable def monomialClass (β : Fin U.M →₀ ℕ) :
    MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') ⧸ U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
  (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).mkQ (MvPolynomial.monomial β 1)

lemma exists_linearIndependent_monomialClass_span (S : Finset (Fin U.M →₀ ℕ)) : ∃ (ι : Type u) (_ : Fintype ι) (e : ι → (Fin U.M →₀ ℕ)),
    LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i)) ∧
    ∀ β ∈ S, monomialClass U β ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Set.range fun i => monomialClass U (e i)) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (monomialClass U '' (S : Set _))
  have hfin : b.Finite := ((S.finite_toSet).image _).subset hbs
  letI : Fintype b := hfin.fintype
  have hex : ∀ v : b, ∃ β, monomialClass U β = v := fun v => by
    obtain ⟨β, -, hβ⟩ := hbs v.2
    exact ⟨β, hβ⟩
  choose e he using hex
  have hfe : (fun i => monomialClass U (e i)) = (Subtype.val : b → _) := funext he
  refine ⟨b, this, e, by rw [hfe]; exact hli, fun β hβ => ?_⟩
  rw [hfe, Subtype.range_coe, hspan]
  exact Submodule.subset_span ⟨β, hβ, rfl⟩

def coordMonomialAffine (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a n => coordAffine U a ^ n

lemma coordMonomialAffine_coe_eq_prod (β : Fin U.M →₀ ℕ) : (coordMonomialAffine U β : P) = β.prod fun a n => U.x a ^ n := by
  simp [coordMonomialAffine, Finsupp.prod, coordAffine]

lemma norm_coordMonomialAffine_le_one (β : Fin U.M →₀ ℕ) : ‖(coordMonomialAffine U β : P)‖ ≤ 1 := by
  rw [coordMonomialAffine_coe_eq_prod, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2

lemma evalCoeffField_monomial (β : Fin U.M →₀ ℕ) (c : U.K') :
    evalCoeffField U.K' U.x (MvPolynomial.monomial β c) = (c : P) * (coordMonomialAffine U β : P) := by
  rw [evalCoeffField, eval₂_monomial, coordMonomialAffine_coe_eq_prod]; rfl

lemma evalCoeffField_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin U.M) U.K') :
    evalCoeffField U.K' U.x (∑ i ∈ s, f i) = ∑ i ∈ s, evalCoeffField U.K' U.x (f i) := by
  simp only [evalCoeffField]
  exact map_sum (eval₂Hom U.K'.subtype U.x) f s

lemma red_sum_monomial {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (c : ι → U.K') (hc : ∀ i, ‖c i‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((∑ i, MvPolynomial.monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (∑ i, MvPolynomial.monomial (e i) (residue (c i))) := by
  classical
  intro γ
  have hn : ‖MvPolynomial.coeff γ (∑ i, MvPolynomial.monomial (e i) (c i))‖ ≤ 1 := by
    rw [coeff_sum]
    exact norm_sum_le_one _ _ fun i _ => by
      rw [coeff_monomial]; split_ifs
      · exact hc i
      · simp
  refine ⟨⟨_, mem_valuationSubring_iff.2 hn⟩, by rw [MvPolynomial.coeff_coe], ?_⟩
  rw [← residue_coe]
  change residue (MvPolynomial.coeff γ (∑ i, MvPolynomial.monomial (e i) (c i))) = _
  rw [coeff_sum, coeff_sum, residue_sum _ _ fun i _ => by
    rw [coeff_monomial]; split_ifs
    · exact hc i
    · simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact residue_zero

lemma mkQ_sum_monomial {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (r : ι → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :
    (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).mkQ (∑ i, MvPolynomial.monomial (e i) (r i)) = ∑ i, r i • monomialClass U (e i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomialClass, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem norm_le_norm_sum_mul_coordMonomialAffine {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ))
    (hli : LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (fun i => monomialClass U (e i))) (c : ι → U.K') :
    ∀ i, ‖(c i : P)‖ ≤ ‖∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ := by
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
  have hev : ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
    have e1 : evalCoeffField U.K' U.x Gp = (∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)) / (m : P) := by
      rw [evalCoeffField_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalCoeffField_monomial]; simp only [c', Subfield.coe_div]; ring
    rw [e1, norm_div, div_lt_one hm]
    exact hi₀.trans_le (hi₁ i₀)
  have hI : (∑ i, MvPolynomial.monomial (e i) (residue (c' i))) ∈ U.I := (U.I_eq _).2 ⟨Gp, red_sum_monomial U e c' hc', hev⟩
  have h0 : ∑ i, residue (c' i) • monomialClass U (e i) = 0 := by
    rw [← mkQ_sum_monomial, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hI
  have := Fintype.linearIndependent_iff.1 hli _ h0 i₁
  have h1 : c' i₁ = 1 := div_self hm0
  rw [h1, residue_one] at this
  exact one_ne_zero this

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
