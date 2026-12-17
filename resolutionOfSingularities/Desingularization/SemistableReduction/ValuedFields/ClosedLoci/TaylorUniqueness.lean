import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DerivationMapDecomposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [CharP P p]
  [PerfectRing P p]

lemma pderiv_decomposition (N : ℕ) (f : GlobalFrames.series j P) (i : Fin j) :
    pairing i f = MvPolynomial.aeval (fun l => (X l : GlobalFrames.series j P))
      (MvPolynomial.pderiv i (decompositionMap p (N + 1) f)) := by
  classical
  haveI := charP_mvPowerSeries (σ := Fin j) (R := P) p
  conv_lhs => rw [← (decomposition_eq_quotientDecomposition (p := p) (N + 1) f).2]
  rw [AdditiveCurves.SeriesComposition.pderiv_eq, derivation_aeval]
  have h0 : derivedMap (MvPowerSeries.pderiv (R := P) i).toLinearMap.toAddMonoidHom (decompositionMap p (N + 1) f) = 0 := by
    refine MvPolynomial.ext _ _ fun K => ?_
    rw [coeff_derivationMap, MvPolynomial.coeff_zero_apply]
    obtain ⟨b, hb⟩ := (decomposition_eq_quotientDecomposition (p := p) (N + 1) f).1 K
    rw [hb]
    have hz : MvPowerSeries.pderiv (R := P) i (b ^ p ^ (N + 1)) = 0 := by
      rw [Derivation.leibniz_pow, nsmul_eq_mul,
        (CharP.cast_eq_zero_iff (GlobalFrames.series j P) p _).2 (dvd_pow_self p (Nat.succ_ne_zero N)), zero_mul]
    exact hz
  rw [h0, map_zero, add_zero, Finset.sum_eq_single i]
  · rw [MvPowerSeries.pderiv_X, Pi.single_eq_same, mul_one]
  · intro l _ hl; rw [MvPowerSeries.pderiv_X, Pi.single_eq_of_ne hl, mul_zero]
  · simp

end

theorem taylor_unique {j : ℕ} {P : Type u} [NormedField P] (p : ℕ) [Fact p.Prime] [CharP P p]
    [PerfectRing P p] (β : Fin j → GlobalFrames.series j P) (hJ : constantCoeff (GlobalFrames.jacobian β) ≠ 0)
    (T₁ T₂ : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P)) (h₁ : IsBoundedTaylorSeries β T₁)
    (h₂ : IsBoundedTaylorSeries β T₂) : T₁ = T₂ := by
  haveI := charP_mvPowerSeries (σ := Fin j) (R := P) p
  have hu : IsUnit (constantCoeff (T₁.toRingHom (Matrix.of fun a b => pairing b (β a)).det)) := by
    show IsUnit (constantCoeff (T₁ (GlobalFrames.jacobian β)))
    rw [h₁.1]
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hJ)
  have := exists_unique_lift (p := p) (fun l => (X l : GlobalFrames.series j P)) β (Matrix.of fun a b => pairing b (β a))
    (fun N f => ⟨_, decomposition_eq_quotientDecomposition N f⟩)
    (fun N m => ⟨_, decomposition_eq_quotientDecomposition (N + 1) (β m), fun i => by
      rw [Matrix.of_apply]; exact pderiv_decomposition N (β m) i⟩)
    T₁.toRingHom T₂.toRingHom (fun f => by
      show constantCoeff (T₁ f) = constantCoeff (T₂ f); rw [h₁.1, h₂.1])
    (fun m => by show T₁ (β m) = T₂ (β m); rw [h₁.2, h₂.2]) hu
  exact AlgHom.coe_ringHom_injective this

section
variable {j : ℕ} {P : Type*} [CommRing P]

def curveMap (b : MvPowerSeries (Fin j ⊕ Fin j) P) : MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) :=
  fun K => fun I => coeff (Finsupp.sumElim I K) b

lemma coeff_coeff_curryFinsupp (b : MvPowerSeries (Fin j ⊕ Fin j) P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (curveMap b)) = coeff (Finsupp.sumElim I K) b := rfl

lemma sumElim_eq_zero {I K : Fin j →₀ ℕ} : Finsupp.sumElim I K = 0 ↔ I = 0 ∧ K = 0 := by
  constructor
  · intro h
    constructor
    · ext x; have := congrArg (fun M => M (Sum.inl x)) h; simpa using this
    · ext x; have := congrArg (fun M => M (Sum.inr x)) h; simpa using this
  · rintro ⟨rfl, rfl⟩; simp

lemma coeff_mul_sumElim (a b : MvPowerSeries (Fin j ⊕ Fin j) P) (I K : Fin j →₀ ℕ) :
    coeff (Finsupp.sumElim I K) (a * b) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal I,
      coeff (Finsupp.sumElim y.1 x.1) a * coeff (Finsupp.sumElim y.2 x.2) b := by
  classical
  rw [coeff_mul, ← Finset.sum_product']
  let e := Finsupp.sumFinsuppAddEquivProdFinsupp (α := Fin j) (β := Fin j) (M := ℕ)
  have hl : ∀ M, Finsupp.sumElim (e M).1 (e M).2 = M := fun M => by
    ext (x | x) <;> simp [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
      Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
  refine Finset.sum_nbij' (fun M => (((e M.1).2, (e M.2).2), ((e M.1).1, (e M.2).1)))
    (fun z => (Finsupp.sumElim z.2.1 z.1.1, Finsupp.sumElim z.2.2 z.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hM
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · ext x; have := congrArg (fun M => M (Sum.inr x)) hM
      simpa [e, Finsupp.snd_sumFinsuppAddEquivProdFinsupp] using this
    · ext x; have := congrArg (fun M => M (Sum.inl x)) hM
      simpa [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp] using this
  · intro z hz
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    show Finsupp.sumElim z.2.1 z.1.1 + Finsupp.sumElim z.2.2 z.1.2 = _
    rw [← Finsupp.sumElim_add, hz.1, hz.2]
  · intro M _
    simp only [hl]
  · intro z _
    ext x <;> simp [e, Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
      Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
  · intro M _
    simp only [hl]

noncomputable def curve : MvPowerSeries (Fin j ⊕ Fin j) P →+* MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) where
  toFun := curveMap
  map_one' := by
    classical
    ext K I
    rw [coeff_coeff_curryFinsupp, coeff_one, coeff_one]
    by_cases hK : K = 0
    · subst hK; rw [if_pos rfl, coeff_one]
      by_cases hI : I = 0
      · subst hI; simp
      · rw [if_neg (fun h => hI (sumElim_eq_zero.1 h).1), if_neg hI]
    · rw [if_neg (fun h => hK (sumElim_eq_zero.1 h).2), if_neg hK, map_zero]
  map_mul' a b := by
    ext K I
    rw [coeff_coeff_curryFinsupp, coeff_mul_sumElim, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_mul]; rfl
  map_zero' := by ext K I; simp [coeff_coeff_curryFinsupp]
  map_add' a b := by ext K I; simp [coeff_coeff_curryFinsupp]

lemma coeff_coeff_curry (b : MvPowerSeries (Fin j ⊕ Fin j) P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (curve b)) = coeff (Finsupp.sumElim I K) b := rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood
