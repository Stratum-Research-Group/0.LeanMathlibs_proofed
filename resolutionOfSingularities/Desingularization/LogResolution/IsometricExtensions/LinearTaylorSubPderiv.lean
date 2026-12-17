import Desingularization.LogResolution.IsometricExtensions.CoeffClose
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma mem_boundedSubalgebra_of_hasBoundedCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f ∈ G.O := (G.O_eq f).2 hf
lemma hasBoundedCoeffs_of_mem_boundedSubalgebra (g : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 g.2

lemma formalPartialDeriv_X (b m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if b = m then 1 else 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]; split_ifs <;> simp_all

noncomputable def linearTaylorSubPderiv (b : Fin j) : G.O →+ G.E where
  toFun g := coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩
  map_zero' := by
    have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((0 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G 0) b)⟩ : G.O) = 0 :=
      Subtype.ext (by ext I; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv])
    rw [this]; simp
  map_add' g h := by
    have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((g + h : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (g + h)) b)⟩ : G.O) =
        ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ + ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b h, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G h) b)⟩ :=
      Subtype.ext (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add])
    simp only [this, map_add]; ring

lemma linearTaylorSubPderiv_apply (b : Fin j) (g : G.O) : linearTaylorSubPderiv G b g = coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ := rfl

lemma linearTaylorSubPderiv_mul (b : Fin j) (g h : G.O) : linearTaylorSubPderiv G b (g * h) = G.ψ g * linearTaylorSubPderiv G b h + G.ψ h * linearTaylorSubPderiv G b g := by
  classical
  rw [linearTaylorSubPderiv_apply, linearTaylorSubPderiv_apply, linearTaylorSubPderiv_apply, map_mul, map_mul, coeff_single_one_mul, G.constantCoeff_taylor, G.constantCoeff_taylor]
  have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((g * h : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (g * h)) b)⟩ : G.O) =
      g * ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b h, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G h) b)⟩ + h * ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) b)⟩ :=
    Subtype.ext (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul])
  rw [this, map_add, map_mul, map_mul]; ring

lemma linearTaylorSubPderiv_one (b : Fin j) : linearTaylorSubPderiv G b 1 = 0 := by
  have h := linearTaylorSubPderiv_mul G b 1 1
  simp only [mul_one, one_mul, map_one] at h
  linear_combination -1 * h

lemma linearTaylorSubPderiv_pow_succ (b : Fin j) (g : G.O) (n : ℕ) :
    linearTaylorSubPderiv G b (g ^ (n + 1)) = ((n : G.E) + 1) * G.ψ g ^ n * linearTaylorSubPderiv G b g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, linearTaylorSubPderiv_mul, ih, map_pow]; push_cast; ring

lemma linearTaylorSubPderiv_pow_of_eq_zero (b : Fin j) {g : G.O} (hg : linearTaylorSubPderiv G b g = 0) (n : ℕ) : linearTaylorSubPderiv G b (g ^ n) = 0 := by
  cases n with
  | zero => rw [pow_zero]; exact linearTaylorSubPderiv_one G b
  | succ n => rw [linearTaylorSubPderiv_pow_succ, hg, mul_zero]

lemma linearTaylorSubPderiv_pow_char [hp : Fact p.Prime] [CharP P p] (b : Fin j) (g : G.O) : linearTaylorSubPderiv G b (g ^ p) = 0 := by
  have := charP_field G
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : g ^ p = g ^ (n + 1) := congrArg (fun k => g ^ k) hn
  rw [e, linearTaylorSubPderiv_pow_succ]
  have h0 : ((n : G.E) + 1) = 0 := by
    have h := CharP.cast_eq_zero G.E p
    have e2 : ((p : ℕ) : G.E) = ((n + 1 : ℕ) : G.E) := congrArg (fun k : ℕ => (k : G.E)) hn
    rw [e2] at h; push_cast at h; exact h
  rw [h0, zero_mul, zero_mul]

lemma linearTaylorSubPderiv_coordinate (b m : Fin j) : linearTaylorSubPderiv G b (G.u m) = 0 := by
  classical
  rw [linearTaylorSubPderiv_apply, G.taylor_coordinate, map_add, coeff_C, if_neg (by simp [Finsupp.single_eq_zero]), zero_add, coeff_X]
  have : (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b ((G.u m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_mem_boundedSubalgebra G (G.u m)) b)⟩ : G.O) =
      if b = m then 1 else 0 := by
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (G.u m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [G.u_eq, formalPartialDeriv_X]; split_ifs <;> simp
  rw [this]
  by_cases h : b = m
  · subst h; simp
  · rw [if_neg h, if_neg (by rw [Finsupp.single_left_inj one_ne_zero]; exact h)]; simp

theorem coeff_single_one_taylor_toGaussField [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (b : Fin j) : coeff (Finsupp.single b 1) (G.taylor (toGaussField G f hf)) = toGaussField G (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hf b) := by
  classical
  obtain ⟨a, ha, hdec⟩ := exists_eq_sum_monomialX_mul_pow (p := p) hf
  let g : G.O := ⟨f, mem_boundedSubalgebra_of_hasBoundedCoeffs G hf⟩
  let xo : (Fin j → Fin p) → G.O := fun I => ∏ m, G.u m ^ (I m : ℕ)
  let ao : (Fin j → Fin p) → G.O := fun I => ⟨a I, mem_boundedSubalgebra_of_hasBoundedCoeffs G (ha I).1⟩
  have hg : g = ∑ I, xo I * ao I ^ p := by
    apply Subtype.ext
    simp only [g, xo, ao, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finsetProd, G.u_eq]
    rw [hdec]; rfl
  have hxo : ∀ I, linearTaylorSubPderiv G b (xo I) = 0 := by
    intro I
    simp only [xo]
    induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact linearTaylorSubPderiv_one G b
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, linearTaylorSubPderiv_mul, ih, linearTaylorSubPderiv_pow_of_eq_zero G b (linearTaylorSubPderiv_coordinate G b m)]; ring
  have hD : linearTaylorSubPderiv G b g = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [linearTaylorSubPderiv_mul, hxo, linearTaylorSubPderiv_pow_char]; ring
  have := hD; rw [linearTaylorSubPderiv_apply] at this
  exact sub_eq_zero.1 this

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity
