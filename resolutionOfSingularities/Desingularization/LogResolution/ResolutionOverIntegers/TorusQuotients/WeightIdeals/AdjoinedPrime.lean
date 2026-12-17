import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart MvPolynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v) (p₀ : Ideal A)

noncomputable def constantCoeffModPrime : polynomialChart A v →+* A ⧸ p₀ :=
  (Ideal.Quotient.mk p₀).comp (constantCoeff.comp (mvPolynomialEquivPolynomialChart A hind).symm.toRingHom)

noncomputable def adjoinPrime : Ideal (polynomialChart A v) := RingHom.ker (constantCoeffModPrime A hind p₀)

theorem adjoinPrime_isPrime [hp : p₀.IsPrime] : (adjoinPrime A hind p₀).IsPrime := by
  letI : Nontrivial (A ⧸ p₀) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  exact RingHom.ker_isPrime (constantCoeffModPrime A hind p₀)

theorem mem_adjoinPrime_algebraMap_iff (a : A) : (⟨algebraMap K K' (a : K), algebraMap_mem_polynomialChart A v a⟩ : polynomialChart A v) ∈ adjoinPrime A hind p₀ ↔ a ∈ p₀ := by
  simp only [adjoinPrime, constantCoeffModPrime, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    mvPolynomialEquivPolynomialChart_symm_C, constantCoeff_C, Ideal.Quotient.eq_zero_iff_mem]

theorem exists_eq_algebraMap_of_mem_piece_of_notMem_adjoinPrime [FaithfulSMul k K'] (hG : GradingProperties k) (G : TorusGrading k K' l) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (x : polynomialChart A v) {d : Fin l → ℤ} (hx : (x : K') ∈ G.pc d)
    (hq : x ∉ adjoinPrime A hind p₀) : ∃ a : A, (x : K') = algebraMap K K' (a : K) ∧ a ∉ p₀ := by
  set P := (mvPolynomialEquivPolynomialChart A hind).symm x with hP
  have hq' : (Ideal.Quotient.mk p₀) (constantCoeff P) ≠ 0 := hq
  by_cases hd : d = 0
  · subst hd
    set a := coeff 0 P with ha
    have hPC : P = C a := by
      refine MvPolynomial.ext _ _ (fun s => ?_)
      rw [coeff_C]
      split_ifs with h
      · rw [← h]
      · apply coeff_symm_eq_zero_of_mem_piece A hind hG G hK hv x hx s
        intro h'
        apply h; ext j; have := congrFun h' j; simp only [Pi.zero_apply] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]; exact_mod_cast this.symm
    refine ⟨a, ?_, ?_⟩
    · have e : x = mvPolynomialEquivPolynomialChart A hind P := by rw [hP, RingEquiv.apply_symm_apply]
      rw [e, mvPolynomialEquivPolynomialChart_apply, hPC, eval₂_C]; rfl
    · intro hm; apply hq'; rw [Ideal.Quotient.eq_zero_iff_mem]; exact hm
  · exfalso; apply hq'
    have h0 := coeff_symm_eq_zero_of_mem_piece A hind hG G hK hv x hx 0 (by intro h; apply hd; rw [← h]; funext j; simp)
    have hcc : constantCoeff P = coeff 0 P := rfl
    rw [hcc, h0, map_zero]

variable [FaithfulSMul k K] [FaithfulSMul k K']

theorem le_localizationAt {L : Type u} [Field L] [Algebra k L] (B : Subalgebra k L) (q : Ideal B) : B ≤ localizationAt B q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isUnitIn_localizationAt_adjoinPrime_iff [p₀.IsPrime] (b : polynomialChart A v) :
    IsUnitIn (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀)) (b : K') ↔ b ∉ adjoinPrime A hind p₀ :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.isUnitIn_localizationAt_iff (adjoinPrime_isPrime A hind p₀) b

theorem localizationAt_adjoinPrime_mem_spec [p₀.IsPrime] : localizationAt (polynomialChart A v) (adjoinPrime A hind p₀) ∈ spec (polynomialChart A v) := ⟨_, adjoinPrime_isPrime A hind p₀, rfl⟩

theorem isUnitIn_localizationAt_adjoinPrime_algebraMap_iff [p₀.IsPrime] (a : A) :
    IsUnitIn (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀)) (algebraMap K K' (a : K)) ↔ a ∉ p₀ := by
  rw [← mem_adjoinPrime_algebraMap_iff A hind p₀ a]
  exact isUnitIn_localizationAt_adjoinPrime_iff A hind p₀ ⟨_, algebraMap_mem_polynomialChart A v a⟩

theorem comapBase_localizationAt_adjoinPrime_dominates [p₀.IsPrime] : Dominates (comapBase (K := K) (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀))) (localizationAt A p₀) := by
  have hU : ∀ b : A, b ∉ p₀ → IsUnitIn (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀)) (algebraMap K K' (b : K)) :=
    fun b hb => (isUnitIn_localizationAt_adjoinPrime_algebraMap_iff A hind p₀ b).2 hb
  have hmem : ∀ a : A, algebraMap K K' (a : K) ∈ localizationAt (polynomialChart A v) (adjoinPrime A hind p₀) :=
    fun a => le_localizationAt _ _ (algebraMap_mem_polynomialChart A v a)
  have hle : localizationAt A p₀ ≤ comapBase (K := K) (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀)) := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff inferInstance).1 hf
    apply (CubeBlowupPolynomialChart.mem_comap_algebraMap_iff (K := K)).2
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hmem a) (hU b hb).2.2
  refine ⟨hle, fun f ⟨hf, hnu⟩ => ⟨hle hf, fun hU' => hnu ?_⟩⟩
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff inferInstance).1 hf
  have ha : a ∉ p₀ := by
    rw [← isUnitIn_localizationAt_adjoinPrime_algebraMap_iff A hind p₀ a]
    have e : algebraMap K K' (a : K) = algebraMap K K' ((a : K) / b) * algebraMap K K' (b : K) := by
      rw [← map_mul, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb)]
    have hU2 : IsUnitIn (localizationAt (polynomialChart A v) (adjoinPrime A hind p₀)) (algebraMap K K' ((a : K) / b)) :=
      ⟨hU'.1, (map_ne_zero _).2 hU'.2.1, by rw [← map_inv₀]; exact hU'.2.2⟩
    rw [e]
    exact ⟨mul_mem hU2.1 (hU b hb).1, mul_ne_zero hU2.2.1 (hU b hb).2.1, by
      rw [mul_inv]; exact mul_mem hU2.2.2 (hU b hb).2.2⟩
  exact ⟨hf, div_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.coe_ne_zero_of_not_mem ha) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb), by
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem (le_localizationAt _ _ b.2) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
