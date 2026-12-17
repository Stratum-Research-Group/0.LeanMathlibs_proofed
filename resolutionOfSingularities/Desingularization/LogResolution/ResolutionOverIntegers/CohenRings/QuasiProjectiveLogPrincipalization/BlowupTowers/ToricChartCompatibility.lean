import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BasisDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiAndToroidalCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToricChart
universe u

namespace ToricChart
variable {r s' k c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {q : Fin s' → Fin r → ℤ} {w : Fin k → Fin r → ℤ}

def appendZeroExponents (a : Fin s' → ℕ) (k c : ℕ) : Fin (s' + k + c) → ℕ := Fin.append (Fin.append a 0) 0

theorem appendZeroExponents_castAdd_castAdd (a : Fin s' → ℕ) (l : Fin s') : appendZeroExponents a k c (Fin.castAdd c (Fin.castAdd k l)) = a l := by
  unfold appendZeroExponents; rw [Fin.append_left, Fin.append_left]

theorem appendZeroExponents_castAdd_natAdd (a : Fin s' → ℕ) (l : Fin k) : appendZeroExponents a k c (Fin.castAdd c (Fin.natAdd s' l)) = 0 := by
  unfold appendZeroExponents; rw [Fin.append_left, Fin.append_right]; rfl

theorem appendZeroExponents_natAdd (a : Fin s' → ℕ) (l : Fin c) : appendZeroExponents a k c (Fin.natAdd (s' + k) l) = 0 := by
  unfold appendZeroExponents; rw [Fin.append_right]; rfl

theorem prod_pow_appendZeroExponents_mul_eq (h : IsBasisDecomposition Q q w) {M : Type*} [CommMonoid M] (ν : Multiplicative Q →* M) (y : Fin c → M) (a : Fin s' → ℕ)
    (v : Fin k → ℤ) (α : Q) (hα : (α : Fin r → ℤ) = ∑ l, (a l : ℤ) • q l + ∑ m, v m • w m) :
    (∏ i, h.generatorFamily ν y i ^ appendZeroExponents a k c i) * ν (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem v⟩) = ν (Multiplicative.ofAdd α) := by
  have e : α = ∑ l, a l • (⟨q l, h.q_mem l⟩ : Q) + ⟨_, h.sum_smul_w_mem v⟩ := Subtype.ext (by
    rw [hα]; simp)
  rw [e, ofAdd_add, map_mul, ofAdd_sum, map_prod, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [appendZeroExponents_castAdd_castAdd, appendZeroExponents_castAdd_natAdd, appendZeroExponents_natAdd, pow_zero, Finset.prod_const_one, mul_one, ofAdd_nsmul, map_pow]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold IsBasisDecomposition.generatorFamily
  rw [Fin.append_left, Fin.append_left]

theorem map_ofAdd_sum_mul_map_ofAdd_neg_eq_one (h : IsBasisDecomposition Q q w) {M : Type*} [CommMonoid M] (ν : Multiplicative Q →* M) (v : Fin k → ℤ) :
    ν (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem v⟩) * ν (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem (-v)⟩) = 1 := by
  rw [← map_mul, ← ofAdd_add, ← ν.map_one]
  congr 2
  exact Subtype.ext (by simp [← Finset.sum_add_distrib])

noncomputable def unitMonomialHom {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (A : Subalgebra Λ K) (e : Fin r → Kˣ)
    (hm : ∀ z ∈ Q, unitMonomial e z ∈ A) : Multiplicative Q →* A where
  toFun z := ⟨unitMonomial e z.toAdd.1, hm _ z.toAdd.2⟩
  map_one' := Subtype.ext (by simp [unitMonomial])
  map_mul' a b := Subtype.ext (by
    show unitMonomial e (a.toAdd.1 + b.toAdd.1) = unitMonomial e a.toAdd.1 * unitMonomial e b.toAdd.1
    simp [unitMonomial, zpow_add, Finset.prod_mul_distrib])
end ToricChart

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem chartCompatibility : ZariskiChartOfFreeToroidalChart Λ p κ red s t φ := by
  intro _ K _ _ _ A r Q eu α T s' k q w a v hA hu hQ hα ha hs d₀ hd hd0 π U hU
  classical
  have h : IsBasisDecomposition Q q w := ⟨hu, hQ⟩
  let tS := h.generatorFamily T.T.χ T.T.y
  let W := T.T.χ (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem v⟩)
  let W' := T.T.χ (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem (-v)⟩)
  have hWW : W * W' = 1 := map_ofAdd_sum_mul_map_ofAdd_neg_eq_one h _ v
  have hx : (∏ i, tS i ^ appendZeroExponents a k T.c i) * W = T.T.interiorCharacter := prod_pow_appendZeroExponents_mul_eq h _ _ a v T.T.α (T.hα.trans hα)
  have hτ : ∀ i, MvPolynomial.eval₂Hom (Int.castRingHom T.S) tS (MvPolynomial.X i) = tS i := fun i => by simp
  have hsp : Ideal.span {∏ i, tS i ^ appendZeroExponents a k T.c i} = Ideal.span {T.T.interiorCharacter} := by
    rw [← hx, Ideal.span_singleton_mul_right_unit (IsUnit.of_mul_eq_one _ hWW)]
  let C : StrictLogChart p (s' + k + T.c) T.S :=
    { xs := Finset.univ.filter fun i => appendZeroExponents a k T.c i ≠ 0
      xs_ne := ⟨Fin.castAdd _ (Fin.castAdd _ ⟨0, hs⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [appendZeroExponents_castAdd_castAdd]; exact Nat.one_le_iff_ne_zero.1 (ha _)⟩⟩
      τ := MvPolynomial.eval₂Hom (Int.castRingHom T.S) tS
      fpair := by simp only [hτ]; exact isPBasisPair_generatorFamily h T.T.toToricFPair
      noeth := T.T.noeth
      α := appendZeroExponents a k T.c
      α_pos := fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
      α_zero := fun i hi => by simpa using hi
      g := W * T.T.g
      complete := by
        simp only [hτ]
        rw [Ideal.span_insert, hsp, ← Ideal.span_insert]
        exact T.T.isAdicComplete_span_p_interiorCharacter }
  have hCt : ∀ i, C.coord i = tS i := hτ
  have hCx : C.monomial * W = T.T.interiorCharacter := by
    rw [← hx]; congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hCt]
  have hCx' : C.monomial = T.T.interiorCharacter * W' := by rw [← hCx, mul_assoc, hWW, mul_one]
  have hFF : Ideal.span {T.T.definingElement} = Ideal.span {C.definingEquation p} := by
    unfold ToricChart.definingElement StrictLogChart.definingEquation
    rw [← hCx, mul_assoc]
  let ψ := Ideal.quotEquivOfEq hFF
  have hψ : ∀ z : T.S, ψ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := fun z => Ideal.quotEquivOfEq_mk hFF z
  let ν := unitMonomialHom A eu T.emem
  let xA : Fin (s' + k + T.c) → A := h.generatorFamily ν fun j => ⟨T.y j, T.ymem j⟩
  let X : A := ∏ i, xA i ^ appendZeroExponents a k T.c i
  have hX : X * ν (Multiplicative.ofAdd ⟨_, h.sum_smul_w_mem v⟩) = ⟨unitMonomial eu α, T.emem α T.αint.1⟩ :=
    prod_pow_appendZeroExponents_mul_eq h ν _ a v ⟨α, T.αint.1⟩ hα
  have hXu := map_ofAdd_sum_mul_map_ofAdd_neg_eq_one h ν v
  have hI : Ideal.span {(⟨unitMonomial eu α, T.emem α T.αint.1⟩ : A)} = Ideal.span {X} := by
    rw [← hX, Ideal.span_singleton_mul_right_unit (IsUnit.of_mul_eq_one _ hXu)]
  have hι : ∀ i, ψ (T.O.ι (xA i)) = Ideal.Quotient.mk _ (C.coord i) := fun i => by
    rw [hCt, ← hψ]
    congr 1
    induction i using triple_addCases with
    | hl l =>
      simp only [xA, tS, IsBasisDecomposition.generatorFamily, Fin.append_left]; exact T.echi _
    | hm m =>
      simp only [xA, tS, IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right]; exact T.echi _
    | hj j =>
      simp only [xA, tS, IsBasisDecomposition.generatorFamily, Fin.append_right]; exact T.ey _
  let E : ChartOfAffine C A (Ideal.span {X}) :=
    { ι := ψ.toRingHom.comp T.O.ι
      hπ := by
        rw [Ideal.map_span, Set.image_singleton]
        congr 2
        show ψ (T.O.ι X) = _
        rw [map_prod, map_prod, StrictLogChart.monomial, map_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, map_pow, hι]
      modπ := fun n => by
        rw [← hI]
        refine ⟨fun z => ?_, fun x ⟨z, hz⟩ => (T.O.modπ n).2 x ⟨W' ^ n * z, ψ.injective ?_⟩⟩
        · obtain ⟨x, y, hxy⟩ := (T.O.modπ n).1 z
          refine ⟨x, W ^ n * y, ?_⟩
          have := congrArg ψ hxy
          rw [map_sub, hψ, hψ, ← hCx, mul_pow, mul_assoc] at this
          exact this
        · rw [hψ, ← mul_assoc, ← mul_pow, ← hCx']
          exact hz }
  letI : Algebra A (adjoinInv A d₀) := adjoinInvAlgebra A d₀
  haveI : IsLocalization.Away (⟨d₀, hd⟩ : A) (adjoinInv A d₀) := isLocalization_away_adjoinInv hd hd0
  obtain ⟨S1, _, C1, E1, θ1, hxs, hα1, ht1, hE1⟩ :=
    LogLiftAtBoundaryPoint.exists_chartOfAffine_away_ringHom (Fact.out : p.Prime) adicCompletionNoetherian C E (⟨d₀, hd⟩ : A) (adjoinInv A d₀)
  let yA : Fin (s' + k + T.c) → adjoinInv A d₀ := fun i => algebraMap A (adjoinInv A d₀) (xA i)
  have hXy : algebraMap A (adjoinInv A d₀) X = ∏ i, yA i ^ C1.α i := by
    rw [hα1, map_prod]; simp only [map_pow, yA]; rfl
  have hXK : ((∏ i, yA i ^ C1.α i : adjoinInv A d₀) : K) = (X : K) := by rw [← hXy]; rfl
  have hXe : (X : K) * unitMonomial eu (∑ m, v m • w m) = unitMonomial eu α := congrArg Subtype.val hX
  have hXe' : unitMonomial eu (∑ m, v m • w m) * unitMonomial eu (∑ m, (-v) m • w m) = 1 := congrArg Subtype.val hXu
  have hle : ∀ R ∈ spec (adjoinInv A d₀), A ≤ R := fun R ⟨P, _, hR⟩ x hx =>
    hR ▸ le_localizationAt _ P (Algebra.subset_adjoin (Or.inl hx))
  let E2 : ChartOfAffine C1 (adjoinInv A d₀) (Ideal.span {∏ i, yA i ^ C1.α i}) :=
    { ι := E1.ι, hπ := hXy ▸ E1.hπ, modπ := hXy ▸ E1.modπ }
  refine ⟨⟨_, S1, C1, adjoinInv A d₀, (isNormalAffineChart_adjoinInv_and_spec_eq hA hd hd0).1, fun R hR => (hU R hR).1, yA, E2, fun i => ?_, fun R hR => ?_⟩,
    rfl, fun i => ?_, ?_⟩
  · rw [ht1]; exact hE1 _ _ (hι i).symm
  · rw [(hU R hR).2, hXK]
    have h1 : unitMonomial eu (∑ m, v m • w m) ∈ R := hle R hR (T.emem _ (h.sum_smul_w_mem v))
    have h2 : unitMonomial eu (∑ m, (-v) m • w m) ∈ R := hle R hR (T.emem _ (h.sum_smul_w_mem (-v)))
    unfold spanIn
    congr 1
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    · exact ⟨⟨_, h1⟩, by rw [← hXe, mul_comm]; rfl⟩
    · refine ⟨⟨_, h2⟩, ?_⟩
      show unitMonomial eu _ * unitMonomial eu α = _
      rw [← hXe, mul_comm, mul_assoc, hXe', mul_one]
  · show ((∃ l', (xA i : K) = _) ∨ (∃ m, (xA i : K) = _) ∨ (i ∉ C1.xs ∧ ∃ j, (xA i : K) = _))
    rw [hxs]
    induction i using triple_addCases with
    | hl l => exact Or.inl ⟨l, by simp only [xA, IsBasisDecomposition.generatorFamily, Fin.append_left]; rfl⟩
    | hm m => exact Or.inr (Or.inl ⟨m, by simp only [xA, IsBasisDecomposition.generatorFamily, Fin.append_left, Fin.append_right]; rfl⟩)
    | hj j => exact Or.inr (Or.inr ⟨fun hi => (Finset.mem_filter.1 hi).2 (appendZeroExponents_natAdd a j), j, by simp only [xA, IsBasisDecomposition.generatorFamily, Fin.append_right]⟩)
  · exact (congrArg (· * unitMonomial eu (∑ m, v m • w m)) hXK).trans hXe

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
