import Desingularization.LogResolution.PurelyInseparableApproximation.ExpansionMapIsometry
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m} {E : BigIsometricExtension k P}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

theorem isAlgebraic_frameReductionAdjoin (hR : ResIsMultiplicativeIsometric T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (hL : T.IsLarge h) :
    ∀ x : ResidueMvPolynomial m E.Q, IsAlgebraic (frameReductionAdjoin (ex := expansionMapQ T E)
      (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)) x := by
  classical
  set A0' := frameReductionAdjoin (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)
  obtain ⟨-, y, hy, hG⟩ := hL
  have hfr : ∀ l, ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y l = ∑ b, e b • T.hullRestriction h A b :=
    fun l => exists_integral_coeffs_eq_sum_hullRestriction h A hR hOrthonormalFlag (hy l).1 (hy l).2
  choose e he hye using hfr
  have hyI : ∀ l, y l ∈ integralRestrictedSeries (Fin m) P := by
    intro l
    refine mem_integralRestrictedSeries_iff.2 ⟨(hy l).2, ?_⟩
    rw [hye l]; exact isRestricted_sum _ _ fun b _ => isRestricted_smul _ (isRestricted_hullRestriction h A b)
  set yb : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun l => reduction (y l)
  have hind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) yb := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hq0
    obtain ⟨q'', rfl⟩ := exists_map_residue_eq q
    obtain ⟨hI, hrd⟩ := aeval_mem_integralRestrictedSeries_and_reduction_eq y hyI q''
    rw [hq] at hrd
    have hlt := (reduction_eq_zero_iff hI).1 hrd
    obtain ⟨I, hI0⟩ := MvPolynomial.ne_zero_iff.1 hq0
    rw [MvPolynomial.coeff_map] at hI0
    have h1 : ‖(MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype q'').coeff I‖ = 1 := by
      rw [MvPolynomial.coeff_map]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hI0
    have := hG (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype q'') I
    rw [h1] at this
    exact absurd (this.trans_lt hlt) (lt_irrefl 1)
  have hbasis : IsTranscendenceBasis (Desingularization.NonarchimedeanAnalysis.NormResidueField P) yb := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  haveI halgP := hbasis.isAlgebraic
  set ι := residueFieldMap (E.i : P →+* E.Q) E.iso
  set Mp : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) →+* MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := MvPolynomial.map ι
  have hMp : Function.Injective Mp := MvPolynomial.map_injective _ ι.injective
  have hmemy : ∀ l, Mp (yb l) ∈ A0' := by
    intro l
    rw [show Mp (yb l) = reduction (map (E.i : P →+* E.Q) (y l)) from (reduction_map _ E.iso (hyI l).2).symm,
      hye l, map_sum]
    have hterm : ∀ b, map (E.i : P →+* E.Q) (e l b • T.hullRestriction h A b) =
        E.i (e l b) • frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
          (A.map E.i) b := by
      intro b; rw [frameSeries_expansionMapQ_eq_map, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
    simp only [hterm]
    have hxI : ∀ b, frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
        (A.map E.i) b ∈ integralRestrictedSeries (Fin m) E.Q := fun b => by
      rw [frameSeries_expansionMapQ_eq_map]; exact map_mem_integralRestrictedSeries _ E.iso (hullRestriction_mem_integralRestrictedSeries h A hR hOrthonormalFlag b)
    have hn : ∀ b, ‖E.i (e l b)‖ ≤ 1 := fun b => by rw [E.iso]; exact (he l b).2
    rw [reduction_sum _ _ fun b _ => smul_mem_integralRestrictedSeries (hn b) (hxI b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hn b) (hxI b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  have hmem : ∀ q ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb), Mp q ∈ A0' := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmemy l
    | algebraMap c =>
      rw [MvPolynomial.algebraMap_eq]
      show MvPolynomial.map ι (MvPolynomial.C c) ∈ A0'
      rw [MvPolynomial.map_C]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let ψ : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb) →+* A0' :=
    (Mp.comp (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb)).val.toRingHom).codRestrict A0'
      fun q => hmem q q.2
  have hψ : Function.Injective ψ := by
    intro a b hab
    have : Mp a = Mp b := congrArg Subtype.val hab
    exact Subtype.ext (hMp this)
  have hX : ∀ l, IsAlgebraic A0' (MvPolynomial.X l : ResidueMvPolynomial m E.Q) := by
    intro l
    obtain ⟨q, hq0, hq⟩ := halgP.isAlgebraic (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    refine ⟨q.map ψ, fun h0 => hq0 ?_, ?_⟩
    · exact Polynomial.map_injective ψ hψ (by rw [h0, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap A0' (ResidueMvPolynomial m E.Q)).comp ψ =
          Mp.comp (algebraMap (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range yb)) (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))) :=
        RingHom.ext fun q' => rfl
      rw [hc]
      have : (MvPolynomial.X l : ResidueMvPolynomial m E.Q) = Mp (MvPolynomial.X l) := (MvPolynomial.map_X ι l).symm
      rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, map_zero]
  intro x
  rw [← Subalgebra.mem_algebraicClosure A0' (ResidueMvPolynomial m E.Q)]
  induction x using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a, A0'.algebraMap_mem a⟩ : A0')
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p l hp =>
    exact Subalgebra.mul_mem _ hp ((Subalgebra.mem_algebraicClosure A0' (ResidueMvPolynomial m E.Q)).2 (hX l))

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
