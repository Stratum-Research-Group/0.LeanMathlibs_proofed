import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.RangeCoercion
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplitting
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.UnramifiedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacterSupplement
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.ToricPolynomialEvaluation
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f) (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc)
variable {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) (Q₀ : AddSubmonoid (Fin r₀ → ℤ))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.chartMonoidHom (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) : Multiplicative Q₀ →* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) where
  toFun q := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm (((Multiplicative.toAdd q : Q₀) : Fin r₀ → ℤ), 0)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_comapBase H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_symm_fst_mem_torificChartMonoid H g ψ Q₀ hmem (Multiplicative.toAdd q).2)⟩
  map_one' := Subtype.ext (by simp; rw [Prod.mk_zero_zero, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_zero])
  map_mul' a b := by
    apply Subtype.ext
    simp only [toAdd_mul, AddSubmonoid.coe_add, MulMemClass.coe_mul]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_add, ← map_add, Prod.mk_add_mk, add_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q₀ f₀ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) :=
  MvPolynomial.eval₂Hom (AddMonoidAlgebra.lift k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)) Q₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.chartMonoidHom H g ψ Q₀ hmem)).toRingHom
    (fun j => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams H ψ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_comapBase H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_symm_single_mem_torificChartMonoid H g ψ Q₀ hmem j)⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricConst (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) (a : k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q₀ f₀ a) = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)) a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst
  rw [MvPolynomial.eval₂Hom_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, ofAdd_zero, map_one,
    Algebra.smul_def, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricMonomial (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) (q : Q₀) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q₀ f₀ q) : K') = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm ((q : Fin r₀ → ℤ), 0)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial
  rw [MvPolynomial.eval₂Hom_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_X (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) (j : Fin f₀) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem (MvPolynomial.X j) : K') = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams H ψ j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval
  rw [MvPolynomial.eval₂Hom_X']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_range_toricPolynomialEval (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) {x : H.wt.ker} (hx : (x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coeRange (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem) := by
  obtain ⟨h1, h2⟩ := (hmem x).1 hx
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q₀ f₀ ⟨_, h1⟩ * ∏ j, MvPolynomial.X j ^ ((ψ x).2 j).toNat, ?_⟩
  rw [map_mul, map_prod, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricMonomial H g ψ Q₀ hmem,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_eq_mul_split H ψ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_symm_zero_fst H ψ _ h2]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, SubmonoidClass.coe_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_X H g ψ Q₀ hmem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_toricPolynomialEval_eq_algebraMap (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) (a : k) :
    ∃ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem t = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)) a :=
  ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricConst H g ψ Q₀ hmem a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_toricPolynomialEval_eq_of_mem_adjoin (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀) : ∀ x ∈ Algebra.adjoin k
    (H.χ '' {a | a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc ∧ H.wt a = 0}),
    ∃ t, algebraMap K' K'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem t : K') = x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ⟨ha, hwa⟩, rfl⟩ := hx
    let a0 : H.wt.ker := ⟨a, hwa⟩
    obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_range_toricPolynomialEval H g ψ Q₀ hmem (x := a0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_toricChartMonoid_of_mem_extendedMonoid H ha)
    exact ⟨t, by rw [ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.algebraMap_weightZeroCharacter]⟩
  | algebraMap c =>
    obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_toricPolynomialEval_eq_algebraMap H g ψ Q₀ hmem c
    refine ⟨t, ?_⟩
    rw [ht]
    show algebraMap K' K'' (algebraMap k K' c) = _
    rw [← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx; obtain ⟨t', ht'⟩ := hy
    exact ⟨t + t', by rw [RingHom.map_add, Subalgebra.coe_add, RingHom.map_add, ht, ht']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx; obtain ⟨t', ht'⟩ := hy
    exact ⟨t * t', by rw [map_mul, Subalgebra.coe_mul, map_mul, ht, ht']⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isUnramifiedAt_toricPolynomialEval (hT : Transcendental K' T) (hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T E) (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀)
    (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g))) [P.IsPrime] :
    @Algebra.IsUnramifiedAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q₀ f₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)) _ _
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem).toAlgebra P _ := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem).toAlgebra
  obtain ⟨h, hU⟩ := H.formallyUnramified_weightZero
  let eqv := Subalgebra.equivMapOfInjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') E) (IsScalarTower.toAlgHom k K' K'')
    (algebraMap K' K'').injective
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) :=
    ((Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_le_comapBase_blowupChart H g hinv)).comp eqv.symm.toAlgHom).toRingHom
  have hφ : ∀ e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E, algebraMap K' K'' (φ e : K') = e := by
    intro e
    have h1 : ((eqv (eqv.symm e) : _) : K'') = IsScalarTower.toAlgHom k K' K'' (eqv.symm e : K') :=
      Subalgebra.coe_equivMapOfInjective_apply _ _ _ _
    have h2 : ((eqv (eqv.symm e) : _) : K'') = (e : K'') := congrArg Subtype.val (eqv.apply_symm_apply e)
    exact h1.symm.trans h2
  have hφr : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') E, x ∈ Set.range (fun e => (φ e : K')) := by
    intro x hx
    refine ⟨⟨algebraMap K' K'' x, ⟨x, hx, rfl⟩⟩, ?_⟩
    apply (algebraMap K' K'').injective
    rw [hφ]
  haveI : Algebra.FormallyUnramified (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q₀ f₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.formallyUnramified_of_le_adjoin_range _ (Subalgebra.inclusion h).toRingHom hU φ
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H '' {x | (x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g}) ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem) ?_
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_toricPolynomialEval_eq_algebraMap H g ψ Q₀ hmem) ?_
    · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_blowupChart_le_adjoin H g hT).trans (Algebra.adjoin_mono ?_)
      rintro x (hx | hx)
      · exact Or.inl (hφr x hx)
      · exact Or.inr hx
    · rintro _ ⟨x, hx, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_range_toricPolynomialEval H g ψ Q₀ hmem hx
    · intro b
      obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_toricPolynomialEval_eq_of_mem_adjoin H g ψ Q₀ hmem _ b.2
      refine ⟨t, (algebraMap K' K'').injective ?_⟩
      rw [ht, hφ]; rfl
  infer_instance

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.ToricPolynomialEvaluation
