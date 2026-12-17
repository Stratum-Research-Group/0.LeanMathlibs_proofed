import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisEquivalences
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinMapCharacters
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts.ToricLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.Localizations Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_exponents_iff {X : ToricChart k K} (T : ToricBasis X) (m : X.weightHom.ker) :
    m ∈ {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} ↔ (basisEquiv T m).1 ∈ (⊤ : AddSubmonoid (Fin T.numExtra → ℤ)) ∧
      ∀ j, 0 ≤ (basisEquiv T m).2 j := by
  simp only [Set.mem_ofPred_eq, AddSubmonoid.mem_top, true_and, ToricBasis.exponentSet,
    ToricBasis.coordShifted, ToricBasis.unitShifted]
  constructor
  · rintro ⟨-, hc, hu⟩ j
    rw [basisEquiv_snd, indexEquiv_inr]
    generalize splitEquiv T j = s
    rcases s with i | u
    · exact hc i
    · exact hu u
  · intro h
    refine ⟨(mem_weight_ker_iff _).1 m.2, fun i => ?_, fun u => ?_⟩
    · have hi := h ((splitEquiv T).symm (Sum.inl i))
      rwa [basisEquiv_snd, indexEquiv_inr, Equiv.apply_symm_apply] at hi
    · have hu := h ((splitEquiv T).symm (Sum.inr u))
      rwa [basisEquiv_snd, indexEquiv_inr, Equiv.apply_symm_apply] at hu

private theorem isUnitIn_one_of (x : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.IsUnitIn x 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩

private theorem isUnitIn_mul_of {x : Subalgebra k K} {a b : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn x a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn x b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn x (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  exact ⟨x.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, by rw [mul_inv]; exact x.mul_mem ha3 hb3⟩

private theorem isUnitIn_ne_zero_of {x : Subalgebra k K} {a : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn x a) : a ≠ 0 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at ha
  exact ha.2.1

private theorem isUnitIn_mono_of {x y : Subalgebra k K} (hxy : x ≤ y) {a : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn x a) :
    _root_.Desingularization.LogRegularModels.IsUnitIn y a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨hxy ha.1, ha.2.1, hxy ha.2.2⟩

theorem exists_fraction_adjoin (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {X : ToricChart k K} {x A0 : Subalgebra k K} (hO : X.center = x) (hx : x ∈ _root_.Desingularization.LogRegularModels.spec A0)
    (Q : Set (Fin X.dim → ℤ)) (hQ : ∀ q ∈ Q, X.weight q = 0) (f : K) (hf : f ∈ X.adjoinMonomials Q) :
    ∃ a ∈ Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ Q},
      ∃ b ∈ A0, _root_.Desingularization.LogRegularModels.IsUnitIn x b ∧ f = a / b := by
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hx
  have hAB : ∀ a ∈ A0, a ∈ Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ Q} :=
    fun a ha => map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ ha
  unfold ToricChart.adjoinMonomials at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with hf | ⟨q, hq, rfl⟩
    · rw [hO] at hf
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf
      exact ⟨a, hAB a ha, b, hb, hbu, rfl⟩
    · have hk : q ∈ X.weightHom.ker := (mem_weight_ker_iff q).2 (hQ q hq)
      refine ⟨X.monomial q, ?_, 1, A0.one_mem, isUnitIn_one_of x, (div_one _).symm⟩
      exact character_mem_adjoinMapCharacters (AlgHom.id k K) A0
        (fun m : X.weightHom.ker => X.monomial m) (x := ⟨q, hk⟩) hq
  | algebraMap r =>
    exact ⟨algebraMap k K r, Subalgebra.algebraMap_mem _ r, 1, A0.one_mem, isUnitIn_one_of x,
      (div_one _).symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := hf
    obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := hg
    refine ⟨a1 * b2 + b1 * a2, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha1 (hAB _ hb2))
      (Subalgebra.mul_mem _ (hAB _ hb1) ha2), b1 * b2, A0.mul_mem hb1 hb2, isUnitIn_mul_of hu1 hu2, ?_⟩
    rw [div_add_div _ _ (isUnitIn_ne_zero_of hu1) (isUnitIn_ne_zero_of hu2)]
  | mul f g _ _ hf hg =>
    obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := hf
    obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := hg
    exact ⟨a1 * a2, Subalgebra.mul_mem _ ha1 ha2, b1 * b2, A0.mul_mem hb1 hb2, isUnitIn_mul_of hu1 hu2,
      (div_mul_div_comm _ _ _ _)⟩

theorem mem_spec_adjoin (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {X : ToricChart k K} {x A0 R : Subalgebra k K} (hO : X.center = x) (hx : x ∈ _root_.Desingularization.LogRegularModels.spec A0)
    (Q : Set (Fin X.dim → ℤ)) (hQ : ∀ q ∈ Q, X.weight q = 0) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials Q)) :
    R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ Q}) := by
  obtain ⟨hRloc, hCR, hRfr⟩ := hB.spec_iff.1 hR
  obtain ⟨-, hA0x, -⟩ := hB.spec_iff.1 hx
  have hAB : ∀ a ∈ A0, a ∈ Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ Q} :=
    fun a ha => map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ ha
  have hxC : x ≤ X.adjoinMonomials Q := by
    intro y hy
    unfold ToricChart.adjoinMonomials
    apply Algebra.subset_adjoin
    left
    rw [hO]
    exact hy
  have hxR : x ≤ R := hxC.trans hCR
  have hBC : Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ Q} ≤ X.adjoinMonomials Q := by
    unfold Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact hxC (hA0x ha)
    · unfold ToricChart.adjoinMonomials
      exact Algebra.subset_adjoin (Or.inr ⟨(m : Fin X.dim → ℤ), hm, rfl⟩)
  rw [hB.spec_iff]
  refine ⟨hRloc, hBC.trans hCR, ?_⟩
  intro y hy
  obtain ⟨c, hc, d, hd, hdu, rfl⟩ := hRfr y hy
  obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := exists_fraction_adjoin hB hO hx Q hQ c hc
  obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := exists_fraction_adjoin hB hO hx Q hQ d hd
  have hb2R := isUnitIn_mono_of hxR hu2
  refine ⟨a1 * b2, Subalgebra.mul_mem _ ha1 (hAB b2 hb2), b1 * a2,
    Subalgebra.mul_mem _ (hAB b1 hb1) ha2, ?_, div_div_div_eq _ _ _ _⟩
  have ha2eq : a2 = a2 / b2 * b2 := (div_mul_cancel₀ a2 (isUnitIn_ne_zero_of hu2)).symm
  rw [ha2eq]
  exact isUnitIn_mul_of (isUnitIn_mono_of hxR hu1) (isUnitIn_mul_of hdu hb2R)
end

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_toric_log_chart {K : Type u} [Field K] [Algebra k K] {X : ToricChart k K} {x : Subalgebra k K} (hO : X.center = x)
    (hsm : X.IsSmoothAt x) {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) :
    ∃ (A : Subalgebra k K) (d : ℕ) (W : Fin d → K) (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k (fun m : X.weightHom.ker => X.monomial m) W),
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => ({Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC (basisEquiv T.toToricBasis)) 0} : Set K)) A (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC (basisEquiv T.toToricBasis)) ⊤
        (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd (fun m : X.weightHom.ker => X.monomial m) (basisEquiv T.toToricBasis)) W 0 ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A := by
  have hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨A0, d, W, hA0, hx, hC, hU0⟩ := hsm
  have hQ : ∀ q ∈ T.exponentSet, X.weight q = 0 := fun q hq => hq.1
  have hsat : Desingularization.SemistableReduction.BallFamilies.IsSaturated
      (⊤ : AddSubmonoid (Fin T.numExtra → ℤ)) := fun _ _ _ _ => AddSubmonoid.mem_top _
  have hgen : AddSubgroup.closure ((⊤ : AddSubmonoid (Fin T.numExtra → ℤ)) : Set (Fin T.numExtra → ℤ)) = ⊤ := by
    rw [AddSubmonoid.coe_top, AddSubgroup.closure_univ]
  have hQ' := mem_exponents_iff T.toToricBasis
  have hS : Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit
      {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} 0 :=
    ⟨_, _, basisEquiv T.toToricBasis, ⊤, top_addSubmonoid_fg _, hsat, hgen, hQ',
      by rw [map_zero]; rfl, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩⟩
  have hAfg := adjoinMapCharacters_fg (AlgHom.id k K) (χ := fun m : X.weightHom.ker => X.monomial m)
    hC.1 hC.2.1 hA0.1 hS
  have hA0A : ∀ a ∈ A0, a ∈ Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} :=
    fun a ha => map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ ha
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField
      (Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet}) := by
    intro y
    obtain ⟨a, ha, b, hb, hb0, hy⟩ := hA0.2.1 y
    exact ⟨a, hA0A a ha, b, hA0A b hb, hb0, hy⟩
  have hU := isFormallyUnramifiedInclusion_adjoinMapCharacters (AlgHom.id k K)
    (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ X.exponentCone}
    (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet}
    W A0 hU0 (fun m hm => ⟨m, T.4 m hm ((mem_weight_ker_iff _).1 m.2), rfl⟩)
  refine ⟨_, d, W, hC, ?_, mem_spec_adjoin hB hO hx T.exponentSet hQ T.5⟩
  exact isLogChart_of_character k hC (basisEquiv T.toToricBasis) _ ⊤ (top_addSubmonoid_fg _) hsat hgen
    hQ' _ hAfg hfrac hU 0 (AddSubmonoid.mem_top _) (fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩)
end

end Desingularization.WeakFactorization.WallCharts.ToricLogCharts
