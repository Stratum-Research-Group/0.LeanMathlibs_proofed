import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialChartLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

noncomputable def trivialGrading : TorusGrading k K' 0 where
  pc := fun _ => ⊤
  one := Submodule.mem_top
  mul := fun _ _ _ _ _ _ => Submodule.mem_top
  inv := fun _ _ _ => Submodule.mem_top
  indep := iSupIndep_subsingleton _
  frac := fun x => ⟨x, Submodule.mem_iSup_of_mem 0 Submodule.mem_top, 1,
    Submodule.mem_iSup_of_mem 0 Submodule.mem_top, one_ne_zero, (div_one x).symm⟩

theorem mem_extendedGradingPiece_iff_hasWeight (T : K'') (m : Fin 1 → ℤ) (x : K'') :
    x ∈ extendedGradingPiece (trivialGrading (k := k) (K' := K')) T m ↔ HasWeight (K' := K') T (m 0) x := by
  unfold extendedGradingPiece HasWeight
  constructor
  · rintro ⟨y, ⟨g, -, rfl⟩, rfl⟩
    exact ⟨g, by simp [mul_comm]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, trivial, rfl⟩, by simp [mul_comm]⟩

variable {T : K''}

theorem isHomogeneous_of_isWeightInvariant {G : TorusGrading k K'' 1} (hG : G.pc = extendedGradingPiece (trivialGrading (k := k) (K' := K')) T) {A : Subalgebra k K''}
    (h : IsWeightInvariant (K' := K') T A) : G.IsHomogeneous A := by
  intro x hx
  refine (Submodule.span_le.2 ?_ : _ ≤ _) (h x ((Subalgebra.mem_toSubmodule A).1 hx))
  rintro y ⟨hyA, l, hy⟩
  refine Submodule.mem_iSup_of_mem (fun _ => l) (Submodule.mem_inf.2 ⟨?_, hyA⟩)
  rw [hG]; exact (mem_extendedGradingPiece_iff_hasWeight T _ y).2 hy

theorem isWeightInvariant_of_isHomogeneous {G : TorusGrading k K'' 1} (hG : G.pc = extendedGradingPiece (trivialGrading (k := k) (K' := K')) T) {A : Subalgebra k K''}
    (h : G.IsHomogeneous A) : IsWeightInvariant (K' := K') T A := by
  intro x hx
  have key : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤
      Submodule.span k {g | g ∈ A ∧ ∃ l, HasWeight (K' := K') T l g} := by
    refine iSup_le fun l => ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    refine Submodule.subset_span ⟨hy2, l 0, ?_⟩
    rw [hG] at hy1
    exact (mem_extendedGradingPiece_iff_hasWeight T l y).1 hy1
  exact key (h ((Subalgebra.mem_toSubmodule A).2 hx))

theorem isWeightInvariant_adjoin (hT0 : T ≠ 0) {S : Set K''} (hS : ∀ x ∈ S, ∃ l, HasWeight (K' := K') T l x) :
    IsWeightInvariant (K' := K') T (Algebra.adjoin k S) := by
  set M := Submodule.span k {g | g ∈ Algebra.adjoin k S ∧ ∃ l, HasWeight (K' := K') T l g} with hM
  have hmul : ∀ a b, a ∈ M → b ∈ M → a * b ∈ M := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨haA, l, g, rfl⟩ := ha
        obtain ⟨hbA, l', g', rfl⟩ := hb
        refine Submodule.subset_span ⟨Subalgebra.mul_mem _ haA hbA, l + l', g * g', ?_⟩
        rw [map_mul, zpow_add₀ hT0]; ring
      | zero => rw [mul_zero]; exact M.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
    | zero => rw [zero_mul]; exact M.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact M.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact M.smul_mem c hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨Algebra.subset_adjoin hx, hS x hx⟩
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem a (Submodule.subset_span ⟨Subalgebra.one_mem _, 0, 1, by simp⟩)
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)

theorem isWeightInvariant_monomialChart (hT0 : T ≠ 0) (g : Fin r → ExponentLattice H.s H.cc) : IsWeightInvariant (K' := K') T (monomialChart H g) := by
  apply isWeightInvariant_adjoin hT0
  rintro x (hx | ⟨a, -, rfl⟩)
  · obtain ⟨y, -, rfl⟩ := hx
    exact ⟨0, y, by simp⟩
  · exact ⟨_, H.χ_wt a⟩

theorem isWeightInvariant_normalization [FaithfulSMul k K'] [FaithfulSMul k K''] (hNI : NormalizationInvariant k) (hT : Transcendental K' T)
    (htop : IntermediateField.adjoin K' {T} = ⊤) {A : Subalgebra k K''} (hA : IsWeightInvariant (K' := K') T A) (hfg : A.FG)
    (hfr : IsFractionField A) : IsWeightInvariant (K' := K') T (normalization A) := by
  obtain ⟨G, hG⟩ := toricExtensionGradingExists k K' 0 (trivialGrading (k := k) (K' := K')) K'' T hT htop
  exact isWeightInvariant_of_isHomogeneous hG (hNI (isHomogeneous_of_isWeightInvariant hG hA) hfg hfr)

theorem trdeg_eq_trdeg_add_one_of_transcendental [IsDomain k] [FaithfulSMul k K'] (hT : Transcendental K' T)
    (htop : IntermediateField.adjoin K' {T} = ⊤) : Algebra.trdeg k K'' = Algebra.trdeg k K' + 1 := by
  have hind : AlgebraicIndependent K' (fun _ : PUnit.{u+1} => T) := algebraicIndependent_unique_type_iff.2 hT
  have hbasis : IsTranscendenceBasis K' (fun _ : PUnit.{u+1} => T) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, Set.range_const]
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin K' {T} := by rw [htop]; trivial
    obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K' x).1 hx
    have ha : Polynomial.aeval T a ∈ Algebra.adjoin K' {T} := Polynomial.aeval_mem_adjoin_singleton K' T
    have hb : Polynomial.aeval T b ∈ Algebra.adjoin K' {T} := Polynomial.aeval_mem_adjoin_singleton K' T
    by_cases hb0 : Polynomial.aeval T b = 0
    · rw [hb0, div_zero]; exact isAlgebraic_zero
    refine ⟨Polynomial.C (⟨_, hb⟩ : Algebra.adjoin K' {T}) * Polynomial.X - Polynomial.C ⟨_, ha⟩, ?_, ?_⟩
    · intro hp
      have h1 := congrArg (fun q => Polynomial.coeff q 1) hp
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
      simp only [one_ne_zero, if_false, sub_zero] at h1
      exact hb0 (congrArg Subtype.val h1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show Polynomial.aeval T b * (Polynomial.aeval T a / Polynomial.aeval T b) - Polynomial.aeval T a = 0
      field_simp; ring
  have h1 : Algebra.trdeg K' K'' = 1 := by
    rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_punit]
  rw [← trdeg_add_eq k K' (A := K''), h1]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
