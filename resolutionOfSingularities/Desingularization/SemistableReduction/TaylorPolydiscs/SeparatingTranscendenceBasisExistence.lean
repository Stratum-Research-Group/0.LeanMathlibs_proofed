import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.HomogeneousPolydiscDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedValuedExistence
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k]

theorem isTranscendenceBasis_of_isSeparatingTranscendenceBasis {E : Type u} [Field E] [Algebra k E] {n : ℕ} (x : Fin n → E)
    (h : IsSeparatingTranscendenceBasis k x) : IsTranscendenceBasis k x := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun g => ?_⟩
  set F := IntermediateField.adjoin k (Set.range x)
  set R := Algebra.adjoin k (Set.range x)
  have hle : R ≤ F.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k _
  letI : Algebra R F := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic R F := by
    refine ⟨fun y => ?_⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    by_cases hs0 : s = 0
    · have : y = 0 := by ext; rw [hrs, hs0, div_zero]; rfl
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨s, hs⟩ : R) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q => Polynomial.coeff q 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero] at this
        simp at this
        exact hs0 (by simpa using congrArg Subtype.val this)
      · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
        ext
        show s * (y : E) - r = 0
        rw [hrs, mul_div_cancel₀ _ hs0, sub_self]
  exact IsAlgebraic.restrictScalars R (h.2 g).isIntegral.isAlgebraic

theorem isSeparatingTranscendenceBasisOver_bot {L : Type u} [Field L] [Algebra k L] {n : ℕ} (y : Fin n → L)
    (h : IsSeparatingTranscendenceBasis k y) : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) y := by
  constructor
  · rw [AlgebraicIndependent]
    intro p₁ p₂ hp
    let e : (⊥ : IntermediateField k L) →+* k := (IntermediateField.botEquiv k L).toRingHom
    have key : ∀ q : MvPolynomial (Fin n) (⊥ : IntermediateField k L),
        MvPolynomial.aeval y q = MvPolynomial.aeval y (MvPolynomial.map e q) := by
      intro q
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
      ext c
      simp only [RingHom.coe_comp, Function.comp_apply]
      obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.1 c.2
      have : c = algebraMap k _ c' := Subtype.ext hc'.symm
      rw [this]
      simp [e]
    rw [key, key] at hp
    have h2 := h.1 hp
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) e) :=
      MvPolynomial.map_injective _ (IntermediateField.botEquiv k L).injective
    exact hinj h2
  · intro g
    set F := IntermediateField.adjoin k (Set.range y)
    set F' := IntermediateField.adjoin (⊥ : IntermediateField k L) (Set.range y)
    have hle : F ≤ F'.restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 fun x hx => (IntermediateField.mem_restrictScalars k).2
        (IntermediateField.subset_adjoin (⊥ : IntermediateField k L) (Set.range y) hx)
    letI : Algebra F F' := RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, (IntermediateField.mem_restrictScalars k).1 (hle x.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    haveI : IsScalarTower F F' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact IsSeparable.tower_top F' (h.2 g)

variable (p : ℕ) [Fact p.Prime]

theorem essFiniteType_of_pow_mem {K : Type u} [Field K] [Algebra k K] [CharP K p] [Algebra.EssFiniteType k K]
    (M : IntermediateField k K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M) :
    Algebra.EssFiniteType k M := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k K
  set F0 := IntermediateField.adjoin k ((fun x => x ^ p ^ a) '' (s : Set K)) with hF0
  have hF0M : F0 ≤ M := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, _, rfl⟩; exact hM x)
  have hpow : ∀ g : K, g ^ p ^ a ∈ F0 := by
    intro g
    have hg : g ∈ IntermediateField.adjoin k (s : Set K) := by rw [hs]; exact IntermediateField.mem_top
    induction hg using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap x => rw [← map_pow]; exact F0.algebraMap_mem _
    | add x y _ _ hx hy => rw [add_pow_char_pow]; exact add_mem hx hy
    | inv x _ hx => rw [inv_pow]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [mul_pow]; exact mul_mem hx hy
  haveI : Algebra.IsAlgebraic F0 K := by
    refine ⟨fun g => IsIntegral.isAlgebraic ?_⟩
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C ⟨g ^ p ^ a, hpow g⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  haveI : Algebra.EssFiniteType F0 K := Algebra.EssFiniteType.of_comp k F0 K
  haveI : Module.Finite F0 K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let Msub : Submodule F0 K :=
    { carrier := M
      add_mem' := fun hx hy => add_mem hx hy
      zero_mem' := zero_mem M
      smul_mem' := fun c x hx => by
        show (c : K) * x ∈ M
        exact mul_mem (hF0M c.2) hx }
  haveI : IsNoetherian F0 K := IsNoetherian.iff_fg.2 inferInstance
  obtain ⟨b, hb⟩ := IsNoetherian.noetherian Msub
  rw [IntermediateField.essFiniteType_iff]
  classical
  refine ⟨s.image (fun x => x ^ p ^ a) ∪ b, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
      exact hM y
    · have : x ∈ Msub := by rw [← hb]; exact Submodule.subset_span hx
      exact this
  · intro x hx
    have hx' : x ∈ Msub := hx
    rw [← hb] at hx'
    have hF0le : F0 ≤ IntermediateField.adjoin k ((s.image (fun x => x ^ p ^ a) ∪ b : Finset K) : Set K) := by
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨y, hy, rfl⟩
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      exact Or.inl ⟨y, hy, rfl⟩
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      show (c : K) * y ∈ _
      exact mul_mem (hF0le c.2) hy

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_isSeparatingTranscendenceBasis_of_pow_mem (hTS : ThickOfRadicialSubfield k p) {K : Type u} [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) (hv : Desingularization.IsRankOneFunctionFieldValuation k v) (hth : HasBoundedDerivations k v) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingTranscendenceBasis k t) (M : IntermediateField k K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M) :
    ∃ t' : Fin n → M, IsSeparatingTranscendenceBasis k t' := by
  haveI : Algebra.EssFiniteType k K := hv.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hMe := essFiniteType_of_pow_mem p M a hM
  have hthM := hTS K v hv.1 hth M a hM
  obtain ⟨n', τ, -, hτ⟩ := Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields.existsAlmostOrthogonalPBasis p M (v.comap (algebraMap M K)) hMe hthM 2
    (by norm_num)
  haveI : Algebra.IsAlgebraic M K := by
    refine ⟨fun g => IsIntegral.isAlgebraic ?_⟩
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C ⟨g ^ p ^ a, hM g⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  have h1 : IsTranscendenceBasis k (algebraMap M K ∘ τ) := (isTranscendenceBasis_of_isSeparatingTranscendenceBasis τ hτ).algebraMap_comp
  have h2 := isTranscendenceBasis_of_isSeparatingTranscendenceBasis t ht
  have hc := h1.cardinalMk_eq h2
  simp only [Cardinal.mk_fin, Nat.cast_inj] at hc
  subst hc
  exact ⟨τ, hτ⟩

end
end Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
