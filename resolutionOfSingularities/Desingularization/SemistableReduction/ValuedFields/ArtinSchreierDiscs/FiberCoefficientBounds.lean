import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralCoeffs
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PartialDerivativeBounds
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CompositionHom
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

section
variable {R : Type u} [CommRing R]

lemma coeff_rename_equiv_symm {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries τ R) (J : σ →₀ ℕ) :
    coeff J (rename e.symm f) = coeff (Finsupp.mapDomain e J) f := by
  have h : Finsupp.embDomain e.symm.toEmbedding (Finsupp.mapDomain e J) = J := by
    rw [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding, ← Finsupp.mapDomain_comp,
      Equiv.symm_comp_self, Finsupp.mapDomain_id]
  conv_lhs => rw [← h]
  exact coeff_embDomain_rename e.symm.toEmbedding f _

lemma rename_rename_symm {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries τ R) :
    rename e (rename e.symm f) = f := by
  rw [rename_rename]; simp

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntegralityCondition (a s)) (f : MvPowerSeries σ P)
    (e : τ →₀ ℕ) : ∃ d, ‖coeff e (subst a f)‖ ≤ ‖coeff d f‖ := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  obtain ⟨d, -, hd⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (coeff_subst_finite hs f e).toFinset
    (fun d => coeff d f • coeff e (d.prod fun s n => a s ^ n))
  refine ⟨d, hd.trans ?_⟩
  rw [smul_eq_mul, norm_mul, Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.prod_eq_multiset_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasIntegralCoeffs_multiset_prod a ha _ e)

lemma hasBoundedCoeffs_of_mem_span {σ : Type} {S : Set (MvPowerSeries σ P)} (hS : ∀ f ∈ S, IsBounded f)
    {x : MvPowerSeries σ P} (hx : x ∈ Submodule.span P S) : IsBounded x := by
  induction hx using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero => exact hasBoundedCoeffs_zero
  | add f g _ _ hf hg => exact hasBoundedCoeffs_add hf hg
  | smul a f _ hf => exact hasBoundedCoeffs_smul a hf

lemma hasBoundedCoeffs_aeval {σ τ : Type} {x : σ → MvPowerSeries τ P} (hx : ∀ l, IsBounded (x l))
    (G : MvPolynomial σ P) : IsBounded (MvPolynomial.aeval x G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, algebraMap_powerSeries]; exact hasBoundedCoeffs_C a
  | add f g hf hg => rw [map_add]; exact hasBoundedCoeffs_add hf hg
  | mul_X f l hf => rw [map_mul, MvPolynomial.aeval_X]; exact hasBoundedCoeffs_mul hf (hx l)

lemma isIntegral_pow {σ : Type} {f : MvPowerSeries σ P} (hf : IntegralityCondition f) (n : ℕ) : IntegralityCondition (f ^ n) := by
  induction n with
  | zero => simpa using Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasIntegralCoeffs_mul ih hf

end

section
variable {σ : Type} {P : Type u} [CommRing P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

lemma coeff_pow_charP (f : MvPowerSeries σ P) (a : ℕ) (J : σ →₀ ℕ) :
    coeff (p ^ a • J) (f ^ p ^ a) = coeff J f ^ p ^ a := by
  have : ExpChar P p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← map_iterateFrobenius_expand p hp0 f a, coeff_map, coeff_expand_smul, iterateFrobenius_def]

end

section
variable {m : ℕ} {P : Type u} [Field P]

theorem eq_X_of_apply_eq_self (E : Fin m → MvPowerSeries (Fin m) P) (hE0 : ∀ a, constantCoeff (E a) = 0)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)).det ≠ 0)
    (ρ : Fin m → MvPowerSeries (Fin m) P) (hρ0 : ∀ a, constantCoeff (ρ a) = 0)
    (hfix : ∀ a, subst ρ (E a) = E a) : ∀ i, ρ i = X i := by
  set A : Matrix (Fin m) (Fin m) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)
  have hU : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hU
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hU
  obtain ⟨hG0, hG1, hG⟩ := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.subst_substInverse (E := E) (A := A) (B := A⁻¹) hE0
    (fun a l => rfl) hAB
  set G := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.inverse E A A⁻¹
  obtain ⟨hH0, -, hH⟩ := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.subst_substInverse (E := G) (A := A⁻¹) (B := A)
    (fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.order_eq_one_iff.1 (hG0 a)) hG1 hBA
  set H := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.inverse G A⁻¹ A
  have hsG : HasSubst G := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasSubst_of_order_pos hG0
  have hsH : HasSubst H := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange.hasSubst_of_order_pos hH0
  have hsE : HasSubst E := hasSubst_of_constantCoeff_zero hE0
  have hsρ : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  have hX : ∀ f : MvPowerSeries (Fin m) P,
      subst (fun s => (X s : MvPowerSeries (Fin m) P)) f = f :=
    fun f => congrFun subst_self f
  have hEH : ∀ a, E a = H a := by
    intro a
    have h1 : subst H (subst G (E a)) = subst H (X a : MvPowerSeries (Fin m) P) := by rw [hG a]
    rw [subst_X hsH, subst_comp_subst_apply hsG hsH] at h1
    simp only [hH] at h1
    rw [← h1, hX]
  have hEG : ∀ i, subst E (G i) = X i := by
    intro i
    have : E = H := funext hEH
    rw [this]; exact hH i
  intro i
  have h1 : subst ρ (subst E (G i)) = subst ρ (X i : MvPowerSeries (Fin m) P) := by rw [hEG]
  rw [subst_comp_subst_apply hsE hsρ, subst_X hsρ] at h1
  simp only [hfix] at h1
  rw [← h1]
  exact hEG i

end

section

lemma isSeparable_congr {E L F K : Type*} [Field E] [Field L] [Field F] [Field K] [Algebra E L]
    [Algebra F K] (θ : E →+* F) (ψ : L →+* K)
    (hc : ∀ z, algebraMap F K (θ z) = ψ (algebraMap E L z)) {x : L} (h : IsSeparable E x) :
    IsSeparable F (ψ x) := by
  have hq : ((minpoly E x).map θ).Separable := Polynomial.Separable.map h
  refine Polynomial.Separable.of_dvd hq (minpoly.dvd F (ψ x) ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap F K).comp θ = ψ.comp (algebraMap E L) := RingHom.ext hc
  rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel
