import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Truncation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (σ : Type) (P : Type u) [NormedField P] [IsUltrametricDist P]

lemma algebraMap_powerSeries (a : P) : algebraMap P (MvPowerSeries σ P) a = C a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

def bounded : Subalgebra P (MvPowerSeries σ P) where
  carrier := {f | IsBounded f}
  mul_mem' := hasBoundedCoeffs_mul
  add_mem' := hasBoundedCoeffs_add
  algebraMap_mem' a := by
    show IsBounded _
    rw [algebraMap_powerSeries]; exact hasBoundedCoeffs_C a

variable {σ P}
@[simp] lemma mem_bounded {f : MvPowerSeries σ P} : f ∈ bounded σ P ↔ IsBounded f := Iff.rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P}

lemma comp_zero (τ : Fin j → GlobalFrames.series j P) : GlobalFrames.comparison τ 0 = 0 := by
  simpa using comp_C τ (0 : P)

lemma isAdmissible_of_mem_filtration (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : ∀ m, filtration ρ 1 1 (τ m)) : IsAdmissible ρ τ := fun m =>
  ⟨fun J => (h m J).trans (by rw [one_mul]; exact pow_le_one₀ hρ0 hρ1), by
    have := h m 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_zero, Nat.sub_zero, pow_one, one_mul] at this⟩

lemma isAdmissible_comp {σ' : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hσ : IsAdmissible ρ σ') (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : IsAdmissible ρ fun m => GlobalFrames.comparison τ (σ' m) :=
  isAdmissible_of_mem_filtration hρ0 hρ1 fun m => mem_filtration_comp hτ hρ0 hρ1 zero_le_one (mem_filtration_tau hσ m)

lemma IsAdmissible.isBounded (hτ : IsAdmissible ρ τ) (m : Fin j) : IsBounded (τ m) := ⟨1, (hτ m).1⟩

variable [CompleteSpace P]

noncomputable def comparisonHom (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    bounded (Fin j) P →ₐ[P] GlobalFrames.series j P where
  toFun f := GlobalFrames.comparison τ f
  map_one' := comp_one τ
  map_mul' f g := comp_mul hτ hρ0 hρ1 f.2 g.2
  map_zero' := comp_zero τ
  map_add' f g := comp_add hτ hρ0 hρ1 f.2 g.2
  commutes' a := by
    show GlobalFrames.comparison τ (algebraMap P (GlobalFrames.series j P) a) = _
    rw [algebraMap_powerSeries, comp_C]

lemma compHom_apply (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (f : bounded (Fin j) P) :
    comparisonHom hτ hρ0 hρ1 f = GlobalFrames.comparison τ f := rfl

lemma comp_aeval (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {σ' : Fin j → GlobalFrames.series j P}
    (hσ : ∀ m, IsBounded (σ' m)) (p : MvPolynomial (Fin j) P) :
    GlobalFrames.comparison τ (MvPolynomial.aeval σ' p) = MvPolynomial.aeval (fun m => GlobalFrames.comparison τ (σ' m)) p := by
  let s : Fin j → bounded (Fin j) P := fun m => ⟨σ' m, hσ m⟩
  have h1 : MvPolynomial.aeval σ' p = (bounded (Fin j) P).val (MvPolynomial.aeval s p) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  exact MvPolynomial.comp_aeval_apply (f := s) (φ := comparisonHom hτ hρ0 hρ1) (p := p)

theorem comp_comp {σ' : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hσ : IsAdmissible ρ σ') (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    GlobalFrames.comparison τ (GlobalFrames.comparison σ' f) = GlobalFrames.comparison (fun m => GlobalFrames.comparison τ (σ' m)) f := by
  have hτ' := isAdmissible_comp hτ hσ hρ0 hρ1.le
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_mem_filtration (C := supNorm f) (fun N => ?_) hρ0 hρ1
  set p : GlobalFrames.series j P := (truncate N f : GlobalFrames.series j P) with hp
  set r := f - p with hr
  have hpB : IsBounded p := isBounded_trunc hf N
  have hrB : IsBounded r := hasBoundedCoeffs_sub_truncate hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : filtration ρ (supNorm f) (N + 1) r :=
    mem_filtration_of_support (fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)) (support_sub_trunc N f) hρ0
  have e0 : GlobalFrames.comparison σ' f = GlobalFrames.comparison σ' p + GlobalFrames.comparison σ' r := by
    rw [← comp_add hσ hρ0 hρ1 hpB hrB, ← hfr]
  have e1 : GlobalFrames.comparison τ (GlobalFrames.comparison σ' f) = MvPolynomial.aeval (fun m => GlobalFrames.comparison τ (σ' m)) (truncate N f) +
      GlobalFrames.comparison τ (GlobalFrames.comparison σ' r) := by
    rw [e0, comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_comp hσ hρ0 hρ1.le hpB)
      (hasBoundedCoeffs_comp hσ hρ0 hρ1.le hrB), hp, comp_coe, comp_aeval hτ hρ0 hρ1 hσ.isBounded]
  have e2 : GlobalFrames.comparison (fun m => GlobalFrames.comparison τ (σ' m)) f =
      MvPolynomial.aeval (fun m => GlobalFrames.comparison τ (σ' m)) (truncate N f) +
      GlobalFrames.comparison (fun m => GlobalFrames.comparison τ (σ' m)) r := by
    rw [← comp_coe, ← hp, ← comp_add hτ' hρ0 hρ1 hpB hrB, ← hfr]
  rw [e1, e2, add_sub_add_left_eq_sub]
  exact ((mem_filtration_comp hτ hρ0 hρ1.le hA (mem_filtration_comp hσ hρ0 hρ1.le hA hrF)).sub
    (mem_filtration_comp hτ' hρ0 hρ1.le hA hrF)).mono_index hρ0 hρ1.le hA (Nat.le_succ N)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma support_monomial {τ : Fin j → GlobalFrames.series j P} (h0 : ∀ m, constantCoeff (τ m) = 0) (I : Fin j →₀ ℕ) :
    support I.degree (monomialSet τ I) := by
  have h1 : ∀ m, support 1 (τ m) := fun m J hJ => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]
  unfold monomialSet Finsupp.prod
  rw [Finsupp.degree_apply]
  induction I.support using Finset.induction_on with
  | empty => simpa using support_one (σ := Fin j) (P := P)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := (h1 a).pow (I a)
    rw [one_mul] at this
    exact this.mul ih

theorem comp_eq_subst {τ : Fin j → GlobalFrames.series j P} (h0 : ∀ m, constantCoeff (τ m) = 0)
    (f : GlobalFrames.series j P) : GlobalFrames.comparison τ f = subst τ f := by
  ext J
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0), coeff_comp]
  have hfin : (Function.support fun I => coeff I f * coeff J (monomialSet τ I)).Finite := by
    apply (finite_setOf_degree_le (σ := Fin j) J.degree).subset
    intro I hI
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hI ⊢
    by_contra hlt
    exact hI (by rw [support_monomial h0 I J (by omega), mul_zero])
  rw [tsum_eq_finsum hfin]
  rfl

theorem comp_X_eq_self (f : GlobalFrames.series j P) : GlobalFrames.comparison (fun m => X m) f = f := by
  rw [comp_eq_subst (fun m => constantCoeff_X m), subst_self]; rfl

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
