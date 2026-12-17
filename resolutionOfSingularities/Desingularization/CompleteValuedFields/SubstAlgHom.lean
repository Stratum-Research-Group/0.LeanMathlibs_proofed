import Desingularization.CompleteValuedFields.TruncBoxSeries

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (σ : Type) (P : Type u) [NormedField P] [IsUltrametricDist P]

lemma algebraMap_mvPowerSeries_eq_C (a : P) : algebraMap P (MvPowerSeries σ P) a = C a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

def boundedSeries : Subalgebra P (MvPowerSeries σ P) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := hasBoundedCoeffs_mul
  add_mem' := hasBoundedCoeffs_add
  algebraMap_mem' a := by
    show HasBoundedCoeffs _
    rw [algebraMap_mvPowerSeries_eq_C]; exact hasBoundedCoeffs_C a

variable {σ P}
@[simp] lemma mem_boundedSeries {f : MvPowerSeries σ P} : f ∈ boundedSeries σ P ↔ HasBoundedCoeffs f := Iff.rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {ρ : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P}

lemma comp_zero (τ : Fin j → Polydisc.PolydiscSeries j P) : Polydisc.comp τ 0 = 0 := by
  simpa using comp_C τ (0 : P)

lemma isAdmissibleSubst_of_isCoeffBoundedPow (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : ∀ m, IsCoeffBoundedPow ρ 1 1 (τ m)) : IsAdmissibleSubst ρ τ := fun m =>
  ⟨fun J => (h m J).trans (by rw [one_mul]; exact pow_le_one₀ hρ0 hρ1), by
    have := h m 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_zero, Nat.sub_zero, pow_one, one_mul] at this⟩

lemma isAdmissibleSubst_comp {σ' : Fin j → Polydisc.PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ) (hσ : IsAdmissibleSubst ρ σ') (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : IsAdmissibleSubst ρ fun m => Polydisc.comp τ (σ' m) :=
  isAdmissibleSubst_of_isCoeffBoundedPow hρ0 hρ1 fun m => isCoeffBoundedPow_comp hτ hρ0 hρ1 zero_le_one (isCoeffBoundedPow_of_isAdmissibleSubst hσ m)

lemma IsAdmissibleSubst.hasBoundedCoeffs (hτ : IsAdmissibleSubst ρ τ) (m : Fin j) : HasBoundedCoeffs (τ m) := ⟨1, (hτ m).1⟩

variable [CompleteSpace P]

noncomputable def substAlgHom (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    boundedSeries (Fin j) P →ₐ[P] Polydisc.PolydiscSeries j P where
  toFun f := Polydisc.comp τ f
  map_one' := comp_one τ
  map_mul' f g := comp_mul hτ hρ0 hρ1 f.2 g.2
  map_zero' := comp_zero τ
  map_add' f g := comp_add hτ hρ0 hρ1 f.2 g.2
  commutes' a := by
    show Polydisc.comp τ (algebraMap P (Polydisc.PolydiscSeries j P) a) = _
    rw [algebraMap_mvPowerSeries_eq_C, comp_C]

lemma substAlgHom_apply (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (f : boundedSeries (Fin j) P) :
    substAlgHom hτ hρ0 hρ1 f = Polydisc.comp τ f := rfl

lemma comp_aeval (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {σ' : Fin j → Polydisc.PolydiscSeries j P}
    (hσ : ∀ m, HasBoundedCoeffs (σ' m)) (p : MvPolynomial (Fin j) P) :
    Polydisc.comp τ (MvPolynomial.aeval σ' p) = MvPolynomial.aeval (fun m => Polydisc.comp τ (σ' m)) p := by
  let s : Fin j → boundedSeries (Fin j) P := fun m => ⟨σ' m, hσ m⟩
  have h1 : MvPolynomial.aeval σ' p = (boundedSeries (Fin j) P).val (MvPolynomial.aeval s p) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  exact MvPolynomial.comp_aeval_apply (f := s) (φ := substAlgHom hτ hρ0 hρ1) (p := p)

theorem comp_comp {σ' : Fin j → Polydisc.PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ) (hσ : IsAdmissibleSubst ρ σ') (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    Polydisc.comp τ (Polydisc.comp σ' f) = Polydisc.comp (fun m => Polydisc.comp τ (σ' m)) f := by
  have hτ' := isAdmissibleSubst_comp hτ hσ hρ0 hρ1.le
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_forall_isCoeffBoundedPow (C := supNorm f) (fun N => ?_) hρ0 hρ1
  set p : Polydisc.PolydiscSeries j P := (truncBox N f : Polydisc.PolydiscSeries j P) with hp
  set r := f - p with hr
  have hpB : HasBoundedCoeffs p := hasBoundedCoeffs_truncBox hf N
  have hrB : HasBoundedCoeffs r := hasBoundedCoeffs_sub_truncBox hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : IsCoeffBoundedPow ρ (supNorm f) (N + 1) r :=
    isCoeffBoundedPow_of_hasOrderAtLeast (fun I => (norm_coeff_sub_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I)) (hasOrderAtLeast_sub_truncBox N f) hρ0
  have e0 : Polydisc.comp σ' f = Polydisc.comp σ' p + Polydisc.comp σ' r := by
    rw [← comp_add hσ hρ0 hρ1 hpB hrB, ← hfr]
  have e1 : Polydisc.comp τ (Polydisc.comp σ' f) = MvPolynomial.aeval (fun m => Polydisc.comp τ (σ' m)) (truncBox N f) +
      Polydisc.comp τ (Polydisc.comp σ' r) := by
    rw [e0, comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_comp hσ hρ0 hρ1.le hpB)
      (hasBoundedCoeffs_comp hσ hρ0 hρ1.le hrB), hp, comp_coe, comp_aeval hτ hρ0 hρ1 hσ.hasBoundedCoeffs]
  have e2 : Polydisc.comp (fun m => Polydisc.comp τ (σ' m)) f =
      MvPolynomial.aeval (fun m => Polydisc.comp τ (σ' m)) (truncBox N f) +
      Polydisc.comp (fun m => Polydisc.comp τ (σ' m)) r := by
    rw [← comp_coe, ← hp, ← comp_add hτ' hρ0 hρ1 hpB hrB, ← hfr]
  rw [e1, e2, add_sub_add_left_eq_sub]
  exact ((isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA (isCoeffBoundedPow_comp hσ hρ0 hρ1.le hA hrF)).sub
    (isCoeffBoundedPow_comp hτ' hρ0 hρ1.le hA hrF)).antitone_exponent hρ0 hρ1.le hA (Nat.le_succ N)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasOrderAtLeast_monomialSubst {τ : Fin j → Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (τ m) = 0) (I : Fin j →₀ ℕ) :
    HasOrderAtLeast I.degree (monomialSubst τ I) := by
  have h1 : ∀ m, HasOrderAtLeast 1 (τ m) := fun m J hJ => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]
  unfold monomialSubst Finsupp.prod
  rw [Finsupp.degree_apply]
  induction I.support using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero_one (σ := Fin j) (P := P)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := (h1 a).pow (I a)
    rw [one_mul] at this
    exact this.mul ih

theorem comp_eq_subst {τ : Fin j → Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (τ m) = 0)
    (f : Polydisc.PolydiscSeries j P) : Polydisc.comp τ f = subst τ f := by
  ext J
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h0), coeff_comp]
  have hfin : (Function.support fun I => coeff I f * coeff J (monomialSubst τ I)).Finite := by
    apply (finite_setOf_degree_le (σ := Fin j) J.degree).subset
    intro I hI
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hI ⊢
    by_contra hlt
    exact hI (by rw [hasOrderAtLeast_monomialSubst h0 I J (by omega), mul_zero])
  rw [tsum_eq_finsum hfin]
  rfl

theorem comp_X_self (f : Polydisc.PolydiscSeries j P) : Polydisc.comp (fun m => X m) f = f := by
  rw [comp_eq_subst (fun m => constantCoeff_X m), subst_self]; rfl

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
