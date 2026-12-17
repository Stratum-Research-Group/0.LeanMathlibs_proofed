import Foliation.Curves.LocalToGlobal.ChartCentreLiftConjugates
import Foliation.Curves.LocalToGlobal.ChartParametersDivideX

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def IsRootOfUnityMultiple {K : IntermediateField k E} (σ : E →ₐ[K] E) (N : ℕ) (z : E) : Prop := ∃ ζ : E, ζ ^ N = 1 ∧ σ z = ζ * z

section RMul
variable {K : IntermediateField k E} (σ : E →ₐ[K] E)

theorem apply_eq_self_of_mem_base {z : E} (hz : z ∈ K) : σ z = z := σ.commutes ⟨z, hz⟩

theorem isRootOfUnityMultiple_of_mem {z : E} (hz : z ∈ K) (N : ℕ) : IsRootOfUnityMultiple σ N z := ⟨1, one_pow _, by rw [apply_eq_self_of_mem_base σ hz, one_mul]⟩

theorem isRootOfUnityMultiple_of_pow_mem {N : ℕ} (hN : 0 < N) {z : E} (hz : z ^ N ∈ K) : IsRootOfUnityMultiple σ N z := by
  by_cases h0 : z = 0
  · exact ⟨1, one_pow _, by rw [h0, map_zero, mul_zero]⟩
  · refine ⟨σ z / z, ?_, by field_simp⟩
    rw [div_pow, ← map_pow, apply_eq_self_of_mem_base σ hz, div_self (pow_ne_zero _ h0)]

theorem isRootOfUnityMultiple_mul {N : ℕ} {a b : E} (ha : IsRootOfUnityMultiple σ N a) (hb : IsRootOfUnityMultiple σ N b) : IsRootOfUnityMultiple σ N (a * b) := by
  obtain ⟨ζ, hζ, ea⟩ := ha; obtain ⟨η, hη, eb⟩ := hb
  exact ⟨ζ * η, by rw [mul_pow, hζ, hη, one_mul], by rw [map_mul, ea, eb]; ring⟩

theorem isRootOfUnityMultiple_inv {N : ℕ} {a : E} (ha : IsRootOfUnityMultiple σ N a) : IsRootOfUnityMultiple σ N a⁻¹ := by
  obtain ⟨ζ, hζ, ea⟩ := ha
  exact ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], by rw [map_inv₀, ea, mul_inv]⟩

theorem isRootOfUnityMultiple_zpow {N : ℕ} {a : E} (ha : IsRootOfUnityMultiple σ N a) (n : ℤ) : IsRootOfUnityMultiple σ N (a ^ n) := by
  obtain ⟨ζ, hζ, ea⟩ := ha
  refine ⟨ζ ^ n, ?_, by rw [map_zpow₀, ea, mul_zpow]⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]

theorem isRootOfUnityMultiple_pow {N : ℕ} {a : E} (ha : IsRootOfUnityMultiple σ N a) (n : ℕ) : IsRootOfUnityMultiple σ N (a ^ n) := by
  have := isRootOfUnityMultiple_zpow σ ha n; simpa using this

theorem isRootOfUnityMultiple_of_dvd {N N' : ℕ} (h : N ∣ N') {a : E} (ha : IsRootOfUnityMultiple σ N a) : IsRootOfUnityMultiple σ N' a := by
  obtain ⟨ζ, hζ, ea⟩ := ha
  obtain ⟨d, rfl⟩ := h
  exact ⟨ζ, by rw [pow_mul, hζ, one_pow], ea⟩

theorem isRootOfUnityMultiple_prod {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, IsRootOfUnityMultiple σ N (f i)) :
    IsRootOfUnityMultiple σ N (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isRootOfUnityMultiple_of_mem σ (by simpa using K.one_mem) N
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isRootOfUnityMultiple_mul σ (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem exists_rootOfUnity_mul_of_isRootOfUnityMultiple {N : ℕ} (hN : 0 < N) {a : E} (ha : IsRootOfUnityMultiple σ N a) :
    ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧ σ a = ζ * a := by
  obtain ⟨ζ, hζ, e⟩ := ha; exact ⟨ζ, ⟨N, hN, hζ⟩, e⟩

end RMul

section

variable {S : StrictHenselianSetting k Ω E}

theorem LiftAlgebra.up_neg (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (-a) = -S.residueEvalInv a := by
  have e := LiftAlgebra.up_add h1 hS ha ((algClosureInCompletion S.residueField).neg_mem ha)
  rw [add_neg_cancel, LiftAlgebra.up_zero h1 hS] at e
  exact (neg_eq_of_add_eq_zero_right e.symm).symm

theorem LiftAlgebra.up_sub (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  rw [sub_eq_add_neg, LiftAlgebra.up_add h1 hS ha ((algClosureInCompletion S.residueField).neg_mem hb), LiftAlgebra.up_neg h1 hS hb, ← sub_eq_add_neg]

theorem LiftAlgebra.up_prod (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {ι : Type*} (s : Finset ι) (g : ι → Ω) (hg : ∀ i, g i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∏ i ∈ s, g i) = ∏ i ∈ s, S.residueEvalInv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LiftAlgebra.up_one h1 hS]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, LiftAlgebra.up_mul h1 hS (hg i) (prod_mem fun j _ => hg j), ih]

theorem X_mem_K_of_mem_valueClosure (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {γ : ℝ} (hγ : γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))) :
    S.liftedMonomial γ ∈ S.functionField ∧ γ ∈ divisibleValueGroup S.residueField := by
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, valuation_frameCoord_mem_divisibleValueGroup hS i⟩
    unfold liftedMonomial; rw [hS.frame_standard.2.valuePow_valueCoord, show S.frame.valueCoord i = S.residueCoord (.inl i) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
    exact Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _)
  | zero => exact ⟨by rw [LiftAlgebra.X_zero h1 hS]; exact S.functionField.one_mem, zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨by rw [LiftAlgebra.X_add h1 hS hx.2 hy.2]; exact S.functionField.mul_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | neg x _ hx => exact ⟨by rw [LiftAlgebra.X_neg h1 hS hx.2]; exact S.functionField.inv_mem hx.1, neg_mem hx.2⟩

theorem NL_pos_and_mul_mem_valueClosure (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    0 < S.latticeIndex c ∧ ∀ γ ∈ c.lattice, (S.latticeIndex c : ℝ) * γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j)) := by
  have h0 := Local.Uniformization.coordLatticeIndex_pos hS.frame_standard hc
  have hmem : Local.Uniformization.coordLatticeIndex c ∈ {N : ℕ | 0 < N ∧ ∀ γ ∈ c.lattice,
      (N : ℝ) * γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))} := by
    refine ⟨h0, fun γ hγ => ?_⟩
    have := Local.Uniformization.coordLatticeIndex_smul_mem_coordValueSubgroup hS.frame_standard hc hγ
    rw [zsmul_eq_mul] at this
    exact_mod_cast this
  exact Nat.sInf_mem ⟨_, hmem⟩

theorem m'_pos_and_dvd (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    0 < S.kummerDegree c ∧ S.rootDegree ∣ S.kummerDegree c ∧ S.latticeIndex c ∣ S.kummerDegree c :=
  ⟨Nat.lcm_pos hS.rootDegree_pos (NL_pos_and_mul_mem_valueClosure hS hc).1, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

theorem X_pow_NL_mem_K (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : S.liftedMonomial γ ^ S.latticeIndex c ∈ S.functionField := by
  have h := X_mem_K_of_mem_valueClosure hS h1 ((NL_pos_and_mul_mem_valueClosure hS hc).2 γ hγ)
  rw [← nsmul_eq_mul, LiftAlgebra.X_nsmul h1 hS (lat_subset_divisibleValueGroup hc γ hγ)] at h
  exact h.1

theorem isRootOfUnityMultiple_X (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (σ : E →ₐ[S.functionField] E) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : IsRootOfUnityMultiple σ (S.latticeIndex c) (S.liftedMonomial γ) :=
  isRootOfUnityMultiple_of_pow_mem σ (NL_pos_and_mul_mem_valueClosure hS hc).1 (X_pow_NL_mem_K hS h1 hc hγ)

theorem isRootOfUnityMultiple_chartMonomialCoord (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (σ : E →ₐ[S.functionField] E)
    (i : Fin S.frame.valueRank) : IsRootOfUnityMultiple σ (S.latticeIndex c) (S.chartMonomialCoord c i) :=
  isRootOfUnityMultiple_X hS h1 hc σ (AddSubgroup.subset_closure (Set.mem_range_self i))

theorem n_pow_m_mem_K_of_lt (hS : S.IsStandard) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : S.regularParams i ^ S.rootDegree ∈ S.functionField :=
  Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_localRing hS (hS.regularParams_pow_mem i hi)

theorem isRootOfUnityMultiple_n (hS : S.IsStandard) (σ : E →ₐ[S.functionField] E) (l : Fin S.dim) : IsRootOfUnityMultiple σ S.rootDegree (S.regularParams l) := by
  obtain ⟨c, hc, a, ha, e⟩ := hS.regularParams_homogeneous l
  rw [e]
  refine isRootOfUnityMultiple_mul σ (isRootOfUnityMultiple_of_mem σ hc _) (isRootOfUnityMultiple_prod σ _ _ (fun i _ => ?_))
  by_cases hi : (i : ℕ) < S.numRoots
  · exact isRootOfUnityMultiple_zpow σ (isRootOfUnityMultiple_of_pow_mem σ hS.rootDegree_pos (n_pow_m_mem_K_of_lt hS i hi)) _
  · rw [ha i (not_lt.1 hi), zpow_zero]; exact isRootOfUnityMultiple_of_mem σ S.functionField.one_mem _

theorem isRootOfUnityMultiple_omega (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (σ : E →ₐ[S.functionField] E)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) (i : Fin S.dim) : IsRootOfUnityMultiple σ (S.rootDegree * S.latticeIndex c) (S.scaledParam M i) := by
  unfold scaledParam
  rw [div_eq_mul_inv]
  exact isRootOfUnityMultiple_mul σ (isRootOfUnityMultiple_of_dvd σ (dvd_mul_right _ _) (isRootOfUnityMultiple_n hS σ i))
    (isRootOfUnityMultiple_inv σ (isRootOfUnityMultiple_of_dvd σ (dvd_mul_left _ _) (isRootOfUnityMultiple_X hS h1 hc σ (hM i))))

end

end Foliation.Curves.LocalToGlobal
