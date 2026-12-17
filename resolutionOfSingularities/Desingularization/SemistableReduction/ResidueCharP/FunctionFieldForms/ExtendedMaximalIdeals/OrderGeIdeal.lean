import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleDescent

open MvPowerSeries

def orderGeIdeal (σ R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {F | ∀ d : σ →₀ ℕ, d.degree < n → coeff d F = 0}
  add_mem' := fun {a b} ha hb d hd => by rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := fun d _ => by simp
  smul_mem' := fun c F hF d hd => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have : x.2.degree < n := by
      have : d.degree = x.1.degree + x.2.degree := by rw [← hx', map_add]
      omega
    rw [hF _ this, mul_zero]

theorem mul_mem_orderGeIdeal {σ R : Type*} [CommRing R] {a b : ℕ} {F G : MvPowerSeries σ R} (hF : F ∈ orderGeIdeal σ R a) (hG : G ∈ orderGeIdeal σ R b) :
    F * G ∈ orderGeIdeal σ R (a + b) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h : d.degree = x.1.degree + x.2.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem orderGeIdeal_one_pow_le (σ R : Type*) [CommRing R] (n : ℕ) : orderGeIdeal σ R 1 ^ n ≤ orderGeIdeal σ R n := by
  induction n with
  | zero => intro F _ d hd; omega
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro F hF G hG
    exact mul_mem_orderGeIdeal (ih hF) hG

theorem ringHom_ext_of_formallyUnramified {P₀ B' R σ : Type*} [CommRing P₀] [CommRing B'] [CommRing R] (t' : P₀ →+* B')
    (ht : t'.FormallyUnramified) (ψ₁ ψ₂ : B' →+* MvPowerSeries σ R) (h : ψ₁.comp t' = ψ₂.comp t')
    (h0 : ∀ z, constantCoeff (ψ₁ z) = constantCoeff (ψ₂ z)) : ψ₁ = ψ₂ := by
  let _ := t'.toAlgebra
  have hU : Algebra.FormallyUnramified P₀ B' := ht
  have key : ∀ n : ℕ, ∀ z, ψ₁ z - ψ₂ z ∈ orderGeIdeal σ R n := by
    intro n z
    let T := MvPowerSeries σ R ⧸ orderGeIdeal σ R n
    let m : MvPowerSeries σ R →+* T := Ideal.Quotient.mk _
    let _ : Algebra P₀ T := ((m.comp ψ₁).comp t').toAlgebra
    let g₁ : B' →ₐ[P₀] T := { (m.comp ψ₁) with commutes' := fun r => rfl }
    let g₂ : B' →ₐ[P₀] T := { (m.comp ψ₂) with
      commutes' := fun r => by
        show m (ψ₂ (t' r)) = m (ψ₁ (t' r))
        rw [show ψ₂ (t' r) = ψ₁ (t' r) from (RingHom.congr_fun h r).symm] }
    have hN : IsNilpotent ((orderGeIdeal σ R 1).map m) := by
      refine ⟨n, ?_⟩
      rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact orderGeIdeal_one_pow_le σ R n
    have hg : g₁ = g₂ := Algebra.FormallyUnramified.ext _ hN fun x => by
      rw [Ideal.Quotient.eq]
      show m (ψ₁ x) - m (ψ₂ x) ∈ _
      rw [← map_sub]
      refine Ideal.mem_map_of_mem _ fun d hd => ?_
      have hd0 : d = 0 := by
        have : d.degree = 0 := by omega
        exact (Finsupp.degree_eq_zero_iff d).mp this
      rw [hd0, map_sub, sub_eq_zero]
      exact h0 x
    have := congrArg (fun f : B' →ₐ[P₀] T => f z) hg
    exact Ideal.Quotient.eq.mp this
  ext z d
  have := key (d.degree + 1) z d (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

theorem mem_subfield_of_tmul_one_eq_one_tmul {K : Type*} [Field K] (K₀ : Subfield K) (x : K)
    (h : x ⊗ₜ[K₀] (1 : K) = (1 : K) ⊗ₜ[K₀] x) : x ∈ K₀ := by
  by_contra hx
  have hx' : x ∉ (Submodule.span K₀ {(1 : K)} : Submodule K₀ K) := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    apply hx
    rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
    exact c.2
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  have h1 : f 1 = 0 := by
    have : f 1 ∈ (Submodule.span K₀ {(1 : K)}).map f := ⟨1, Submodule.mem_span_singleton_self 1, rfl⟩
    rw [hf0] at this
    simpa using this
  have := congrArg (TensorProduct.lid K₀ K ∘ LinearMap.rTensor K f) h
  simp only [Function.comp, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h1, zero_smul] at this
  apply hf
  rw [Subfield.smul_def, smul_eq_mul, mul_one] at this
  exact_mod_cast this

theorem coeff_mem_subfield_of_formallyUnramified {K P₀ B' σ : Type*} [Field K] [CommRing P₀] [CommRing B'] (K₀ : Subfield K) (t' : P₀ →+* B')
    (ht : t'.FormallyUnramified) (φ : B' →+* MvPowerSeries σ K) (h : ∀ p d, coeff d (φ (t' p)) ∈ K₀)
    (h0 : ∀ z, constantCoeff (φ z) ∈ K₀) (z : B') (d : σ →₀ ℕ) : coeff d (φ z) ∈ K₀ := by
  let j₁ : K →+* TensorProduct K₀ K K := (Algebra.TensorProduct.includeLeft : K →ₐ[K₀] TensorProduct K₀ K K).toRingHom
  let j₂ : K →+* TensorProduct K₀ K K := (Algebra.TensorProduct.includeRight : K →ₐ[K₀] TensorProduct K₀ K K).toRingHom
  have hj : ∀ x ∈ K₀, j₁ x = j₂ x := by
    intro x hx
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (R := K₀) (A := K) (B := K) (⟨x, hx⟩ : K₀)
  have := ringHom_ext_of_formallyUnramified t' ht ((MvPowerSeries.map j₁).comp φ) ((MvPowerSeries.map j₂).comp φ)
    (by
      ext p e
      simp only [RingHom.comp_apply, coeff_map]
      exact hj _ (h p e))
    (fun z => by
      simp only [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
      exact hj _ (by simpa using h0 z))
  have h2 := congrArg (fun f => coeff d (f z)) this
  simp only [RingHom.comp_apply, coeff_map] at h2
  exact mem_subfield_of_tmul_one_eq_one_tmul K₀ _ h2

end Desingularization.SemistableReduction.LevelIdeals.EtaleDescent
