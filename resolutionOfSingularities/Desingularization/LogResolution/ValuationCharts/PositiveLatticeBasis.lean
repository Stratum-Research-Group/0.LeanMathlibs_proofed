import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.PositiveLatticeBasis
open Desingularization.LogResolution.LocalMonomialization

variable {ι : Type} [Fintype ι]

noncomputable def weightedSumLinear (g : ι → ℝ) : (ι → ℤ) →ₗ[ℤ] ℝ :=
  ∑ i, (LinearMap.proj i : (ι → ℤ) →ₗ[ℤ] ℤ).smulRight (g i)

theorem weightedSumLinear_apply (g : ι → ℝ) (a : ι → ℤ) : weightedSumLinear g a = ∑ i, (a i : ℝ) * g i := by
  simp [weightedSumLinear, zsmul_eq_mul]

theorem sum_equivFun_mul_coe_eq {Q : Submodule ℤ ℝ} {n : ℕ} (β : Module.Basis (Fin n) ℤ Q) (q : Q) :
    ∑ j, (β.equivFun q j : ℝ) * (β j : ℝ) = (q : ℝ) := by
  calc ∑ j, (β.equivFun q j : ℝ) * (β j : ℝ) = ((∑ j, β.equivFun q j • β j : Q) : ℝ) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul, zsmul_eq_mul]
    _ = q := by rw [β.sum_equivFun]

end Desingularization.LogResolution.LocalUniformizationCharts.PositiveLatticeBasis

namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.PositiveLatticeBasis

theorem existsPositiveLatticeBasis_of_perronPositiveBasis (h : Desingularization.LogResolution.LocalMonomialization.PerronPositiveBasis) : ExistsPositiveLatticeBasis := by
  intro m g S hS
  classical
  let φ := weightedSumLinear g
  let Q := LinearMap.range φ
  have : Module.Finite ℤ Q := inferInstance
  have : Module.Free ℤ Q := inferInstance
  let βQ := Module.finBasis ℤ Q
  let φ' : (Fin m → ℤ) →ₗ[ℤ] Q := φ.rangeRestrict
  have hφ' : ∀ a, (φ' a : ℝ) = weightedSumLinear g a := fun a => rfl
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property φ' (LinearMap.id)
    (LinearMap.surjective_rangeRestrict φ)
  have hsec' : ∀ q, φ' (sec q) = q := fun q => LinearMap.congr_fun hsec q
  obtain ⟨c, κ⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) (LinearMap.ker φ)
  let h0 : Fin (Module.finrank ℤ Q) → ℝ := fun j => (βQ j : ℝ)
  have hli0 : LinearIndependent ℤ h0 :=
    βQ.linearIndependent.map' Q.subtype (Submodule.ker_subtype Q)
  obtain ⟨b', hpos', hcoord'⟩ := h _ h0 hli0 (S.image fun a => βQ.equivFun (φ' a)) (by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    rw [sum_equivFun_mul_coe_eq βQ (φ' a), hφ', weightedSumLinear_apply]
    exact hS a ha)
  let β' : Module.Basis (Fin (Module.finrank ℤ Q)) ℤ Q := b'.map βQ.equivFun.symm
  have hβ'v : ∀ j, (β' j : ℝ) = ∑ i, (b' j i : ℝ) * h0 i := by
    intro j
    have hb : βQ.equivFun (β' j) = b' j := by
      show βQ.equivFun (βQ.equivFun.symm (b' j)) = b' j
      exact LinearEquiv.apply_symm_apply _ _
    rw [← sum_equivFun_mul_coe_eq βQ (β' j), hb]
  have hβ'r : ∀ q j, β'.repr q j = b'.repr (βQ.equivFun q) j := fun q j => rfl
  let f : (Q × LinearMap.ker φ) →ₗ[ℤ] (Fin m → ℤ) := sec.coprod (LinearMap.ker φ).subtype
  have hker : ∀ a, a - sec (φ' a) ∈ LinearMap.ker φ := by
    intro a
    rw [LinearMap.mem_ker, map_sub]
    have := congrArg Subtype.val (hsec' (φ' a))
    rw [hφ', hφ'] at this
    rw [sub_eq_zero]
    exact this.symm
  let g' : (Fin m → ℤ) →ₗ[ℤ] (Q × LinearMap.ker φ) :=
    φ'.prod (LinearMap.codRestrict (LinearMap.ker φ) (LinearMap.id - sec ∘ₗ φ') hker)
  have hφk : ∀ x : LinearMap.ker φ, φ' x = 0 := fun x => Subtype.ext (by
    rw [hφ']; exact x.2)
  let E : (Q × LinearMap.ker φ) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofLinear f g'
    (by ext a : 1; simp [f, g'])
    (by
      apply LinearMap.ext
      rintro ⟨q, x⟩
      apply Prod.ext
      · simp [f, g', hsec', hφk]
      · apply Subtype.ext
        simp [f, g', hsec', hφk])
  let B := (β'.prod κ).map E
  have hBl : ∀ j, B (Sum.inl j) = sec (β' j) := fun j => by simp [B, E, f]
  have hBr : ∀ l, B (Sum.inr l) = (κ l : Fin m → ℤ) := fun l => by simp [B, E, f]
  have hBrepr : ∀ a j, B.repr a (Sum.inl j) = β'.repr (φ' a) j := fun a j => by simp [B, E, g']
  have hvl : ∀ j, ∑ i, (B (.inl j) i : ℝ) * g i = (β' j : ℝ) := fun j => by
    rw [← weightedSumLinear_apply, hBl, ← hφ', hsec']
  refine ⟨Module.finrank ℤ Q, c, B, ?_, ?_, ?_, ?_, ?_⟩
  · have := Module.finrank_eq_card_basis B
    simp at this
    omega
  · have : (fun j => ∑ i, (B (.inl j) i : ℝ) * g i) = Q.subtype ∘ β' := funext fun j => hvl j
    rw [this]
    exact β'.linearIndependent.map' Q.subtype (Submodule.ker_subtype Q)
  · intro j
    rw [hvl, hβ'v]
    exact hpos' j
  · intro l
    rw [← weightedSumLinear_apply, hBr]
    exact (κ l).2
  · intro a ha j
    rw [hBrepr, hβ'r]
    exact hcoord' _ (Finset.mem_image_of_mem _ ha) j

namespace PositiveLatticeBasis

variable {ι : Type} [Fintype ι]

theorem laurentMonomial_sum {κ : Type} {Ω : Type u} [Field Ω] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (s : Finset κ)
    (A : κ → ι → ℤ) : laurentMonomial u (∑ j ∈ s, A j) = ∏ j ∈ s, laurentMonomial u (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

theorem existsPositiveLatticeBasis_fintype (h : ExistsPositiveLatticeBasis) (g : ι → ℝ) (S : Finset (ι → ℤ))
    (hS : ∀ a ∈ S, 0 < weightedSumLinear g a) :
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      LinearIndependent ℤ (fun j : Fin r => weightedSumLinear g (b (.inl j))) ∧ (∀ j, 0 < weightedSumLinear g (b (.inl j))) ∧
      (∀ l, weightedSumLinear g (b (.inr l)) = 0) ∧ ∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j) := by
  classical
  let e := Fintype.equivFin ι
  let T : (ι → ℤ) ≃ₗ[ℤ] (Fin (Fintype.card ι) → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ e.symm
  have hT : ∀ a, weightedSumLinear g a = weightedSumLinear (g ∘ e.symm) (T a) := by
    intro a
    rw [weightedSumLinear_apply, weightedSumLinear_apply]
    exact (Equiv.sum_comp e.symm (fun i => (a i : ℝ) * g i)).symm
  obtain ⟨r, c, b, hrc, hli, hpos, hz, hSp⟩ := h _ (g ∘ e.symm) (S.image T) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [← weightedSumLinear_apply, ← hT]
    exact hS a ha)
  have hv : ∀ x, weightedSumLinear g (T.symm x) = ∑ i, (x i : ℝ) * (g ∘ e.symm) i := fun x => by
    rw [hT, LinearEquiv.apply_symm_apply, weightedSumLinear_apply]
  refine ⟨r, c, b.map T.symm, hrc, ?_, fun j => ?_, fun l => ?_, fun a ha j => ?_⟩
  · simpa only [Module.Basis.map_apply, hv] using hli
  · simpa only [Module.Basis.map_apply, hv] using hpos j
  · simpa only [Module.Basis.map_apply, hv] using hz l
  · rw [Module.Basis.map_repr]
    exact hSp _ (Finset.mem_image_of_mem _ ha) j

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_laurentMonomial {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (a : ι → ℤ) :
    (w (laurentMonomial u a) : ℝ) = Real.exp (-(weightedSumLinear (fun i => -Real.log (w (u i))) a)) := by
  have hpos : ∀ i, 0 < (w (u i) : ℝ) := fun i =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hu i)))
  rw [laurentMonomial, map_prod, NNReal.coe_prod, weightedSumLinear_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, NNReal.coe_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (hpos i)]
  congr 1
  ring

theorem valuation_laurentMonomial_lt_one_iff {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (a : ι → ℤ) :
    w (laurentMonomial u a) < 1 ↔ 0 < weightedSumLinear (fun i => -Real.log (w (u i))) a := by
  rw [← NNReal.coe_lt_coe, valuation_laurentMonomial hu, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]

theorem valuation_laurentMonomial_eq_one_iff {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (a : ι → ℤ) :
    w (laurentMonomial u a) = 1 ↔ weightedSumLinear (fun i => -Real.log (w (u i))) a = 0 := by
  rw [← NNReal.coe_inj, valuation_laurentMonomial hu, NNReal.coe_one, Real.exp_eq_one_iff, neg_eq_zero]

end PositiveLatticeBasis

theorem existsMonomialBasis_of_existsPositiveLatticeBasis {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} (h : ExistsPositiveLatticeBasis) :
    ExistsMonomialBasis Ω w := by
  intro ι _ u hu S hS
  classical
  let g : ι → ℝ := fun i => -Real.log (w (u i))
  obtain ⟨r, c, b, hrc, hli, hpos, hz, hSp⟩ :=
    existsPositiveLatticeBasis_fintype h g S (fun a ha => (valuation_laurentMonomial_lt_one_iff hu a).1 (hS a ha))
  have hval0 : ∀ a, weightedSumLinear g a = 0 → ∀ j, b.repr a (.inl j) = 0 := by
    intro a ha j
    have hsum : weightedSumLinear g a = ∑ j, b.repr a (.inl j) • weightedSumLinear g (b (.inl j)) := by
      conv_lhs => rw [← b.sum_repr a]
      rw [map_sum, Fintype.sum_sum_type]
      simp only [map_smul, hz, smul_zero, Finset.sum_const_zero, add_zero]
    rw [ha] at hsum
    exact Fintype.linearIndependent_iff.1 hli (fun j => b.repr a (.inl j)) hsum.symm j
  refine ⟨r, c, b, hrc, ⟨fun j => laurentMonomial_ne_zero hu _, ?_⟩, fun j => (valuation_laurentMonomial_lt_one_iff hu _).2 (hpos j),
    fun l => (valuation_laurentMonomial_eq_one_iff hu _).2 (hz l), hSp, fun a ha => hval0 a ((valuation_laurentMonomial_eq_one_iff hu a).1 ha), ?_⟩
  · intro a ha
    have h1 : w (laurentMonomial u (∑ j, a j • b (.inl j))) = 1 := by
      rw [laurentMonomial_sum hu, map_prod, ← ha]
      exact Finset.prod_congr rfl fun j _ => by rw [laurentMonomial_zsmul, map_zpow₀]
    have h2 := (valuation_laurentMonomial_eq_one_iff hu _).1 h1
    rw [map_sum] at h2
    simp only [map_zsmul] at h2
    exact funext (Fintype.linearIndependent_iff.1 hli a h2)
  · intro a
    show laurentMonomial u a = ∏ j, laurentMonomial u (b j) ^ b.repr a j
    conv_lhs => rw [← b.sum_repr a]
    rw [laurentMonomial_sum hu]
    exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul _ _

end Desingularization.LogResolution.LocalUniformizationCharts
