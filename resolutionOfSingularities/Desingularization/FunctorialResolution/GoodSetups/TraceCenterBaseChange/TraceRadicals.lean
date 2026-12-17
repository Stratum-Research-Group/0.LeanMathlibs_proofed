import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.TraceRadicals
open scoped nonZeroDivisors

universe u

section

variable {C C' : Type u} [CommRing C] [CommRing C']

private lemma mem_traceIdeal_of {J : Ideal C} {a : C} (ha : a ∈ J) (y : FractionRing C)
    (hy : ∀ b ∈ J, ∃ c : C, y * algebraMap C (FractionRing C) b = algebraMap C (FractionRing C) c) (x : C)
    (hx : algebraMap C (FractionRing C) x = algebraMap C (FractionRing C) a * y) : x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J :=
  Ideal.subset_span ⟨a, ha, y, hy, hx⟩

private lemma traceIdeal_le {J L : Ideal C}
    (h : ∀ a ∈ J, ∀ y : FractionRing C,
      (∀ b ∈ J, ∃ c : C, y * algebraMap C (FractionRing C) b = algebraMap C (FractionRing C) c) →
      ∀ x : C, algebraMap C (FractionRing C) x = algebraMap C (FractionRing C) a * y → x ∈ L) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J ≤ L :=
  Ideal.span_le.mpr (by rintro x ⟨a, ha, y, hy, hx⟩; exact h a ha y hy x hx)

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceIdeal_bot : _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (⊥ : Ideal C) = ⊥ := by
  refine le_bot_iff.mp (traceIdeal_le fun a ha y _ x hx => ?_)
  rw [Ideal.mem_bot.mp ha, map_zero, zero_mul] at hx
  rw [(map_eq_zero_iff _ (IsFractionRing.injective C (FractionRing C))).mp hx]
  exact zero_mem _

private lemma mem_traceIdeal_of_mul_eq {J : Ideal C} {v a₀ a t : C} (ha₀ : a₀ ∈ C⁰) (hv : ∀ b ∈ J, ∃ c, v * b = a₀ * c)
    (ha : a ∈ J) (ht : a * v = a₀ * t) : t ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J := by
  have hu : IsUnit (algebraMap C (FractionRing C) a₀) := IsLocalization.map_units (FractionRing C) ⟨a₀, ha₀⟩
  set ui : FractionRing C := ↑hu.unit⁻¹ with hui_def
  have hui : algebraMap C (FractionRing C) a₀ * ui = 1 := hu.mul_val_inv
  refine mem_traceIdeal_of ha (algebraMap C (FractionRing C) v * ui) ?_ t ?_
  · intro b hb
    obtain ⟨c, hc⟩ := hv b hb
    refine ⟨c, ?_⟩
    have h1 := congrArg (algebraMap C (FractionRing C)) hc
    rw [map_mul, map_mul] at h1
    linear_combination ui * h1 + (algebraMap C (FractionRing C) c) * hui
  · have h1 := congrArg (algebraMap C (FractionRing C)) ht
    rw [map_mul, map_mul] at h1
    linear_combination (-ui) * h1 + (-algebraMap C (FractionRing C) t) * hui

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.map_mem_nonZeroDivisors_of_flat (ψ : C →+* C') (hψ : ψ.Flat) {r : C} (hr : r ∈ C⁰) : ψ r ∈ C'⁰ := by
  letI := ψ.toAlgebra
  haveI : Module.Flat C C' := hψ
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C') hr
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply hreg
  change r • x = r • (0 : C')
  rw [smul_zero, Algebra.smul_def]
  exact hx

private lemma traceIdeal_map_le_of_flat (ψ : C →+* C') (hψ : ψ.Flat) (J : Ideal C) (hJ : J.FG) {a₀ : C} (ha₀J : a₀ ∈ J)
    (ha₀ : a₀ ∈ C⁰) : _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map ψ) ≤ (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map ψ := by
  classical
  letI := ψ.toAlgebra
  haveI : Module.Flat C C' := hψ
  have hψa₀ : ψ a₀ ∈ C'⁰ := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.map_mem_nonZeroDivisors_of_flat ψ hψ ha₀
  obtain ⟨n, a, hIa⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  have hIa' : J = Ideal.span (Set.range a) := hIa.symm
  have haI : ∀ i, a i ∈ J := fun i => hIa' ▸ Ideal.subset_span ⟨i, rfl⟩
  have hIC : J.map ψ = Ideal.span (Set.range (ψ ∘ a)) := by rw [hIa', Ideal.map_span, Set.range_comp]
  refine traceIdeal_le fun b hb z hz x hx => ?_
  choose c hc using fun i => hz (ψ (a i)) (Ideal.mem_map_of_mem ψ (haI i))
  obtain ⟨w, hw⟩ := hz (ψ a₀) (Ideal.mem_map_of_mem ψ ha₀J)
  have rel : ∀ j, ψ (a j) * w = ψ a₀ * c j := by
    intro j
    apply IsFractionRing.injective C' (FractionRing C')
    simp only [map_mul, ← hw, ← hc]
    ring
  let frel : (Fin n → C) →ₗ[C] C × (Fin n → C) :=
    LinearMap.prod (Fintype.linearCombination C a) (-a₀ • LinearMap.id)
  let xmap : C × (Fin n → C) →ₗ[C] C' :=
    LinearMap.coprod (LinearMap.toSpanSingleton C C' w) (Fintype.linearCombination C c)
  have hcomp : xmap ∘ₗ frel = 0 := by
    refine LinearMap.ext fun e => ?_
    simp only [xmap, frel, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply]
    simp [Fintype.linearCombination_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Algebra.smul_def, map_mul]
    change ψ (e j) * ψ (a j) * w + -(ψ a₀ * ψ (e j) * c j) = 0
    linear_combination (ψ (e j)) * rel j
  obtain ⟨k, α, Y, hxy, hα⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hcomp
  set v0 := α ((1 : C), (0 : Fin n → C)) with hv0
  have hwY : Y v0 = w := by
    have := LinearMap.congr_fun hxy ((1 : C), (0 : Fin n → C))
    simp only [xmap, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, one_smul, map_zero, add_zero,
      LinearMap.comp_apply] at this
    exact this.symm
  have hrel2 : ∀ j m, a j * v0 m = a₀ * α ((0 : C), Pi.single j 1) m := by
    intro j m
    have h1 : frel (Pi.single j 1) =
        a j • ((1 : C), (0 : Fin n → C)) - a₀ • ((0 : C), (Pi.single j (1 : C) : Fin n → C)) := by
      ext l
      · simp [frel, Fintype.linearCombination_apply_single]
      · simp [frel]
    have h2 := LinearMap.congr_fun hα (Pi.single j 1)
    rw [LinearMap.comp_apply, h1, map_sub, map_smul, map_smul, LinearMap.zero_apply] at h2
    have h3 := congrArg (fun g : Fin k →₀ C => g m) h2
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h3
    exact sub_eq_zero.mp h3
  have hv : ∀ m, ∀ b ∈ J, ∃ c', v0 m * b = a₀ * c' := by
    intro m b hb
    rw [hIa'] at hb
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hb
    refine ⟨∑ l, d l * α ((0 : C), Pi.single l 1) m, ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination (d l) * hrel2 l m
  have hβI : ∀ j m, α ((0 : C), Pi.single j 1) m ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J := fun j m =>
    mem_traceIdeal_of_mul_eq ha₀ (hv m) (haI j) (hrel2 j m)
  have hYsum : ∀ u : Fin k →₀ C, Y u = ∑ m, ψ (u m) * Y (Finsupp.single m 1) := by
    intro u
    conv_lhs => rw [← Finsupp.univ_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def]
    rfl
  have hci : ∀ i, c i ∈ (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map ψ := by
    intro i
    have : c i = ∑ m, ψ (α ((0 : C), Pi.single i 1) m) * Y (Finsupp.single m 1) := by
      apply (mul_cancel_left_mem_nonZeroDivisors hψa₀).mp
      rw [← rel i, ← hwY, hYsum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hrel2 i m]
    rw [this]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ψ (hβI i m))
  rw [hIC] at hb
  obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C').mp hb
  have : x = ∑ i, e i * c i := by
    apply IsFractionRing.injective C' (FractionRing C')
    rw [hx, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, map_mul, map_mul, Function.comp_apply, mul_assoc, mul_comm (algebraMap _ _ (ψ (a i))), hc]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hci i)

private lemma map_traceIdeal_le (ψ : C →+* C') (hψ : ψ.Flat) (J : Ideal C) : (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map ψ ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map ψ) := by
  have hM : C⁰ ≤ C'⁰.comap ψ := fun r hr => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.map_mem_nonZeroDivisors_of_flat ψ hψ hr
  set φ : FractionRing C →+* FractionRing C' := IsLocalization.map (FractionRing C') ψ hM
  have hφa : ∀ b, φ (algebraMap C (FractionRing C) b) = algebraMap C' (FractionRing C') (ψ b) :=
    fun b => IsLocalization.map_eq hM b
  rw [Ideal.map_le_iff_le_comap]
  refine traceIdeal_le fun a ha y hy x hx => ?_
  rw [Ideal.mem_comap]
  refine mem_traceIdeal_of (Ideal.mem_map_of_mem ψ ha) (φ y) ?_ (ψ x) ?_
  · intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨b0, hb0, rfl⟩ := hb
      obtain ⟨c, hc⟩ := hy b0 hb0
      exact ⟨ψ c, by rw [← hφa, ← hφa, ← map_mul, hc]⟩
    | zero => exact ⟨0, by simp⟩
    | add b₁ b₂ _ _ h₁ h₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁
      obtain ⟨c₂, hc₂⟩ := h₂
      exact ⟨c₁ + c₂, by rw [map_add, mul_add, hc₁, hc₂, map_add]⟩
    | smul r b _ h =>
      obtain ⟨c, hc⟩ := h
      exact ⟨r * c, by rw [smul_eq_mul, map_mul, mul_left_comm, hc, map_mul]⟩
  · rw [← hφa, hx, map_mul, hφa]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceIdeal_map_of_flat (ψ : C →+* C') (hψ : ψ.Flat) (J : Ideal C) (hJ : J.FG)
    (h0 : J = ⊥ ∨ ∃ a ∈ J, a ∈ C⁰) : _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map ψ) = (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map ψ := by
  rcases h0 with h0 | ⟨a₀, ha₀J, ha₀⟩
  · rw [h0, Ideal.map_bot, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceIdeal_bot, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceIdeal_bot, Ideal.map_bot]
  · exact le_antisymm (traceIdeal_map_le_of_flat ψ hψ J hJ ha₀J ha₀) (map_traceIdeal_le ψ hψ J)

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.TraceRadicals
