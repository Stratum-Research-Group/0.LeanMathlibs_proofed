import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
namespace Desingularization.FunctorialResolution.SquareRootCharts.TraceIdeals
universe u

section

section

variable {B : Type u} [CommRing B] [IsDomain B]

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of {I : Ideal B} {a : B} (ha : a ∈ I) (y : FractionRing B)
    (hy : ∀ b ∈ I, ∃ c : B, y * algebraMap B (FractionRing B) b = algebraMap B (FractionRing B) c) (x : B)
    (hx : algebraMap B (FractionRing B) x = algebraMap B (FractionRing B) a * y) : x ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I :=
  Ideal.subset_span ⟨a, ha, y, hy, hx⟩

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_le {I J : Ideal B}
    (h : ∀ a ∈ I, ∀ y : FractionRing B,
      (∀ b ∈ I, ∃ c : B, y * algebraMap B (FractionRing B) b = algebraMap B (FractionRing B) c) →
      ∀ x : B, algebraMap B (FractionRing B) x = algebraMap B (FractionRing B) a * y → x ∈ J) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I ≤ J :=
  Ideal.span_le.mpr (by rintro x ⟨a, ha, y, hy, hx⟩; exact h a ha y hy x hx)

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of_mul_eq {I : Ideal B} {v a₀ a t : B} (ha₀ : a₀ ≠ 0) (hv : ∀ b ∈ I, ∃ c, v * b = a₀ * c)
    (ha : a ∈ I) (ht : a * v = a₀ * t) : t ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I := by
  have hne : algebraMap B (FractionRing B) a₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr ha₀
  refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of ha (algebraMap B (FractionRing B) v / algebraMap B (FractionRing B) a₀) ?_ t ?_
  · intro b hb
    obtain ⟨c, hc⟩ := hv b hb
    refine ⟨c, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hne, ← map_mul, hc, map_mul, mul_comm]
  · rw [eq_comm, ← mul_div_assoc, div_eq_iff hne, ← map_mul, ht, map_mul, mul_comm]

end

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_map_of_flat : _root_.Desingularization.FunctorialResolution.SquareRootCharts.TraceIdealCommutesWithFlatBaseChange.{u} := by
  classical
  intro B C _ _ _ _ _ _ _ hinj I
  set f := algebraMap B C with hf
  have hφ : Function.Injective ((algebraMap C (FractionRing C)).comp f) :=
    (IsFractionRing.injective C (FractionRing C)).comp hinj
  set φ : FractionRing B →+* FractionRing C := IsFractionRing.lift hφ
  have hφa : ∀ b, φ (algebraMap B (FractionRing B) b) = algebraMap C (FractionRing C) (f b) :=
    fun b => IsFractionRing.lift_algebraMap hφ b
  apply le_antisymm
  · obtain ⟨n, a, hIa⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
    by_cases hI : I = ⊥
    · subst hI
      rw [Ideal.map_bot]
      refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_le fun x hx y _ b hb => ?_
      rw [Ideal.mem_bot.mp hx, map_zero, zero_mul] at hb
      rw [(map_eq_zero_iff _ (IsFractionRing.injective C (FractionRing C))).mp hb]
      exact zero_mem _
    obtain ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      rw [← hIa, Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact h i
    have hIa' : I = Ideal.span (Set.range a) := hIa.symm
    have haI : ∀ i, a i ∈ I := fun i => hIa' ▸ Ideal.subset_span ⟨i, rfl⟩
    have hIC : I.map f = Ideal.span (Set.range (f ∘ a)) := by rw [hIa', Ideal.map_span, Set.range_comp]
    have hfa0 : f (a i0) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hi0
    refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_le fun b hb z hz x hx => ?_
    choose c hc using fun i => hz (f (a i)) (Ideal.mem_map_of_mem f (haI i))
    set w := c i0 with hw
    have rel : ∀ j, f (a j) * w = f (a i0) * c j := by
      intro j
      apply IsFractionRing.injective C (FractionRing C)
      simp only [map_mul, hw, ← hc]
      ring
    let frel : (Fin n → B) →ₗ[B] B × (Fin n → B) :=
      LinearMap.prod (Fintype.linearCombination B a) (-(a i0) • LinearMap.id)
    let xmap : B × (Fin n → B) →ₗ[B] C :=
      LinearMap.coprod (LinearMap.toSpanSingleton B C w) (Fintype.linearCombination B c)
    have hcomp : xmap ∘ₗ frel = 0 := by
      refine LinearMap.ext fun e => ?_
      simp only [xmap, frel, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply]
      simp [Fintype.linearCombination_apply]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Algebra.smul_def, ← hf, map_mul]
      linear_combination (f (e j)) * rel j
    obtain ⟨k, α, Y, hxy, hα⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hcomp
    set v0 := α ((1 : B), (0 : Fin n → B)) with hv0
    have hwY : Y v0 = w := by
      have := LinearMap.congr_fun hxy ((1 : B), (0 : Fin n → B))
      simp only [xmap, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, one_smul, map_zero, add_zero,
        LinearMap.comp_apply] at this
      exact this.symm
    have hrel2 : ∀ j m, a j * v0 m = a i0 * α ((0 : B), Pi.single j 1) m := by
      intro j m
      have h1 : frel (Pi.single j 1) =
          a j • ((1 : B), (0 : Fin n → B)) - a i0 • ((0 : B), (Pi.single j (1 : B) : Fin n → B)) := by
        ext l
        · simp [frel, Fintype.linearCombination_apply_single]
        · simp [frel]
      have h2 := LinearMap.congr_fun hα (Pi.single j 1)
      rw [LinearMap.comp_apply, h1, map_sub, map_smul, map_smul, LinearMap.zero_apply] at h2
      have h3 := congrArg (fun g : Fin k →₀ B => g m) h2
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply] at h3
      exact sub_eq_zero.mp h3
    have hv : ∀ m, ∀ b ∈ I, ∃ c', v0 m * b = a i0 * c' := by
      intro m b hb
      rw [hIa'] at hb
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hb
      refine ⟨∑ l, d l * α ((0 : B), Pi.single l 1) m, ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      linear_combination (d l) * hrel2 l m
    have hβI : ∀ j m, α ((0 : B), Pi.single j 1) m ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I :=
      fun j m => _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of_mul_eq hi0 (hv m) (haI j) (hrel2 j m)
    have hYsum : ∀ u : Fin k →₀ B, Y u = ∑ m, f (u m) * Y (Finsupp.single m 1) := by
      intro u
      conv_lhs => rw [← Finsupp.univ_sum_single u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def]
    have hci : ∀ i, c i ∈ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal I).map f := by
      intro i
      have : c i = ∑ m, f (α ((0 : B), Pi.single i 1) m) * Y (Finsupp.single m 1) := by
        apply mul_left_cancel₀ hfa0
        rw [← rel i, ← hwY, hYsum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hrel2 i m]
      rw [this]
      exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (hβI i m))
    rw [hIC] at hb
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hb
    have : x = ∑ i, e i * c i := by
      apply IsFractionRing.injective C (FractionRing C)
      rw [hx, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, map_mul, map_mul, Function.comp_apply, mul_assoc, mul_comm (algebraMap _ _ (f (a i))), hc]
    rw [this]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hci i)
  · rw [Ideal.map_le_iff_le_comap]
    refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal_le fun a ha y hy x hx => ?_
    rw [Ideal.mem_comap]
    refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of (Ideal.mem_map_of_mem f ha) (φ y) ?_ (f x) ?_
    · intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨b0, hb0, rfl⟩ := hb
        obtain ⟨c, hc⟩ := hy b0 hb0
        exact ⟨f c, by rw [← hφa, ← hφa, ← map_mul, hc]⟩
      | zero => exact ⟨0, by simp⟩
      | add b₁ b₂ _ _ h₁ h₂ =>
        obtain ⟨c₁, hc₁⟩ := h₁
        obtain ⟨c₂, hc₂⟩ := h₂
        exact ⟨c₁ + c₂, by rw [map_add, mul_add, hc₁, hc₂, map_add]⟩
      | smul r b _ h =>
        obtain ⟨c, hc⟩ := h
        exact ⟨r * c, by rw [smul_eq_mul, map_mul, mul_left_comm, hc, map_mul]⟩
    · rw [← hφa, hx, map_mul, hφa]

end

end Desingularization.FunctorialResolution.SquareRootCharts.TraceIdeals
