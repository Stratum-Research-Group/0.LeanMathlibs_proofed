import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
open MvPowerSeries Filter Topology Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsolatedZeroVanishingIdeal

variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω}

theorem memSubstSeries_of_memIntegralSubstSeries {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (h : MemIntegralSubstSeries F₁ f) : MemSubstSeries F₁ f := ⟨1, f, h, (one_smul _ _).symm⟩

theorem memSubstSeries_C (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (c : Ω) : MemSubstSeries F₁ (C c : MvPowerSeries (Fin a) Ω) :=
  ⟨c, C 1, (hC a).1 1 (by simp), by rw [map_one, smul_eq_C_mul, mul_one]⟩

def vanishingIdeal (hS : SubstSeriesIsSubring F₁) (hE : EvalSummableRingHom F₁) {a : ℕ} {z : Fin a → Ω} (hz : z ∈ OpenUnitPolydisc a) : Ideal (substSeries F₁ hS a) where
  carrier := {f | eval (f : MvPowerSeries (Fin a) Ω) z = 0}
  zero_mem' := by
    have := (hE a z hz).2.2.2.1 0
    simpa using this
  add_mem' := fun {f g} hf hg => by
    have := ((hE a z hz).2.2.1 _ _ f.2 g.2).1
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    rw [Subring.coe_add, this, hf, hg, add_zero]
  smul_mem' := fun c f hf => by
    have := ((hE a z hz).2.2.1 _ _ c.2 f.2).2
    simp only [Set.mem_setOf_eq, smul_eq_mul] at hf ⊢
    rw [Subring.coe_mul, this, hf, mul_zero]

theorem linearForm_single_one {a : ℕ} (j : Fin a) (z : Fin a → Ω) :
    linearForm (fun i => (((Pi.single j (1 : F₁) : Fin a → F₁) i : F₁) : Ω)) z = z j := by
  classical
  unfold linearForm
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem false_of_isIsolatedZero_of_tendsto_norm_one (hT : SubstSeriesZeroLocusHasDimProperties F₁) {a : ℕ} (i₀ b₀ : Fin a) (Ps : Set (MvPowerSeries (Fin a) Ω))
    (hPs : ∀ f ∈ Ps, MemSubstSeries F₁ f) (Q : ℕ → Fin a → Ω)
    (hiso : ∀ ν, IsIsolatedZero (Ps ∪ {X i₀ - C (Q ν i₀)}) (Q ν)) (h0 : ∀ ν, Q ν i₀ ≠ 0) (hb0 : ∀ ν, Q ν b₀ ≠ 0)
    (hlo : Tendsto (fun ν => ‖Q ν b₀‖) atTop (𝓝 1)) (hhi : ∀ ν, ‖Q ν b₀‖ ≤ ‖Q ν i₀‖ ^ ν) : False := by
  classical
  obtain ⟨hS, hB, hM, hZ, hTwo, -, -, h2, h3⟩ := hT
  have hC := hB.1
  have hE := hB.2.2.1
  have hD : ∀ ν, Q ν ∈ OpenUnitPolydisc a := fun ν => (hiso ν).1.1
  let I : Ideal (substSeries F₁ hS a) := Ideal.span {x | (x : MvPowerSeries (Fin a) Ω) ∈ Ps}
  have hQI : ∀ ν, Q ν ∈ idealZeroLocus hS I := fun ν => by
    refine ⟨hD ν, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have : I ≤ vanishingIdeal hS hE (hD ν) := Ideal.span_le.2 fun y hy => (hiso ν).1.2 _ (Or.inl hy)
    exact this hx
  obtain ⟨P, hP, hU⟩ := hZ a I
  have hex : ∀ ν, ∃ q : P, Q ν ∈ idealZeroLocus hS q.1 := fun ν => by
    have := hQI ν
    rw [hU] at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨q, hq, h⟩ := this
    exact ⟨⟨q, hq⟩, h⟩
  choose qf hqf using hex
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber qf
  have hinf : (setOf fun ν => qf ν = q).Infinite := Set.infinite_coe_iff.1 hq
  let φ : ℕ → ℕ := Nat.nth fun ν => qf ν = q
  have hφ : StrictMono φ := Nat.nth_strictMono hinf
  have hzq : ∀ n, Q (φ n) ∈ idealZeroLocus hS q.1 := fun n => by
    have h := Nat.nth_mem_of_infinite hinf n
    have := hqf (φ n)
    rwa [show qf (φ n) = q from h] at this
  obtain ⟨hqp, hIq⟩ := hP q.1 q.2
  have hb : Tendsto (fun n => ‖Q (φ n) b₀‖) atTop (𝓝 1) := hlo.comp hφ.tendsto_atTop
  obtain ⟨d, hd⟩ := hM.2.1 a q.1 hqp
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · have hmax := hM.2.2.2.1 a q.1 hqp hd
      have hlt : ‖Q (φ 0) b₀‖ < 1 := hD _ b₀
      obtain ⟨n, hn⟩ := (hb.eventually (lt_mem_nhds hlt)).exists
      refine hTwo a q.1 _ _ hqp (hzq 0) (hzq n) (fun h => ?_) hmax
      rw [← h] at hn
      exact lt_irrefl _ hn
    · have hle : ∀ n, 1 ≤ n → ‖Q (φ n) b₀‖ ≤ ‖Q (φ n) i₀‖ := fun n hn =>
        (hhi _).trans (pow_le_of_le_one (norm_nonneg _) (hD _ i₀).le (by have := hφ.id_le n; simp at this; omega))
      have hi : Tendsto (fun n => ‖Q (φ n) i₀‖) atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
          ((eventually_ge_atTop 1).mono hle) (Eventually.of_forall fun n => (hD _ i₀).le)
      obtain ⟨Cc, hCc⟩ := h3 a q.1 hqp hd (Pi.single i₀ 1) (Pi.single b₀ 1) (fun n => Q (φ n)) hzq
        (fun n => by rw [linearForm_single_one]; exact h0 _) (fun n => by rw [linearForm_single_one]; exact hb0 _)
        (by simpa only [linearForm_single_one] using hi) (by simpa only [linearForm_single_one] using hb)
      simp only [linearForm_single_one] at hCc
      obtain ⟨N, hN⟩ := exists_nat_gt Cc
      obtain ⟨n, hn, hnN⟩ := (hCc.and (eventually_ge_atTop N)).exists
      have hi0 : 0 < ‖Q (φ n) i₀‖ := norm_pos_iff.2 (h0 _)
      have hneg : Real.log ‖Q (φ n) i₀‖ < 0 := Real.log_neg hi0 (hD _ i₀)
      have hl : Real.log ‖Q (φ n) b₀‖ ≤ (φ n : ℝ) * Real.log ‖Q (φ n) i₀‖ := by
        rw [← Real.log_pow]
        exact Real.log_le_log (norm_pos_iff.2 (hb0 _)) (hhi _)
      have hr : (φ n : ℝ) ≤ Real.log ‖Q (φ n) b₀‖ / Real.log ‖Q (φ n) i₀‖ := by
        rw [le_div_iff_of_neg hneg]; exact hl
      have h1 : (N : ℝ) ≤ φ n := by exact_mod_cast hnN.trans (hφ.id_le n)
      linarith
  · have hh : MemSubstSeries F₁ (X i₀ - C (Q (φ 0) i₀) : MvPowerSeries (Fin a) Ω) :=
      (substSeries F₁ hS a).sub_mem (memSubstSeries_of_memIntegralSubstSeries ((hC a).2.2 i₀)) (memSubstSeries_C hC _)
    have hz0 := (hiso (φ 0)).1.2 _ (Or.inr rfl)
    refine h2 a q.1 d hqp hd hd2 ⟨_, hh⟩ (Q (φ 0)) (hzq 0) hz0 ⟨⟨hD _, ?_⟩, ?_⟩
    · rintro f (hf | rfl)
      · exact (hzq 0).2 f hf
      · exact hz0
    · obtain ⟨δ, hδ, hi⟩ := (hiso (φ 0)).2
      refine ⟨δ, hδ, fun z' hz' hc => hi z' ⟨hz'.1, ?_⟩ hc⟩
      rintro f (hf | rfl)
      · exact hz'.2 f (Or.inl ⟨⟨f, hPs f hf⟩, hIq (Ideal.subset_span hf), rfl⟩)
      · exact hz'.2 _ (Or.inr rfl)

theorem false_of_isIsolatedZero_of_one_sub_inv_le_norm (hT : SubstSeriesZeroLocusHasDimProperties F₁) {a : ℕ} (i₀ b₀ : Fin a) (Ps : Set (MvPowerSeries (Fin a) Ω))
    (hPs : ∀ f ∈ Ps, MemSubstSeries F₁ f) (Q : ℕ → Fin a → Ω)
    (hiso : ∀ ν, IsIsolatedZero (Ps ∪ {X i₀ - C (Q ν i₀)}) (Q ν)) (h0 : ∀ ν, Q ν i₀ ≠ 0)
    (hlo : ∀ ν : ℕ, 1 - 1 / ((ν : ℝ) + 2) ≤ ‖Q ν b₀‖) (hhi : ∀ ν, ‖Q ν b₀‖ ≤ ‖Q ν i₀‖ ^ ν) : False := by
  refine false_of_isIsolatedZero_of_tendsto_norm_one hT i₀ b₀ Ps hPs Q hiso h0 (fun ν h => ?_) ?_ hhi
  · have h1 := hlo ν
    rw [h, norm_zero] at h1
    have h2 : 1 / ((ν : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν; linarith)
    linarith
  · have h1 : Tendsto (fun ν : ℕ => 1 / ((ν : ℝ) + 2)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun ν : ℕ => 1 - 1 / ((ν : ℝ) + 2)) atTop (𝓝 1) := by simpa using h1.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds hlo fun ν => ((hiso ν).1.1 b₀).le

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IsolatedZeroVanishingIdeal
