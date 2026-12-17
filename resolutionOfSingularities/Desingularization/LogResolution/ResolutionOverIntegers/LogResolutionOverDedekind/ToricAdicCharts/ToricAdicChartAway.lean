import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdicCompletionAway
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

set_option maxHeartbeats 1200000 in
theorem nonempty_toricAdicChart_away (C : ToricAdicChart p A Q e α β) {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    Nonempty (ToricAdicChart p (away A f) Q e α β) := by
  classical
  letI := awayAlgebra A f
  haveI := isLocalization_away hf h0
  have hle := le_away A f
  set fA : A := ⟨f, hf⟩ with hfA
  obtain ⟨ft, hft⟩ := Ideal.Quotient.mk_surjective (C.O.ι fA)
  obtain ⟨T'', hα, hg, hχ, hy⟩ := exists_toricAdicChartPair_adicCompletion C.T ft
  have hFF := boundaryEquation_eq C.T ft T'' hα hg hχ
  have hχα := uniformizerCharacter_eq C.T ft T'' hα hχ
  let qφ : C.S ⧸ Ideal.span {C.T.boundaryEquation} →+* AdicCompletion (completionIdealAway C.T ft) (Localization.Away ft) ⧸ Ideal.span {T''.boundaryEquation} :=
    Ideal.quotientMap _ (toAdicCompletionAway C.T ft) (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Ideal.mem_comap, ← hFF]; exact Ideal.mem_span_singleton_self _)
  have hqφ : ∀ s, qφ (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (toAdicCompletionAway C.T ft s) := fun s => Ideal.quotientMap_mk
  let g0 : A →+* _ := qφ.comp C.O.ι
  have hg0f : g0 fA = Ideal.Quotient.mk _ (toAdicCompletionAway C.T ft ft) := by
    show qφ (C.O.ι fA) = _; rw [← hft, hqφ]
  have hu : IsUnit (g0 fA) := by
    rw [hg0f, toAdicCompletionAway_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit ft).map
      (algebraMap (Localization.Away ft) (AdicCompletion (completionIdealAway C.T ft) (Localization.Away ft)))).map _
  let ι' : away A f →+* _ := IsLocalization.Away.lift fA hu
  have hι'A : ∀ a : A, ι' (algebraMap A (away A f) a) = g0 a := IsLocalization.Away.lift_eq fA hu
  have hιe : ∀ (x : K) (hxA : x ∈ A), ι' ⟨x, hle hxA⟩ = qφ (C.O.ι ⟨x, hxA⟩) := fun x hxA => hι'A ⟨x, hxA⟩
  have hechi : ∀ q : Q, ι' ⟨unitMonomial e q, hle (C.emem q q.2)⟩ = Ideal.Quotient.mk _ (T''.χ (Multiplicative.ofAdd q)) := by
    intro q; rw [hιe _ (C.emem q q.2), C.echi q, hqφ, hχ]
  have hey : ∀ i, ι' ⟨C.y i, hle (C.ymem i)⟩ = Ideal.Quotient.mk _ (T''.y i) := by
    intro i; rw [hιe _ (C.ymem i), C.ey i, hqφ, hy]
  have hTα : C.T.α = ⟨α, C.αmem⟩ := Subtype.ext C.hα
  have hια : ι' ⟨unitMonomial e α, hle (C.emem α C.αmem)⟩ = Ideal.Quotient.mk _ T''.uniformizerCharacter := by
    rw [ToricAdicChartPair.uniformizerCharacter, hα, hTα]; exact hechi ⟨α, C.αmem⟩
  have memD : ∀ m : ℕ, ∀ y ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m},
      Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) y ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (T''.uniformizerCharacter ^ m)} := by
    intro m y hy'
    have hsub : Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} ≤
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (T''.uniformizerCharacter ^ m)}).comap (Ideal.Quotient.mk _) := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz <;> rw [hz]
      · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        exact Ideal.zero_mem _
      · rw [SetLike.mem_coe, Ideal.mem_comap]; exact Ideal.mem_span_singleton_self _
    exact hsub hy'
  have unD : ∀ m : ℕ, ∀ y, Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) y ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (T''.uniformizerCharacter ^ m)} → y ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} := by
    intro m y hy'
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hy'
    obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, Ideal.Quotient.eq] at hw
    have h1 : w0 * T''.uniformizerCharacter ^ m - y ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} :=
      Ideal.span_mono (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact Set.mem_insert _ _) hw
    have h2 : w0 * T''.uniformizerCharacter ^ m ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have : y = w0 * T''.uniformizerCharacter ^ m - (w0 * T''.uniformizerCharacter ^ m - y) := by ring
    rw [this]; exact Ideal.sub_mem _ h2 h1
  have hUu : ι' ⟨f⁻¹, inv_mem_away A f⟩ * Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (toAdicCompletionAway C.T ft ft) = 1 := by
    have h1 : (⟨f⁻¹, inv_mem_away A f⟩ : away A f) * algebraMap A (away A f) fA = 1 :=
      Subtype.ext (show f⁻¹ * f = 1 from inv_mul_cancel₀ h0)
    rw [← hg0f, ← hι'A, ← map_mul, h1, map_one]
  have modA : ∀ m : ℕ, ∀ s' : AdicCompletion (completionIdealAway C.T ft) (Localization.Away ft), ∃ x : away A f, ∃ z,
      Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) s' - ι' x = Ideal.Quotient.mk _ (T''.uniformizerCharacter ^ m * z) := by
    intro m s'
    obtain ⟨s, k, hsk⟩ := exists_mul_pow_sub_mem_span C.T ft T'' hα hχ m s'
    obtain ⟨x0, z0, hx0⟩ := (C.O.modπ m).1 s
    have hx0' : ι' (algebraMap A (away A f) x0) = Ideal.Quotient.mk _ (toAdicCompletionAway C.T ft s) -
        Ideal.Quotient.mk _ (T''.uniformizerCharacter ^ m * toAdicCompletionAway C.T ft z0) := by
      rw [hι'A]
      show qφ (C.O.ι x0) = _
      have : C.O.ι x0 = Ideal.Quotient.mk _ s - Ideal.Quotient.mk _ (C.T.uniformizerCharacter ^ m * z0) := by rw [← hx0]; ring
      rw [this, map_sub, hqφ, hqφ, map_mul, map_pow, hχα]
    have hyD : s' * toAdicCompletionAway C.T ft ft ^ k - toAdicCompletionAway C.T ft s + T''.uniformizerCharacter ^ m * toAdicCompletionAway C.T ft z0 ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} :=
      Ideal.add_mem _ hsk (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1
      (Ideal.mul_mem_right (ι' ⟨f⁻¹, inv_mem_away A f⟩ ^ k) _ (memD m _ hyD))
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨algebraMap A (away A f) x0 * ⟨f⁻¹, inv_mem_away A f⟩ ^ k, z, ?_⟩
    have hk : Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (toAdicCompletionAway C.T ft ft) ^ k * ι' ⟨f⁻¹, inv_mem_away A f⟩ ^ k = 1 := by
      rw [← mul_pow, mul_comm, hUu, one_pow]
    rw [mul_comm (T''.uniformizerCharacter ^ m) z, map_mul (Ideal.Quotient.mk _) z, hw, map_mul ι', map_pow ι', hx0']
    simp only [RingHom.map_add, RingHom.map_sub, map_mul, map_pow]
    linear_combination (-(Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) s')) * hk
  have modB : ∀ m : ℕ, ∀ x : away A f, (∃ z, ι' x = Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (T''.uniformizerCharacter ^ m * z)) →
      x ∈ (Ideal.span {(⟨unitMonomial e α, hle (C.emem α C.αmem)⟩ : away A f)}) ^ m := by
    rintro m x ⟨z, hz⟩
    obtain ⟨n, hn⟩ := (mem_away_iff hf h0).1 x.2
    obtain ⟨x0, hx0def⟩ : ∃ x0 : A, (x0 : K) = f ^ n * x := ⟨⟨_, hn⟩, rfl⟩
    have hfA' : (fA : K) = f := rfl
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (C.O.ι x0)
    have e1 : algebraMap A (away A f) x0 = algebraMap A (away A f) fA ^ n * x :=
      Subtype.ext (by rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, awayAlgebra_apply, awayAlgebra_apply, hx0def, hfA'])
    have e2 : Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (toAdicCompletionAway C.T ft a0) =
        Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (T''.uniformizerCharacter ^ m * (toAdicCompletionAway C.T ft ft ^ n * z)) := by
      have : ι' (algebraMap A (away A f) x0) = Ideal.Quotient.mk (Ideal.span {T''.boundaryEquation}) (toAdicCompletionAway C.T ft a0) := by
        rw [hι'A]; exact (congrArg qφ ha0.symm).trans (hqφ a0)
      have e3 : ι' (algebraMap A (away A f) x0) = ι' (algebraMap A (away A f) fA) ^ n * ι' x := by
        rw [congrArg ι' e1, map_mul, map_pow]
      rw [← this, e3, hι'A, hg0f, hz, ← map_pow, ← map_mul, mul_left_comm]
    have h3 : toAdicCompletionAway C.T ft a0 ∈ Ideal.span {T''.boundaryEquation, T''.uniformizerCharacter ^ m} := unD m _ (by
      rw [e2, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_span_of_mem_span C.T ft T'' hα hg hχ m a0 h3
    obtain ⟨u1, v1, huv⟩ := Ideal.mem_span_pair.1 hN
    have h4 : C.O.ι (fA ^ N * x0) = Ideal.Quotient.mk _ (C.T.uniformizerCharacter ^ m * v1) := by
      rw [map_mul, map_pow, ← hft, ← ha0, ← map_pow, ← map_mul, ← huv, Ideal.Quotient.eq]
      have : u1 * C.T.boundaryEquation + v1 * C.T.uniformizerCharacter ^ m - C.T.uniformizerCharacter ^ m * v1 = u1 * C.T.boundaryEquation := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have h5 := (C.O.modπ m).2 _ ⟨v1, h4⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h5 ⊢
    obtain ⟨b, hb⟩ := h5
    refine ⟨algebraMap A (away A f) b * ⟨f⁻¹, inv_mem_away A f⟩ ^ (N + n), Subtype.ext ?_⟩
    have hb' : (b : K) * unitMonomial e α ^ m = f ^ N * (f ^ n * x) := by
      have h6 := congrArg (fun w : A => (w : K)) hb
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at h6
      rw [← hx0def, ← hfA']; exact h6
    show (b : K) * f⁻¹ ^ (N + n) * unitMonomial e α ^ m = x
    calc (b : K) * f⁻¹ ^ (N + n) * unitMonomial e α ^ m = f⁻¹ ^ (N + n) * ((b : K) * unitMonomial e α ^ m) := by ring
      _ = f⁻¹ ^ (N + n) * (f ^ (N + n) * x) := by rw [hb', pow_add]; ring
      _ = x := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  exact ⟨{
    toric := C.toric, αmem := C.αmem, βint := C.βint, noeth := isNoetherianRing_away hf h0 C.noeth,
    c := C.c, y := C.y, ymem := fun i => hle (C.ymem i), emem := fun q hq => hle (C.emem q hq),
    S := AdicCompletion (completionIdealAway C.T ft) (Localization.Away ft), T := T'', hα := by rw [hα]; exact C.hα,
    O := { ι := ι', hπ := by rw [Ideal.map_span, Set.image_singleton, hια], modπ := fun m => ⟨modA m, modB m⟩,
           ch0 := fun q => ⟨_, hechi q⟩ },
    echi := hechi, ey := hey }⟩

end

theorem chartAway : ChartAway.{u} := by
  intro Λ K _ _ _ p _ A r Q e α β C f hf h0
  exact nonempty_toricAdicChart_away C hf h0

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway
