import Foliation.AllRanks.Local.Slicing.ExtensionModuleUniqueness
import Foliation.AllRanks.Local.Slicing.GoodAtChartSlicePrime
import Foliation.AllRanks.Local.Slicing.GoodAtSlicePrimes

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Den

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_common_den_not_mem_prime (S : Subalgebra k L) (q : Ideal S) [hq : q.IsPrime] {ι : Type*} [Fintype ι] (x : ι → L)
    (hx : ∀ i, ∃ a b : S, b ∉ q ∧ x i = (a : L) / (b : L)) : ∃ s : S, s ∉ q ∧ ∀ i, (s : L) * x i ∈ S := by
  classical
  choose a b hb he using hx
  have hb0 : ∀ i, (b i : L) ≠ 0 := fun i h => hb i (by
    have : b i = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  refine ⟨∏ i, b i, fun h => ?_, fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 h
    exact hb i hi
  · rw [he i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ (hb0 i)]
    exact S.mul_mem (S.prod_mem fun j _ => (b j).2) (a i).2

end Den

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
  {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart}
  (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh)
  {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω) (hj : P.IsSliceMap jH)

include hP in
theorem zb_mem_sliceScaledNormalization (b : Fin P.chart.r ⊕ Fin D.numBoundary) : P.sliceScaledBoundary jH b ∈ P.sliceScaledNormalization jH :=
  sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP (zs_mem_scaledBoundaryNormalization P hP b)

include hj in
theorem sliceScaledNormalization_le_Oq : P.sliceScaledNormalization jH ≤ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
  le_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj)

noncomputable def boundaryOfLocalization (i : Fin D.numBoundary) : sharpSliceLocalRing P jH hP hc hVh hu epsh :=
  ⟨P.sliceScaledBoundary jH (.inr i), sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj (zb_mem_sliceScaledNormalization P jH hP _)⟩

noncomputable def boundaryInSharpSlice (b : Fin P.chart.r ⊕ Fin D.numBoundary) : P.sliceScaledNormalization jH := ⟨P.sliceScaledBoundary jH b, zb_mem_sliceScaledNormalization P jH hP b⟩

theorem div_boundary_mem_of_mem_logDerivations (heps : P.IsContinuousPointExtension cmp epsh) {X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh)}
    (hX : X ∈ CodimOne.PowerSeries.logDerivations k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj))
    (b : Fin P.chart.r ⊕ Fin D.numBoundary) :
    (X ⟨P.sliceScaledBoundary jH b, sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj (zb_mem_sliceScaledNormalization P jH hP b)⟩ : EH) / P.sliceScaledBoundary jH b ∈
      sharpSliceLocalRing P jH hP hc hVh hu epsh := by
  rcases b with i | i
  · have hU := isUnitIn_zb_localizationAt_sliceScaledNormalization P jH hP hc hVh hu epsh hj heps i
    rw [div_eq_mul_inv]
    exact mul_mem (X _).2 hU.2.2
  · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hX i)
    have hz0 : P.sliceScaledBoundary jH (.inr i) ≠ 0 := zb_ne_zero P jH hP hj _
    have e : (X ⟨P.sliceScaledBoundary jH (.inr i), sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj (zb_mem_sliceScaledNormalization P jH hP _)⟩ : EH) =
        (w : EH) * P.sliceScaledBoundary jH (.inr i) := by
      have := congrArg Subtype.val hw
      simp only [Subalgebra.coe_mul] at this
      exact this.symm
    rw [e, mul_div_cancel_right₀ _ hz0]
    exact w.2

include hj in

theorem exists_mul_eq_restrict_of_mem_logFoliationOn (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) (heps : P.IsContinuousPointExtension cmp epsh)
    {X : Derivation k (sharpSliceLocalRing P jH hP hc hVh hu epsh) (sharpSliceLocalRing P jH hP hc hVh hu epsh)}
    (hX : X ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (sharpSliceLocalRing P jH hP hc hVh hu epsh) (boundaryOfLocalization P jH hP hc hVh hu epsh hj)) :
    ∃ s0 : P.chart.R, (s0 : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ epsh (completionFlow Vh uth (cmp s0)) ≠ 0 ∧ ∃ θ ∈ P.sliceTangentDerivations,
      ∀ z : P.chart.R, (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → ∀ h : jH z ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh,
        jH s0 * (X ⟨jH z, h⟩ : EH) = P.sliceMapExtendByZero jH (θ z) := by
  classical
  haveI hQ : (twistedPrimeSharp P jH hP hc hVh hu epsh).IsPrime := isPrime_Qsh P jH hP hc hVh hu epsh hj
  have hle : P.sliceScaledNormalization jH ≤ sharpSliceLocalRing P jH hP hc hVh hu epsh := sliceScaledNormalization_le_Oq P jH hP hc hVh hu epsh hj
  haveI : Algebra.EssFiniteType k (P.sliceScaledNormalization jH) := essFiniteType_sliceScaledNormalization P jH hP
  obtain ⟨hlog, hfe⟩ := Submodule.mem_inf.1 hX
  let fs := Algebra.EssFiniteType.finset k (P.sliceScaledNormalization jH)
  let x : fs ⊕ (Fin P.chart.r ⊕ Fin D.numBoundary) → EH := Sum.elim (fun g => (X ⟨((g : P.sliceScaledNormalization jH) : EH), hle (g : P.sliceScaledNormalization jH).2⟩ : EH))
    (fun b => (X ⟨P.sliceScaledBoundary jH b, hle (zb_mem_sliceScaledNormalization P jH hP b)⟩ : EH) / P.sliceScaledBoundary jH b)
  have hx : ∀ i, ∃ a b : P.sliceScaledNormalization jH, b ∉ twistedPrimeSharp P jH hP hc hVh hu epsh ∧ x i = (a : EH) / (b : EH) := by
    intro i
    rcases i with g | b
    · exact (mem_localizationAt_iff _ _ hQ _).1 (X _).2
    · exact (mem_localizationAt_iff _ _ hQ _).1 (div_boundary_mem_of_mem_logDerivations P jH hP hc hVh hu epsh hj heps hlog b)
  obtain ⟨s, hsQ, hsx⟩ := exists_common_den_not_mem_prime (P.sliceScaledNormalization jH) (twistedPrimeSharp P jH hP hc hVh hu epsh) x hx
  have hgen : ∀ g : fs, (s : EH) * (X ⟨((g : P.sliceScaledNormalization jH) : EH), hle (g : P.sliceScaledNormalization jH).2⟩ : EH) ∈ P.sliceScaledNormalization jH := fun g => hsx (Sum.inl g)
  have hadj : ∀ a ∈ Algebra.EssFiniteType.subalgebra k (P.sliceScaledNormalization jH),
      (s : EH) * (X ⟨((a : P.sliceScaledNormalization jH) : EH), hle (a : P.sliceScaledNormalization jH).2⟩ : EH) ∈ P.sliceScaledNormalization jH := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy => exact hgen ⟨y, hy⟩
    | algebraMap c =>
      have e : (⟨((algebraMap k (P.sliceScaledNormalization jH) c : P.sliceScaledNormalization jH) : EH), hle (algebraMap k (P.sliceScaledNormalization jH) c).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = algebraMap k (sharpSliceLocalRing P jH hP hc hVh hu epsh) c := rfl
      rw [e, X.map_algebraMap, ZeroMemClass.coe_zero, mul_zero]; exact (P.sliceScaledNormalization jH).zero_mem
    | add y w _ _ hy hw =>
      have e : (⟨((y + w : P.sliceScaledNormalization jH) : EH), hle (y + w).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = ⟨(y : EH), hle y.2⟩ + ⟨(w : EH), hle w.2⟩ := rfl
      rw [e, map_add, Subalgebra.coe_add, mul_add]; exact add_mem hy hw
    | mul y w _ _ hy hw =>
      have e : (⟨((y * w : P.sliceScaledNormalization jH) : EH), hle (y * w).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = ⟨(y : EH), hle y.2⟩ * ⟨(w : EH), hle w.2⟩ := rfl
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
        Subalgebra.coe_mul]
      have e2 : (s : EH) * ((y : EH) * (X ⟨(w : EH), hle w.2⟩ : EH) + (w : EH) * (X ⟨(y : EH), hle y.2⟩ : EH)) =
          (y : EH) * ((s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH)) +
            (w : EH) * ((s : EH) * (X ⟨(y : EH), hle y.2⟩ : EH)) := by ring
      rw [e2]; exact add_mem (mul_mem y.2 hw) (mul_mem w.2 hy)
  have hall : ∀ w : P.sliceScaledNormalization jH, (s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH) ∈ P.sliceScaledNormalization jH := by
    intro w
    obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.mk'_surjective (Algebra.EssFiniteType.submonoid k (P.sliceScaledNormalization jH)) w
    have hm' : IsLocalization.mk' (P.sliceScaledNormalization jH) a m = w := hm
    have hspec := IsLocalization.mk'_spec (P.sliceScaledNormalization jH) a m
    rw [hm'] at hspec
    have hmu : IsUnit (algebraMap (Algebra.EssFiniteType.subalgebra k (P.sliceScaledNormalization jH)) (P.sliceScaledNormalization jH) m) := m.2
    obtain ⟨mu, hmu'⟩ := hmu
    set mA : P.sliceScaledNormalization jH := ((m : Algebra.EssFiniteType.subalgebra k (P.sliceScaledNormalization jH)) : P.sliceScaledNormalization jH) with hmA
    set aA : P.sliceScaledNormalization jH := ((a : Algebra.EssFiniteType.subalgebra k (P.sliceScaledNormalization jH)) : P.sliceScaledNormalization jH) with haA
    have hmE : mA = (mu : P.sliceScaledNormalization jH) := hmu'.symm
    have hwm : w * mA = aA := hspec
    have hXwm : (⟨((w * mA : P.sliceScaledNormalization jH) : EH), hle (w * mA).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) = ⟨(w : EH), hle w.2⟩ * ⟨(mA : EH), hle mA.2⟩ := rfl
    have h1 := congrArg (fun t : P.sliceScaledNormalization jH => (X ⟨(t : EH), hle t.2⟩ : EH)) hwm
    rw [hXwm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_mul] at h1
    have hinvA : ((mu⁻¹ : (P.sliceScaledNormalization jH)ˣ) : P.sliceScaledNormalization jH) * mA = 1 := by rw [hmE, Units.inv_mul]
    have hm0 : (mA : EH) ≠ 0 := by
      intro h0
      have := congrArg (fun t : P.sliceScaledNormalization jH => (t : EH)) hinvA
      simp only [Subalgebra.coe_mul, h0, mul_zero, Subalgebra.coe_one] at this
      exact zero_ne_one this
    have hinv : (mA : EH)⁻¹ = (((mu⁻¹ : (P.sliceScaledNormalization jH)ˣ) : P.sliceScaledNormalization jH) : EH) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      have := congrArg (fun t : P.sliceScaledNormalization jH => (t : EH)) hinvA
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_one] using this
    have e : (s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH) =
        ((s : EH) * (X ⟨(aA : EH), hle aA.2⟩ : EH) - (w : EH) * ((s : EH) * (X ⟨(mA : EH), hle mA.2⟩ : EH))) *
          (mA : EH)⁻¹ := by
      rw [← h1]; field_simp; ring
    rw [e, hinv]
    exact mul_mem (sub_mem (hadj a a.2) (mul_mem w.2 (hadj m m.1.2))) ((mu⁻¹ : (P.sliceScaledNormalization jH)ˣ) : P.sliceScaledNormalization jH).2
  have hXadd : ∀ w₁ w₂ : P.sliceScaledNormalization jH, (X ⟨((w₁ + w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ + w₂).2⟩ : EH) =
      (X ⟨(w₁ : EH), hle w₁.2⟩ : EH) + (X ⟨(w₂ : EH), hle w₂.2⟩ : EH) := by
    intro w₁ w₂
    rw [show (⟨((w₁ + w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ + w₂).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) =
      ⟨(w₁ : EH), hle w₁.2⟩ + ⟨(w₂ : EH), hle w₂.2⟩ from rfl, map_add]
    rfl
  have hXsmul : ∀ (c : k) (w : P.sliceScaledNormalization jH), (X ⟨((c • w : P.sliceScaledNormalization jH) : EH), hle (c • w).2⟩ : EH) =
      c • (X ⟨(w : EH), hle w.2⟩ : EH) := by
    intro c w
    rw [show (⟨((c • w : P.sliceScaledNormalization jH) : EH), hle (c • w).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) =
      c • ⟨(w : EH), hle w.2⟩ from rfl, Derivation.map_smul]
    rfl
  have hXmul : ∀ w₁ w₂ : P.sliceScaledNormalization jH, (X ⟨((w₁ * w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ * w₂).2⟩ : EH) =
      (w₁ : EH) * (X ⟨(w₂ : EH), hle w₂.2⟩ : EH) + (w₂ : EH) * (X ⟨(w₁ : EH), hle w₁.2⟩ : EH) := by
    intro w₁ w₂
    rw [show (⟨((w₁ * w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ * w₂).2⟩ : sharpSliceLocalRing P jH hP hc hVh hu epsh) =
      ⟨(w₁ : EH), hle w₁.2⟩ * ⟨(w₂ : EH), hle w₂.2⟩ from rfl, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rfl
  let δ : Derivation k (P.sliceScaledNormalization jH) (P.sliceScaledNormalization jH) := Derivation.mk'
    { toFun := fun w => ⟨(s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH), hall w⟩
      map_add' := fun w₁ w₂ => by
        apply Subtype.ext
        show (s : EH) * (X ⟨((w₁ + w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ + w₂).2⟩ : EH) =
          (s : EH) * (X ⟨(w₁ : EH), hle w₁.2⟩ : EH) + (s : EH) * (X ⟨(w₂ : EH), hle w₂.2⟩ : EH)
        rw [hXadd, mul_add]
      map_smul' := fun c w => by
        apply Subtype.ext
        show (s : EH) * (X ⟨((c • w : P.sliceScaledNormalization jH) : EH), hle (c • w).2⟩ : EH) =
          c • ((s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH))
        rw [hXsmul, Algebra.smul_def, Algebra.smul_def]
        ring }
    (fun w₁ w₂ => by
      apply Subtype.ext
      show (s : EH) * (X ⟨((w₁ * w₂ : P.sliceScaledNormalization jH) : EH), hle (w₁ * w₂).2⟩ : EH) =
        (w₁ : EH) * ((s : EH) * (X ⟨(w₂ : EH), hle w₂.2⟩ : EH)) +
          (w₂ : EH) * ((s : EH) * (X ⟨(w₁ : EH), hle w₁.2⟩ : EH))
      rw [hXmul]
      ring)
  have hδapp : ∀ w : P.sliceScaledNormalization jH, ((δ w : P.sliceScaledNormalization jH) : EH) = (s : EH) * (X ⟨(w : EH), hle w.2⟩ : EH) := fun w => rfl
  have hδ : δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) (boundaryInSharpSlice P jH hP) := by
    refine Submodule.mem_inf.2 ⟨fun b => ?_, ?_⟩
    · rw [Ideal.mem_span_singleton']
      refine ⟨⟨_, hsx (Sum.inr b)⟩, Subtype.ext ?_⟩
      have hz0 : P.sliceScaledBoundary jH b ≠ 0 := zb_ne_zero P jH hP hj b
      simp only [Subalgebra.coe_mul]
      rw [hδapp]
      show (s : EH) * ((X ⟨P.sliceScaledBoundary jH b, hle (zb_mem_sliceScaledNormalization P jH hP b)⟩ : EH) / P.sliceScaledBoundary jH b) * P.sliceScaledBoundary jH b =
        (s : EH) * (X ⟨P.sliceScaledBoundary jH b, hle (zb_mem_sliceScaledNormalization P jH hP b)⟩ : EH)
      field_simp
    · obtain ⟨θ', hθ', hθ'e⟩ := hfe
      refine ⟨(s : EH) • θ', Submodule.smul_mem _ _ hθ', fun w => ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, hδapp]
      congr 1
      exact hθ'e ⟨(w : EH), hle w.2⟩
  obtain ⟨θ, hθ, hθe⟩ := sliceTangentSaturated n ρ E D P hP hGG EH jH hj (boundaryInSharpSlice P jH hP) (fun b => rfl) δ hδ
  obtain ⟨s0, hs0O, hs0e⟩ := (mem_sliceScaledNormalization_iff P jH).1 s.2
  refine ⟨s0, hs0O, fun h0 => hsQ ((mem_twistedPrimeSharp P jH hP hc hVh hu epsh s).2 ⟨s0, hs0e, h0⟩), θ, hθ, ?_⟩
  intro z hz h
  have := hθe (z : E) hz z.2
  rw [hs0e]
  rw [← this]
  rfl

end Foliation.AllRanks.Local.Slicing
