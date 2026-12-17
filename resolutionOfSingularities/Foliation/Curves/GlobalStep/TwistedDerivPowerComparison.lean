import Foliation.Curves.GlobalStep.KummerRootDerivation

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_mem_ideal_of_mem_span {A' : Subalgebra k L} (I : Ideal A') {S : Set L} (hS : ∀ s ∈ S, ∃ y ∈ I, (y : L) = s)
    {z : L} (hz : z ∈ Submodule.span A' S) : ∃ y ∈ I, (y : L) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, I.zero_mem, rfl⟩
  | add x w _ _ hx hw =>
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hw
    exact ⟨y + y', I.add_mem hy hy', rfl⟩
  | smul b x _ hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨b * y, I.mul_mem_left b hy, by rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]⟩

theorem mem_span_of_mem_ideal_span {A' : Subalgebra k L} {G : Set A'} {x : A'} (hx : x ∈ Ideal.span G) :
    (x : L) ∈ Submodule.span A' (Subtype.val '' G) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    have : (b : L) * y = b • (y : L) := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy

variable [Desingularization.PerfectBaseField k] [CharZero k]

theorem twistedDerivPowers_mem_ideal_of_relation {A : Subalgebra k K} {A' : Subalgebra k L} (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x)
    {δY δX : Derivation k L L} (hδY : ∀ x ∈ A', δY x ∈ A') (hδX : ∀ x ∈ A', δX x ∈ A')
    {tY tX η : L} (htY : tY ∈ A') (hdtY : δY tY ∈ A') (htX : tX ∈ A') (hdtX : δX tX ∈ A') (hη : η ∈ A')
    (hrel : ∀ y, tX * δX y = η * (tY * δY y)) {m : ℕ} (hm : 0 < m)
    {rY rX : ℕ} (fY : Fin rY → K) (hfYA : ∀ i, fY i ∈ A) (fX : Fin rX → K) (hfX : ∀ i, fX i ∈ spanIn A (Set.range fY))
    {O3 : Subalgebra k L} (hO3 : IsValuationSubalgebra O3) (hle : imageInExtension A ≤ O3) (j : ℕ) (i : Fin rX) :
    (tX ^ j * (⇑δX)^[j] (algebraMap K L (fX i))) ^ m = 0 ∨
      ∃ (j' : ℕ) (i' : Fin rY), ∃ c ∈ O3, (tX ^ j * (⇑δX)^[j] (algebraMap K L (fX i))) ^ m =
        c ^ m * (tY ^ j' * (⇑δY)^[j'] (algebraMap K L (fY i'))) ^ m := by
  have hA'O : A' ≤ O3 := fun y hy => mem_valuationRing_of_isIntegral hO3 hle ((hA' y).1 hy)
  have himg := imageInExtension_le_integralClosure hA'
  have hYA' : ∀ i, algebraMap K L (fY i) ∈ A' := fun i => himg (mem_imageInExtension.2 ⟨_, hfYA i, rfl⟩)
  have hspA : spanIn A (Set.range fY) ⊆ A := by
    intro x hx
    have hx' : x ∈ Submodule.span A (Set.range fY) := hx
    refine Submodule.span_induction (p := fun y _ => y ∈ A) (fun y hy => ?_) A.zero_mem
      (fun y z _ _ hy hz => A.add_mem hy hz) (fun b y _ hy => ?_) hx'
    · obtain ⟨i, rfl⟩ := hy; exact hfYA i
    · rw [Subalgebra.smul_def, smul_eq_mul]; exact A.mul_mem b.2 hy
  have hXA' : ∀ i, algebraMap K L (fX i) ∈ A' := fun i => himg (mem_imageInExtension.2 ⟨_, hspA (hfX i), rfl⟩)
  have hY := smallestIdealStableUnderScaledDerivation k L A' δY hδY tY htY hdtY rY (fun i => algebraMap K L (fY i)) hYA'
  have hX := smallestIdealStableUnderScaledDerivation k L A' δX hδX tX htX hdtX rX (fun i => algebraMap K L (fX i)) hXA'
  simp only at hY hX
  obtain ⟨hY1, hY2, -⟩ := hY
  obtain ⟨-, -, hX3⟩ := hX
  set bY : Ideal A' := Ideal.span {x : A' | ∃ (j : ℕ) (i : Fin rY), (x : L) = tY ^ j * (⇑δY)^[j] (algebraMap K L (fY i))}
  have hle' := hX3 bY (fun i x hx => by
      have hxs : (x : L) ∈ Submodule.span A' (Set.range (fun i' => algebraMap K L (fY i'))) := by
        rw [hx]
        have := algebraMap_mem_span_of_mem_spanIn himg (hfX i)
        rwa [← Set.range_comp] at this
      obtain ⟨y, hy, hyx⟩ := exists_mem_ideal_of_mem_span bY (fun s hs => by
        obtain ⟨i', rfl⟩ := hs
        exact ⟨⟨_, hYA' i'⟩, hY1 i' _ rfl, rfl⟩) hxs
      rw [show x = y from Subtype.ext hyx.symm]; exact hy)
    (fun y hy => by
      obtain ⟨z, hz, hze⟩ := hY2 y hy
      refine ⟨⟨η, hη⟩ * z, bY.mul_mem_left _ hz, ?_⟩
      rw [Subalgebra.coe_mul, hze, hrel])
  have hiter : (⇑δX)^[j] (algebraMap K L (fX i)) ∈ A' := derivation_iterate_mem' hδX j (hXA' i)
  have hmemX : (⟨_, A'.mul_mem (A'.pow_mem htX j) hiter⟩ : A') ∈ bY :=
    hle' (Ideal.subset_span ⟨j, i, rfl⟩)
  have hsp := mem_span_of_mem_ideal_span hmemX
  rcases isValuationSubalgebra_mem_span_eq_zero_or_multiple hO3 hA'O hsp with h0 | ⟨s, ⟨x, ⟨j', i', hx⟩, rfl⟩, c, hc, hcs⟩
  · left; simp only at h0; rw [h0, zero_pow hm.ne']
  · right; refine ⟨j', i', c, hc, ?_⟩
    simp only at hcs
    rw [hcs, hx, mul_pow]

theorem mem_of_algebraMap_mem_integralClosure {A : Subalgebra k K} (hA : IsAffineChart A) {A' : Subalgebra k L}
    (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x) {y : K} (hy : algebraMap K L y ∈ A') : y ∈ A := by
  rw [hA'] at hy
  exact hA.2.2 _ ((isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hy)

theorem algebraMap_twisted_scaledIterate_eq_pow (D : Derivation k K K) (l G T : K) (m : ℕ) (hm : 0 < m) (g : L)
    (hg : g ^ m = algebraMap K L G) (hG : G ≠ 0) (δ : Derivation k L L)
    (hδ : ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a)) (t : L) (ht : t ^ m = algebraMap K L T)
    (f : K) (j : ℕ) :
    algebraMap K L (T ^ j * (scaledIterate D l G m f j ^ m / G ^ j)) = (t ^ j * (⇑δ)^[j] (algebraMap K L f)) ^ m := by
  rw [map_mul, algebraMap_scaledIterate_pow D l G m hm g hg hG δ hδ f j, map_pow, ← ht, mul_pow, ← pow_mul, ← pow_mul, mul_comm j m]

theorem twistedDerivPowers_integral_of_sameField (D : Derivation k K K) {A R : Subalgebra k K} (hAch : IsAffineChart A) (hAR : A ≤ R)
    {A' : Subalgebra k L} (hA' : ∀ x, x ∈ A' ↔ IsIntegral A x)
    {δY δX : Derivation k L L} (hδY : ∀ x ∈ A', δY x ∈ A') (hδX : ∀ x ∈ A', δX x ∈ A')
    {tY tX η : L} (htY : tY ∈ A') (hdtY : δY tY ∈ A') (htX : tX ∈ A') (hdtX : δX tX ∈ A') (hη : η ∈ A')
    (hrel : ∀ y, tX * δX y = η * (tY * δY y)) {m : ℕ} (hm : 0 < m)
    {lY GY TY : K} (hGY : GY ≠ 0) {gY : L} (hgY : gY ^ m = algebraMap K L GY)
    (hδYe : ∀ a : K, δY (algebraMap K L a) = gY⁻¹ * algebraMap K L (lY * D a)) (htYm : tY ^ m = algebraMap K L TY)
    {lX GX TX : K} (hGX : GX ≠ 0) {gX : L} (hgX : gX ^ m = algebraMap K L GX)
    (hδXe : ∀ a : K, δX (algebraMap K L a) = gX⁻¹ * algebraMap K L (lX * D a)) (htXm : tX ^ m = algebraMap K L TX)
    {rY rX : ℕ} (fY : Fin rY → K) (hfYA : ∀ i, fY i ∈ A) (fX : Fin rX → K)
    (hfX : ∀ i, fX i ∈ spanIn A (Set.range fY)) :
    scaledIteratePowerSet D lX GX TX m fX ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (scaledIteratePowerSet D lY GY TY m fY)) := by
  have I := ChartProperties.integralClosureAxioms k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  set SY := scaledIteratePowerSet D lY GY TY m fY with hSY
  have himg := imageInExtension_le_integralClosure hA'
  have hYA' : ∀ i, algebraMap K L (fY i) ∈ A' := fun i => himg (mem_imageInExtension.2 ⟨_, hfYA i, rfl⟩)
  have hSYA : SY ⊆ A := by
    rintro y ⟨j, i, rfl⟩
    apply mem_of_algebraMap_mem_integralClosure hAch hA'
    rw [algebraMap_twisted_scaledIterate_eq_pow D lY GY TY m hm gY hgY hGY δY hδYe tY htYm (fY i) j]
    exact A'.pow_mem (A'.mul_mem (A'.pow_mem htY j) (derivation_iterate_mem' hδY j (hYA' i))) m
  obtain ⟨S0, hS0SY, hS0fin, hS0span⟩ := hb.fin_span (hb.chart hAch).1 hSYA
  rw [I.span.2.1]
  rintro x ⟨j, i, rfl⟩
  by_cases hx0 : TX ^ j * (scaledIterate D lX GX m (fX i) j ^ m / GX ^ j) = 0
  · rw [hx0]; exact I.span.2.2.1 (Submodule.zero_mem _)
  refine I.mono le_rfl (fun y hy => I.span.2.2.1 (Submodule.subset_span (hS0SY hy))) ?_
  apply mem_icl_of_forall_isValuationSubalgebra_extension (L := L) hS0fin
  intro O3 hO3 hle
  have hleA := le_trans (imageInExtension_mono hAR) hle
  have hA'O : A' ≤ O3 := fun y hy => mem_valuationRing_of_isIntegral hO3 hleA ((hA' y).1 hy)
  have hxL := algebraMap_twisted_scaledIterate_eq_pow D lX GX TX m hm gX hgX hGX δX hδXe tX htXm (fX i) j
  have hxL0 : algebraMap K L (TX ^ j * (scaledIterate D lX GX m (fX i) j ^ m / GX ^ j)) ≠ 0 := (map_ne_zero _).2 hx0
  rcases twistedDerivPowers_mem_ideal_of_relation hA' hδY hδX htY hdtY htX hdtX hη hrel hm fY hfYA fX hfX hO3 hleA j i with h0 | ⟨j', i', c, hc, he⟩
  · exact absurd (hxL.trans h0) hxL0
  have hs' := algebraMap_twisted_scaledIterate_eq_pow D lY GY TY m hm gY hgY hGY δY hδYe tY htYm (fY i') j'
  have hs'S : TY ^ j' * (scaledIterate D lY GY m (fY i') j' ^ m / GY ^ j') ∈ spanIn A S0 := by
    rw [hS0span]; exact Submodule.subset_span ⟨j', i', rfl⟩
  have hsp := algebraMap_mem_span_of_mem_spanIn himg hs'S
  rcases isValuationSubalgebra_mem_span_eq_zero_or_multiple hO3 hA'O hsp with h0 | ⟨s, ⟨s0, hs0, rfl⟩, c', hc', hce⟩
  · exfalso; apply hxL0; rw [hxL, he, ← hs', h0, mul_zero]
  · refine ⟨s0, hs0, c ^ m * c', O3.mul_mem (O3.pow_mem hc m) hc', ?_⟩
    rw [hxL, he, ← hs', hce, mul_assoc]

end
end Foliation.Curves.GlobalStep
