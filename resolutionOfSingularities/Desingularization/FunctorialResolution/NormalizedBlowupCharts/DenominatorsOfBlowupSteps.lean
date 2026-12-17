import Desingularization.FunctorialResolution.NormalizedBlowupCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.LocalizationSandwich
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A : Type u} [CommRing A]

theorem isUnit_of_mem_nonZeroDivisors_fractionRing {x : FractionRing A} (hx : x ∈ nonZeroDivisors (FractionRing A)) : IsUnit x := by
  obtain ⟨⟨a, s⟩, hspec⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hs : IsUnit (algebraMap A (FractionRing A) (s : A)) := IsLocalization.map_units (FractionRing A) s
  have ha : a ∈ nonZeroDivisors A := by
    refine mem_nonZeroDivisors_iff_left.mpr fun b hb => ?_
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_zero]
    have h0 : (algebraMap A (FractionRing A) (s : A) * algebraMap A (FractionRing A) b) * x = 0 := by
      rw [mul_comm, ← mul_assoc, hspec, ← map_mul, hb, map_zero]
    exact hs.mul_right_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hx).mp h0)
  have hau : IsUnit (x * algebraMap A (FractionRing A) (s : A)) := by
    rw [hspec]
    exact IsLocalization.map_units (FractionRing A) (⟨a, ha⟩ : nonZeroDivisors A)
  exact (IsUnit.mul_iff.mp hau).1

variable {K : Type u} [CommRing K] [Algebra A K]

lemma subset_normalizedBlowup {X G : Set K} {g : K} : X ⊆ (normalizedBlowup X G g : Subalgebra A K) := by
  intro x hx
  exact le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inl hx))

lemma div_mem_normalizedBlowup {X G : Set K} {g n : K} (hn : n ∈ G) :
    n * Ring.inverse g ∈ (normalizedBlowup X G g : Subalgebra A K) := by
  exact le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩))

lemma exists_mul_eq_of_mem_span (Y Y' : Subalgebra A K) (hYY' : Y ≤ Y') {m : ℕ} (nG : Fin m → K) (l : Fin m)
    (hnl : IsUnit (nG l)) (hrat : ∀ m', nG m' * Ring.inverse (nG l) ∈ Y') {v : K}
    (hv : v ∈ Submodule.span Y (Set.range nG)) : ∃ t ∈ Y', t * nG l = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m', rfl⟩ := hx
    refine ⟨nG m' * Ring.inverse (nG l), hrat m', ?_⟩
    rw [mul_assoc, Ring.inverse_mul_cancel _ hnl, mul_one]
  | zero => exact ⟨0, Y'.zero_mem, zero_mul _⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', ht', rfl⟩ := hy
    exact ⟨t + t', Y'.add_mem ht ht', add_mul _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨(c : K) * t, Y'.mul_mem (hYY' c.2) ht, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]

variable {T : Subalgebra A K}

lemma notMem_right_of_mul_eq {P : Ideal T} [P.IsPrime] {x y w : T} (hxy : x * y = w) (hw : w ∉ P) : y ∉ P := by
  intro hy
  exact hw (hxy ▸ P.mul_mem_left x hy)

lemma exists_denominator_of_blowup_step (R₀ Y : Subalgebra A (FractionRing A)) {T : Subalgebra A (FractionRing A)}
    (hR₀ : ∀ x : FractionRing A, IsIntegral R₀ x → x ∈ R₀)
    {m : ℕ} (nG : Fin m → FractionRing A) (l : Fin m) (hnY : ∀ m', nG m' ∈ Y)
    (hnl : nG l ∈ nonZeroDivisors (FractionRing A))
    (hYT : (normalizedBlowup (Y : Set (FractionRing A)) (Set.range nG) (nG l) : Subalgebra A (FractionRing A)) ≤ T)
    (P : Ideal T) [P.IsPrime] {d : FractionRing A} (hd : d ∈ R₀) (hdT : d ∈ T) (hdP : (⟨d, hdT⟩ : T) ∉ P)
    (hY : Y ≤ awaySubalgebra R₀ hd) (hnP : (⟨nG l, hYT (subset_normalizedBlowup (hnY l))⟩ : T) ∉ P) :
    ∃ (d' : FractionRing A) (hd' : d' ∈ R₀) (hdT' : d' ∈ T), (⟨d', hdT'⟩ : T) ∉ P ∧
      (normalizedBlowup (Y : Set (FractionRing A)) (Set.range nG) (nG l) : Subalgebra A (FractionRing A)) ≤
        awaySubalgebra R₀ hd' := by
  have hnT : nG l ∈ T := hYT (subset_normalizedBlowup (hnY l))
  have hu : IsUnit (nG l) := isUnit_of_mem_nonZeroDivisors_fractionRing hnl
  obtain ⟨a, ha⟩ := (mem_awaySubalgebra hd).mp (hY (hnY l))
  have hcT : d ^ a * nG l ∈ T := T.mul_mem (T.pow_mem hdT a) hnT
  refine ⟨d * (d ^ a * nG l), R₀.mul_mem hd ha, T.mul_mem hdT hcT, ?_, ?_⟩
  · intro hmem
    have heq : (⟨d * (d ^ a * nG l), T.mul_mem hdT hcT⟩ : T) = ⟨d, hdT⟩ * (⟨d, hdT⟩ ^ a * ⟨nG l, hnT⟩) :=
      Subtype.ext (by simp)
    rw [heq] at hmem
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hmem with h | h
    · exact hdP h
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h with h | h
    · exact hdP (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› a h)
    · exact hnP h
  · apply relIntegralClosure_le_awaySubalgebra R₀ _ (R₀.mul_mem hd ha) hR₀
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨n, ⟨m', rfl⟩, rfl⟩)
    · exact awaySubalgebra_le_of_mul R₀ hd ha (hY hx)
    · obtain ⟨b, hb⟩ := (mem_awaySubalgebra hd).mp (hY (hnY m'))
      rw [SetLike.mem_coe, mem_awaySubalgebra]
      exact ⟨b + 1, pow_mul_ratio_mem R₀ hd (by rw [mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]) a b ha hb⟩

theorem isRegular_secondChart_away_from_ideal (IS : Ideal A) {mc : ℕ} (cc : Fin mc → A) (i : Fin mc)
    (R₀ : Subalgebra A (FractionRing A)) (hR₀ : ∀ x : FractionRing A, IsIntegral R₀ x → x ∈ R₀)
    (X X' T : Subalgebra A (FractionRing A)) (hX : X = blowupChart (FractionRing A) cc i)
    (hR₀X : R₀ ≤ X) {z : FractionRing A} (hz : z ∈ R₀)
    (hzr : ∀ j, algebraMap A (FractionRing A) (cc j) * Ring.inverse (algebraMap A (FractionRing A) (cc i)) * z ∈ R₀)
    {M : ℕ} (hzM : ∀ s ∈ IS, ∃ y ∈ X, y * z = algebraMap A (FractionRing A) s ^ M)
    (hreg : ∀ (q : Ideal R₀) [q.IsPrime], ∀ g ∈ IS, algebraMap A R₀ g ∉ q →
      IsRegularLocalRing (Localization.AtPrime q))
    {mn : ℕ} (nnG : Fin mn → FractionRing A) (l : Fin mn)
    (hX' : X' = normalizedBlowup (X : Set (FractionRing A)) (Set.range nnG) (nnG l))
    (hn : ∀ m, nnG m ∈ X) (hnz : nnG l ∈ nonZeroDivisors (FractionRing A))
    (hcos1 : ∃ e : ℕ, ∀ s ∈ IS ^ e, algebraMap A (FractionRing A) s ∈ Submodule.span X (Set.range nnG))
    {mJ : ℕ} (JG : Fin mJ → FractionRing A) (l' : Fin mJ)
    (hT : T = normalizedBlowup (X' : Set (FractionRing A)) (Set.range JG) (JG l'))
    (hJ : ∀ m, JG m ∈ X') (hJz : JG l' ∈ nonZeroDivisors (FractionRing A))
    (hcos2 : ∃ e : ℕ, ∀ s ∈ IS ^ e, algebraMap A (FractionRing A) s ∈ Submodule.span X' (Set.range JG))
    (P : Ideal T) [P.IsPrime] (hP : ¬ IS.map (algebraMap A T) ≤ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  rw [Ideal.map_le_iff_le_comap] at hP
  obtain ⟨g, hg, hgP⟩ := Set.not_subset.mp hP
  have hgP' : algebraMap A T g ∉ P := hgP
  have hgT : ∀ k : ℕ, (algebraMap A T g) ^ k ∉ P := fun k h => hgP' (Ideal.IsPrime.mem_of_pow_mem ‹_› k h)
  have hXX' : X ≤ X' := by
    rw [hX']
    exact fun x hx => subset_normalizedBlowup hx
  have hX'T : X' ≤ T := by
    rw [hT]
    exact fun x hx => subset_normalizedBlowup hx
  have hRT : R₀ ≤ T := hR₀X.trans (hXX'.trans hX'T)
  have hXz : X ≤ awaySubalgebra R₀ hz := by
    rw [hX]
    apply relIntegralClosure_le_awaySubalgebra R₀ _ hz hR₀
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨r, rfl⟩ | ⟨n, ⟨j, rfl⟩, rfl⟩)
    · exact le_awaySubalgebra R₀ hz (R₀.algebraMap_mem r)
    · rw [SetLike.mem_coe, mem_awaySubalgebra]
      refine ⟨1, ?_⟩
      show z ^ 1 * (algebraMap A (FractionRing A) (cc j) * Ring.inverse (algebraMap A (FractionRing A) (cc i))) ∈ R₀
      rw [pow_one, mul_comm]
      exact hzr j
  have hzT : z ∈ T := hRT hz
  have hzP : (⟨z, hzT⟩ : T) ∉ P := by
    obtain ⟨y, hy, hyz⟩ := hzM g hg
    exact notMem_right_of_mul_eq (x := ⟨y, hX'T (hXX' hy)⟩)
      (Subtype.ext (by simpa using hyz) : _ = (algebraMap A T g) ^ M) (hgT M)
  have lead_notMem : ∀ (Y Y' : Subalgebra A (FractionRing A)), Y' ≤ T → Y ≤ Y' →
      ∀ {m : ℕ} (nG : Fin m → FractionRing A) (l : Fin m), nG l ∈ nonZeroDivisors (FractionRing A) →
      (∀ m', nG m' * Ring.inverse (nG l) ∈ Y') → ∀ (hnT : nG l ∈ T),
      (∃ e : ℕ, ∀ s ∈ IS ^ e, algebraMap A (FractionRing A) s ∈ Submodule.span Y (Set.range nG)) →
      (⟨nG l, hnT⟩ : T) ∉ P := by
    intro Y Y' hY'T hYY' m nG l hnl hrat hnT ⟨e, he⟩
    obtain ⟨t, ht, htv⟩ := exists_mul_eq_of_mem_span Y Y' hYY' nG l
      (isUnit_of_mem_nonZeroDivisors_fractionRing hnl) hrat (he (g ^ e) (Ideal.pow_mem_pow hg e))
    exact notMem_right_of_mul_eq (x := ⟨t, hY'T ht⟩)
      (Subtype.ext (by simpa using htv) : _ = (algebraMap A T g) ^ e) (hgT e)
  have hYT₁ : (normalizedBlowup (X : Set (FractionRing A)) (Set.range nnG) (nnG l) : Subalgebra A (FractionRing A)) ≤ T := by
    rw [← hX']
    exact hX'T
  have hrat₁ : ∀ m', nnG m' * Ring.inverse (nnG l) ∈ X' := by
    intro m'
    rw [hX']
    exact div_mem_normalizedBlowup (Set.mem_range_self m')
  obtain ⟨d₁, hd₁, hd₁T, hd₁P, hX'd₁⟩ := exists_denominator_of_blowup_step R₀ X hR₀ nnG l hn hnz hYT₁ P hz hzT hzP hXz
    (lead_notMem X X' hX'T hXX' nnG l hnz hrat₁ _ hcos1)
  rw [← hX'] at hX'd₁
  have hYT₂ : (normalizedBlowup (X' : Set (FractionRing A)) (Set.range JG) (JG l') : Subalgebra A (FractionRing A)) ≤ T := by
    rw [← hT]
  have hrat₂ : ∀ m', JG m' * Ring.inverse (JG l') ∈ T := by
    intro m'
    rw [hT]
    exact div_mem_normalizedBlowup (Set.mem_range_self m')
  obtain ⟨d₂, hd₂, hd₂T, hd₂P, hTd₂⟩ := exists_denominator_of_blowup_step R₀ X' hR₀ JG l' hJ hJz hYT₂ P hd₁ hd₁T hd₁P hX'd₁
    (lead_notMem X' T le_rfl hX'T JG l' hJz hrat₂ _ hcos2)
  have hTd : ∀ x ∈ T, ∃ n : ℕ, d₂ ^ n * x ∈ R₀ := by
    intro x hx
    rw [← hT] at hTd₂
    exact (mem_awaySubalgebra hd₂).mp (hTd₂ hx)
  obtain ⟨e⟩ := localization_equiv_of_sandwich R₀ T hRT P hd₂ hd₂P hTd
  have : IsRegularLocalRing (Localization.AtPrime (P.comap (Subalgebra.inclusion hRT))) := by
    refine hreg _ g hg ?_
    show Subalgebra.inclusion hRT (algebraMap A R₀ g) ∉ P
    rw [AlgHom.commutes]
    exact hgP'
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (P.comap (Subalgebra.inclusion hRT))) e

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
