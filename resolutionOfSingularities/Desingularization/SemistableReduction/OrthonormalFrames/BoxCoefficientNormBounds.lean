import Desingularization.SemistableReduction.OrthonormalFrames.IndependentSpan
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma mem_iterateFrobeniusImage {D : ℕ} {M : Subfield P} {z : P} : z ∈ iterateFrobeniusImage p D M ↔ ∃ w ∈ M, w ^ p ^ D = z := by
  simp [iterateFrobeniusImage, Subfield.mem_map, iterateFrobenius_def]

lemma mem_fieldRange_toSubfield {z : P} : z ∈ η.fieldRange.toSubfield ↔ ∃ h, η h = z := by
  change z ∈ η.fieldRange ↔ _
  rw [AlgHom.mem_fieldRange]

variable (T : HullSetting p η n n' j m) (D : ℕ)

lemma norm_mul_le_norm_sum_of_boxCoeff_bound {c₁ : ℝ} (hc : 0 ≤ c₁) (g : (Fin n → Fin (p ^ D)) → K)
    (hii : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖η (g J)‖ * ‖Y J‖ ≤ c₁ * ‖∑ J', Y J' • (boxCoeff (T.Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖)
    (Z : (Fin n → Fin (p ^ D)) → P) (hZ : ∀ J, Z J ∈ iterateFrobeniusImage p D T.KK) (J : Fin n → Fin (p ^ D)) :
    ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖ := by
  choose w hw hwz using fun J => mem_iterateFrobeniusImage.1 (hZ J)
  refine (hii Z J).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun I => ?_
  have := norm_sum_pow_mul_coeff_tangent_le T D g (fun J => ⟨w J, hw J⟩) I
  calc ‖(∑ J', Z J' • (boxCoeff (T.Φ (g J')) : (Fin n → Fin (p ^ D)) → P)) I‖
      = ‖∑ J, (w J) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J))‖ := by
        simp [boxCoeff, Finset.sum_apply, hwz]
    _ ≤ ‖∑ J, η (g J) * (w J) ^ p ^ D‖ := this
    _ = ‖∑ J, η (g J) * Z J‖ := by simp [hwz]

lemma norm_mul_le_mul_norm_sum_of_span {c₁ C : ℝ} (hc : 0 ≤ c₁) (hC : 0 ≤ C) (g : (Fin n → Fin (p ^ D)) → K)
    (hspan : ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D)
    (hbd : ∀ Z : (Fin n → Fin (p ^ D)) → P, (∀ J, Z J ∈ iterateFrobeniusImage p D T.KK) → ∀ J,
      ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖)
    {r' : ℕ} (y' : Fin r' → P) (hy' : ∀ s', y' s' ∈ iterateFrobeniusImage p D T.KK) (x' : Fin r' → P)
    (hx' : ∀ s', x' s' ∈ η.fieldRange.toSubfield)
    (horth : ∀ α : Fin r' → P, (∀ s', α s' ∈ iterateFrobeniusImage p D η.fieldRange.toSubfield) → ∀ s',
      ‖α s'‖ * ‖y' s'‖ ≤ C * ‖∑ s'', α s'' * y' s''‖) (s' : Fin r') :
    ‖x' s'‖ * ‖y' s'‖ ≤ C * c₁ * ‖∑ s'', x' s'' * y' s''‖ := by
  classical
  choose h hh using fun s' => mem_fieldRange_toSubfield.1 (hx' s')
  choose β' hβ' using fun s' => hspan (h s')
  have hx : ∀ s', x' s' = ∑ J, η (g J) * η (β' s' J) ^ p ^ D := fun s' => by
    rw [← hh, hβ' s', map_sum]; simp [map_pow]
  set Z : (Fin n → Fin (p ^ D)) → P := fun J => ∑ s'', η (β' s'' J) ^ p ^ D * y' s''
  have hZ : ∀ J, Z J ∈ iterateFrobeniusImage p D T.KK := fun J => by
    refine Subfield.sum_mem _ fun s'' _ => Subfield.mul_mem _ ?_ (hy' s'')
    exact mem_iterateFrobeniusImage.2 ⟨_, T.L_le _, rfl⟩
  have htot : ∑ s'', x' s'' * y' s'' = ∑ J, η (g J) * Z J := by
    simp only [hx, Z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun s'' _ => by ring
  rw [← norm_mul, htot, hx s', Finset.sum_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun J _ => ?_
  have h1 := hbd Z hZ J
  have h2 := horth (fun s'' => η (β' s'' J) ^ p ^ D) (fun s'' => mem_iterateFrobeniusImage.2 ⟨_, mem_fieldRange_toSubfield.2 ⟨_, rfl⟩, rfl⟩) s'
  rw [norm_mul, norm_mul]
  calc ‖η (g J)‖ * ‖η (β' s' J) ^ p ^ D‖ * ‖y' s'‖ = ‖η (g J)‖ * (‖η (β' s' J) ^ p ^ D‖ * ‖y' s'‖) := by ring
    _ ≤ ‖η (g J)‖ * (C * ‖Z J‖) := by gcongr
    _ = C * (‖η (g J)‖ * ‖Z J‖) := by ring
    _ ≤ C * (c₁ * ‖∑ J, η (g J) * Z J‖) := by gcongr
    _ = _ := by ring

lemma eq_zero_of_sum_mul_eq_zero_of_span {c₁ : ℝ} (g : (Fin n → Fin (p ^ D)) → K)
    (hspan : ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D)
    (hbd : ∀ Z : (Fin n → Fin (p ^ D)) → P, (∀ J, Z J ∈ iterateFrobeniusImage p D T.KK) → ∀ J,
      ‖η (g J)‖ * ‖Z J‖ ≤ c₁ * ‖∑ J, η (g J) * Z J‖)
    {r' : ℕ} (y' : Fin r' → P) (hy' : ∀ s', y' s' ∈ iterateFrobeniusImage p D T.KK) (x' : Fin r' → P)
    (hx' : ∀ s', x' s' ∈ η.fieldRange.toSubfield)
    (hind : ∀ α : Fin r' → P, (∀ s', α s' ∈ iterateFrobeniusImage p D η.fieldRange.toSubfield) →
      ∑ s'', α s'' * y' s'' = 0 → ∀ s', α s' = 0)
    (h0 : ∑ s'', x' s'' * y' s'' = 0) (s' : Fin r') : x' s' = 0 := by
  classical
  choose h hh using fun s' => mem_fieldRange_toSubfield.1 (hx' s')
  choose β' hβ' using fun s' => hspan (h s')
  have hx : ∀ s', x' s' = ∑ J, η (g J) * η (β' s' J) ^ p ^ D := fun s' => by
    rw [← hh, hβ' s', map_sum]; simp [map_pow]
  set Z : (Fin n → Fin (p ^ D)) → P := fun J => ∑ s'', η (β' s'' J) ^ p ^ D * y' s''
  have hZ : ∀ J, Z J ∈ iterateFrobeniusImage p D T.KK := fun J => by
    refine Subfield.sum_mem _ fun s'' _ => Subfield.mul_mem _ ?_ (hy' s'')
    exact mem_iterateFrobeniusImage.2 ⟨_, T.L_le _, rfl⟩
  have htot : ∑ s'', x' s'' * y' s'' = ∑ J, η (g J) * Z J := by
    simp only [hx, Z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun s'' _ => by ring
  rw [hx s']
  refine Finset.sum_eq_zero fun J _ => ?_
  have h1 := hbd Z hZ J
  rw [← htot, h0, norm_zero, mul_zero] at h1
  rcases mul_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h1) : ‖η (g J)‖ * ‖Z J‖ = 0) with h2 | h2
  · rw [norm_eq_zero.1 h2, zero_mul]
  · have := hind (fun s'' => η (β' s'' J) ^ p ^ D) (fun s'' => mem_iterateFrobeniusImage.2 ⟨_, mem_fieldRange_toSubfield.2 ⟨_, rfl⟩, rfl⟩)
      (norm_eq_zero.1 h2) s'
    rw [this, mul_zero]
end

end Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
