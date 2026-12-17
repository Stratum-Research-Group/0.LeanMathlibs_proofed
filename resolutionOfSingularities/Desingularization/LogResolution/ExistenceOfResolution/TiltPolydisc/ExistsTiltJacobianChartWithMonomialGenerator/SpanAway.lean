import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.SpanAway
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_span_of_mul_mem_away {S' S₁ : Type u} [CommRing S'] [CommRing S₁] [Algebra S' S₁] (h : S') [IsLocalization.Away h S₁]
    (z : Ideal S') [hz : z.IsPrime] (hh : h ∉ z) (F : S')
    (hkill : ∀ a m : S', m ∉ z → m * a ∈ Ideal.span {F} → h * a ∈ Ideal.span {F}) :
    ∀ y₁ m₁ : S₁, m₁ ∉ z.map (algebraMap S' S₁) → m₁ * y₁ ∈ Ideal.span {algebraMap S' S₁ F} →
      y₁ ∈ Ideal.span {algebraMap S' S₁ F} := by
  intro y₁ m₁ hm₁ hmy
  have hsp : Ideal.span {algebraMap S' S₁ F} = (Ideal.span {F}).map (algebraMap S' S₁) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hu : ∀ k : ℕ, IsUnit (algebraMap S' S₁ (h ^ k)) := fun k => by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h).pow k
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers h) y₁
  obtain ⟨⟨m, ⟨_, i, rfl⟩⟩, hm⟩ := IsLocalization.surj (Submonoid.powers h) m₁
  simp only at ha hm
  have hmz : m ∉ z := by
    intro hmz'
    have hmem : algebraMap S' S₁ m ∈ z.map (algebraMap S' S₁) := Ideal.mem_map_of_mem _ hmz'
    have he : m₁ = algebraMap S' S₁ m * ((hu i).unit⁻¹ : S₁ˣ) := by
      rw [← hm, mul_assoc, IsUnit.mul_val_inv, mul_one]
    exact hm₁ (he ▸ Ideal.mul_mem_right _ _ hmem)
  have h1 : algebraMap S' S₁ (m * a) ∈ (Ideal.span {F}).map (algebraMap S' S₁) := by
    rw [← hsp, map_mul, ← ha, ← hm]
    have e : m₁ * algebraMap S' S₁ (h ^ i) * (y₁ * algebraMap S' S₁ (h ^ k)) =
      (m₁ * y₁) * (algebraMap S' S₁ (h ^ i) * algebraMap S' S₁ (h ^ k)) := by ring
    rw [e]; exact Ideal.mul_mem_right _ _ hmy
  obtain ⟨⟨x, ⟨_, l, rfl⟩⟩, hx⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h) S₁).1 h1
  simp only at hx
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers h) S₁] at hx
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := hx
  simp only at hN
  have hx' : (h ^ N * h ^ l * m) * a ∈ Ideal.span {F} := by
    have e : (h ^ N * h ^ l * m) * a = h ^ N * x.1 := by rw [← hN]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ x.2
  have hnz : h ^ N * h ^ l * m ∉ z := by
    intro hc
    rcases hz.mem_or_mem hc with hc | hc
    · rcases hz.mem_or_mem hc with hc | hc
      · exact hh (hz.mem_of_pow_mem _ hc)
      · exact hh (hz.mem_of_pow_mem _ hc)
    · exact hmz hc
  have hha := hkill a _ hnz hx'
  have h2 : algebraMap S' S₁ (h * a) ∈ Ideal.span {algebraMap S' S₁ F} := by
    rw [hsp]; exact Ideal.mem_map_of_mem _ hha
  rw [map_mul, ← ha] at h2
  have hh1 : IsUnit (algebraMap S' S₁ h) := IsLocalization.Away.algebraMap_isUnit h
  have e : y₁ = (algebraMap S' S₁ h * (y₁ * algebraMap S' S₁ (h ^ k))) *
      (hh1.unit⁻¹ * (hu k).unit⁻¹ : S₁ˣ) := by
    rw [Units.val_mul]
    calc y₁ = y₁ * (algebraMap S' S₁ h * hh1.unit⁻¹) *
          (algebraMap S' S₁ (h ^ k) * (hu k).unit⁻¹) := by
          rw [IsUnit.mul_val_inv, IsUnit.mul_val_inv, mul_one, mul_one]
      _ = _ := by ring
  rw [e]; exact Ideal.mul_mem_right _ _ h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.SpanAway
