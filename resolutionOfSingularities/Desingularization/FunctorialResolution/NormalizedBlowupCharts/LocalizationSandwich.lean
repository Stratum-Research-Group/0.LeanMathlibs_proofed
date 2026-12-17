import Mathlib
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem localization_equiv_of_sandwich (R₀ T : Subalgebra A K) (hRT : R₀ ≤ T) (P : Ideal T) [P.IsPrime] {d : K} (hd : d ∈ R₀)
    (hdP : (⟨d, hRT hd⟩ : T) ∉ P) (hT : ∀ x ∈ T, ∃ n : ℕ, d ^ n * x ∈ R₀) :
    Nonempty (Localization.AtPrime (P.comap (Subalgebra.inclusion hRT)) ≃+* Localization.AtPrime P) := by
  classical
  set ι : R₀ →+* T := (Subalgebra.inclusion hRT).toRingHom with hι
  let _ : Algebra R₀ (Localization.AtPrime P) :=
    ((algebraMap T (Localization.AtPrime P)).comp ι).toAlgebra
  have halg : ∀ y : R₀, algebraMap R₀ (Localization.AtPrime P) y =
      algebraMap T (Localization.AtPrime P) (ι y) := fun y => rfl
  have hιv : ∀ y : R₀, ((ι y : T) : K) = (y : K) := fun y => rfl
  have hmem : ∀ y : R₀, y ∈ (P.comap (Subalgebra.inclusion hRT)).primeCompl ↔ ι y ∉ P :=
    fun y => Iff.rfl
  set e : T := ⟨d, hRT hd⟩ with he
  have hpow : ∀ n : ℕ, e ^ n ∉ P := fun n h => hdP (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› n h)
  have hloc : IsLocalization (P.comap (Subalgebra.inclusion hRT)).primeCompl
      (Localization.AtPrime P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      rw [halg]
      exact IsLocalization.map_units (Localization.AtPrime P) (⟨ι y, (hmem y).1 hy⟩ : P.primeCompl)
    · intro z
      obtain ⟨⟨t, s⟩, hz⟩ := IsLocalization.surj P.primeCompl z
      obtain ⟨n, hn⟩ := hT (t : K) t.2
      obtain ⟨m, hm⟩ := hT ((s : T) : K) (s : T).2
      have ha : d ^ m * (d ^ n * (t : K)) ∈ R₀ := R₀.mul_mem (R₀.pow_mem hd m) hn
      have hb : d ^ n * (d ^ m * ((s : T) : K)) ∈ R₀ := R₀.mul_mem (R₀.pow_mem hd n) hm
      have hιa : ι ⟨_, ha⟩ = e ^ (n + m) * t := by
        apply Subtype.ext
        simp only [hιv, he, Subalgebra.coe_mul, Subalgebra.coe_pow, pow_add]
        ring
      have hιb : ι ⟨_, hb⟩ = e ^ (n + m) * (s : T) := by
        apply Subtype.ext
        simp only [hιv, he, Subalgebra.coe_mul, Subalgebra.coe_pow, pow_add]
        ring
      have hbm : (⟨_, hb⟩ : R₀) ∈ (P.comap (Subalgebra.inclusion hRT)).primeCompl := by
        rw [hmem, hιb]
        exact fun h => (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h).elim (hpow _) s.2
      refine ⟨⟨⟨_, ha⟩, ⟨_, hbm⟩⟩, ?_⟩
      simp only [halg, hιa, hιb, map_mul]
      rw [← hz]
      ring
    · intro x y hxy
      rw [halg, halg] at hxy
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hxy
      obtain ⟨n, hn⟩ := hT ((c : T) : K) (c : T).2
      have hcm : (⟨_, hn⟩ : R₀) ∈ (P.comap (Subalgebra.inclusion hRT)).primeCompl := by
        rw [hmem]
        have : ι ⟨_, hn⟩ = e ^ n * (c : T) := by
          apply Subtype.ext
          simp only [hιv, he, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [this]
        exact fun h => (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h).elim (hpow _) c.2
      refine ⟨⟨_, hcm⟩, ?_⟩
      apply Subtype.ext
      have hc' := congrArg (fun w : T => (w : K)) hc
      simp only [Subalgebra.coe_mul, hιv] at hc'
      simp only [Subalgebra.coe_mul]
      rw [mul_assoc, hc', ← mul_assoc]
  exact ⟨(IsLocalization.algEquiv (P.comap (Subalgebra.inclusion hRT)).primeCompl
    (Localization.AtPrime (P.comap (Subalgebra.inclusion hRT))) (Localization.AtPrime P)).toRingEquiv⟩

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
