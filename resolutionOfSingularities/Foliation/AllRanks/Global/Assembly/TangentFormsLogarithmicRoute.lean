import Foliation.AllRanks.Global.Assembly.TangentFormsPreserveChart
import Foliation.Compat.Regularity.RegularLocalRingIsDomain

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries IsLocalRing

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem logarithmic_of_prime_charZero [CharZero k] (O : Subalgebra k E) (θ : Derivation k E E) (hθ : ∀ z ∈ O, θ z ∈ O)
    (x : O) (hprime : (Ideal.span {x} : Ideal O).IsPrime)
    (hKr : ⨅ n : ℕ, (Ideal.span {x} : Ideal O) ^ n = ⊥)
    (f : O) (hf0 : f ≠ 0) (hfx : f ∈ (Ideal.span {x} : Ideal O)) (u : O) (hu : θ (f : E) = u * f) :
    ∃ w ∈ O, θ (x : E) = w * x := by
  classical
  set I : Ideal O := Ideal.span {x} with hI
  have hex : ∃ n : ℕ, f ∉ I ^ n := by
    by_contra h
    push_neg at h
    apply hf0
    have h1 : f ∈ ⨅ n : ℕ, I ^ n := by rw [Submodule.mem_iInf]; exact h
    rw [hKr] at h1
    exact Ideal.mem_bot.1 h1
  obtain ⟨n, hn, hmin⟩ : ∃ n, f ∉ I ^ n ∧ ∀ m < n, f ∈ I ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩

  obtain _ | a := n
  · exact (hn (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)).elim
  have ha : f ∈ I ^ a := hmin a (Nat.lt_succ_self a)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hfx)
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
  obtain ⟨g, hg⟩ := ha
  have hgI : g ∉ I := by
    intro hgI
    apply hn
    rw [← hg, pow_succ']
    exact Ideal.mul_mem_mul hgI (by rw [hI, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  have hx0 : (x : E) ≠ 0 := by
    intro h0
    have : x = 0 := Subtype.ext h0
    apply hf0
    rw [hI, this, Ideal.span_singleton_eq_bot.2 rfl] at hfx
    exact Ideal.mem_bot.1 hfx
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := Nat.exists_eq_succ_of_ne_zero ha0

  have hfE : (f : E) = (g : E) * (x : E) ^ (b + 1) := by
    rw [← hg]; push_cast; ring
  have hθf : θ (f : E) = θ (g : E) * (x : E) ^ (b + 1) + (g : E) * (((b + 1 : ℕ) : E) * (x : E) ^ b * θ (x : E)) := by
    rw [hfE, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have key : (g : E) * (((b + 1 : ℕ) : E) * θ (x : E)) = (x : E) * ((u : E) * g - θ (g : E)) := by
    have hpow : (x : E) ^ b ≠ 0 := pow_ne_zero _ hx0
    apply mul_left_cancel₀ hpow
    have h1 := hθf
    rw [hu, hfE] at h1
    linear_combination (-1 : E) * h1
  let t : O := ⟨θ (x : E), hθ _ x.2⟩
  let tg : O := ⟨θ (g : E), hθ _ g.2⟩
  have hmemI : g * (((b + 1 : ℕ) : O) * t) ∈ I := by
    have : g * (((b + 1 : ℕ) : O) * t) = x * (u * g - tg) := by
      apply Subtype.ext
      simpa [t, tg] using key
    rw [this, hI]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rcases hprime.mem_or_mem hmemI with h | h
  · exact absurd h hgI
  rcases hprime.mem_or_mem h with h | h
  ·
    have hunit : IsUnit (((b + 1 : ℕ) : O)) := by
      have hk : IsUnit (((b + 1 : ℕ) : k)) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero b))
      have := hk.map (algebraMap k O)
      rwa [map_natCast] at this
    exact absurd (Ideal.eq_top_of_isUnit_mem _ h hunit) hprime.ne_top
  · rw [hI, Ideal.mem_span_singleton'] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, w.2, by
      have := congrArg Subtype.val hw
      simpa [t] using this.symm⟩

theorem exists_fraction_of_mem_maximalIdeal_sq (B : Subalgebra k E) (m : Ideal B) [hm : m.IsPrime] [IsLocalRing (localizationAt B m)]
    (y : localizationAt B m) (hy : y ∈ maximalIdeal (localizationAt B m) ^ 2) :
    ∃ s t : B, s ∉ m ∧ t ∈ m ^ 2 ∧ (y : E) = t / s := by
  have hone : (1 : B) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hmax : ∀ z ∈ maximalIdeal (localizationAt B m), ∃ a s : B, s ∉ m ∧ a ∈ m ∧ (z : E) = a / s := by
    intro z hz
    have hz' : (z : E) ∈ (localizationAt B m : Set E) := z.2
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at hz'
    obtain ⟨a, s, hs, he⟩ := hz'
    refine ⟨a, s, hs, ?_, he⟩
    by_contra ha
    apply (mem_maximalIdeal _).1 hz
    have hs0 : (s : E) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
    have ha0 : (a : E) ≠ 0 := fun h0 => ha (by rw [show a = 0 from Subtype.ext h0]; exact m.zero_mem)
    have hinv : (s : E) / a ∈ localizationAt B m := by
      have : (s : E) / a ∈ (localizationAt B m : Set E) := by
        rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet]; exact ⟨s, a, ha, rfl⟩
      exact this
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    show (z : E) * ((s : E) / a) = 1
    rw [he]; field_simp
  rw [pow_two] at hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro z hz z' hz'
    obtain ⟨a, s, hs, ha, he⟩ := hmax z hz
    obtain ⟨a', s', hs', ha', he'⟩ := hmax z' hz'
    refine ⟨s * s', a * a', fun h => (hm.mem_or_mem h).elim hs hs', ?_, ?_⟩
    · rw [pow_two]; exact Ideal.mul_mem_mul ha ha'
    · push_cast; rw [he, he', div_mul_div_comm]
  · rintro z z' ⟨s, t, hs, ht, he⟩ ⟨s', t', hs', ht', he'⟩
    have hs0 : (s : E) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
    have hs0' : (s' : E) ≠ 0 := fun h0 => hs' (by rw [show s' = 0 from Subtype.ext h0]; exact m.zero_mem)
    refine ⟨s * s', t * s' + t' * s, fun h => (hm.mem_or_mem h).elim hs hs', ?_, ?_⟩
    · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ht) (Ideal.mul_mem_right _ _ ht')
    · push_cast; rw [he, he']; field_simp

end Foliation.AllRanks.Global.Assembly
