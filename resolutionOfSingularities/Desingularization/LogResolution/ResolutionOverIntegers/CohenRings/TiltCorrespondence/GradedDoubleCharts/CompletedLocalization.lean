import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartAwayOfDvdLogCoords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
universe u

structure IsCompletedLocalization {S S' : Type u} [CommRing S] [CommRing S'] (θ : S →+* S') (cc : Ideal S) (h : S) : Prop where
  unit : IsUnit (θ h)
  dense : ∀ (M : ℕ) (z : S'), ∃ (s : S) (k : ℕ), z * θ h ^ k - θ s ∈ (cc.map θ) ^ M
  ker : ∀ (M : ℕ) (s : S), θ s ∈ (cc.map θ) ^ M → ∃ k : ℕ, h ^ k * s ∈ cc ^ M

section
variable {S S' : Type u} [CommRing S] [CommRing S'] {θ : S →+* S'} {cc : Ideal S} {h : S}

theorem exists_pow_mul_sub_pow_mul_mem_pow_of_sub_mem {h' : S} (hh : h' - h ∈ cc) (M k : ℕ) : ∃ a : S, h' ^ (M * k) - h ^ k * a ∈ cc ^ M := by
  obtain ⟨a, ha⟩ : h ∣ h' ^ M - (h' - h) ^ M := by
    have := sub_dvd_pow_sub_pow h' (h' - h) M
    rwa [sub_sub_cancel] at this
  have h1 : h' ^ M - h * a ∈ cc ^ M := by
    have : h' ^ M - h * a = (h' - h) ^ M := by rw [← ha]; ring
    rw [this]; exact Ideal.pow_mem_pow hh M
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (h' ^ M) (h * a) k
  refine ⟨a ^ k, ?_⟩
  rw [pow_mul, ← mul_pow, hb]
  exact Ideal.mul_mem_right _ _ h1

theorem IsCompletedLocalization.of_sub_mem (H : IsCompletedLocalization θ cc h) (hc : IsAdicComplete (cc.map θ) S') {h' : S} (hh : h' - h ∈ cc) : IsCompletedLocalization θ cc h' := by
  refine ⟨?_, fun M z => ?_, fun M s hs => ?_⟩
  · have hj : θ (h' - h) ∈ Ideal.jacobson (⊥ : Ideal S') :=
      IsAdicComplete.le_jacobson_bot (cc.map θ) (Ideal.mem_map_of_mem θ hh)
    obtain ⟨u, hu⟩ := H.unit
    have h1 := Ideal.mem_jacobson_bot.1 hj (↑u⁻¹ : S')
    have e : θ h' = (θ (h' - h) * ↑u⁻¹ + 1) * u := by
      rw [add_mul, mul_assoc, Units.inv_mul, mul_one, one_mul, hu, map_sub]; ring
    rw [e]; exact h1.mul u.isUnit
  · obtain ⟨s, k, hs⟩ := H.dense M z
    obtain ⟨a, ha⟩ := exists_pow_mul_sub_pow_mul_mem_pow_of_sub_mem hh M k
    have ha' : θ (h' ^ (M * k) - h ^ k * a) ∈ (cc.map θ) ^ M := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem θ ha
    refine ⟨s * a, M * k, ?_⟩
    have e : z * θ h' ^ (M * k) - θ (s * a) = z * θ (h' ^ (M * k) - h ^ k * a) + (z * θ h ^ k - θ s) * θ a := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha') (Ideal.mul_mem_right _ _ hs)
  · obtain ⟨k, hk⟩ := H.ker M s hs
    obtain ⟨a, ha⟩ := exists_pow_mul_sub_pow_mul_mem_pow_of_sub_mem hh M k
    refine ⟨M * k, ?_⟩
    have e : h' ^ (M * k) * s = (h' ^ (M * k) - h ^ k * a) * s + a * (h ^ k * s) := by ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hk)

theorem exists_eq_mul_add_pow_mul_of_mem_span_pair_pow {ρ x : S} (M : ℕ) {y : S} (hy : y ∈ Ideal.span {ρ, x} ^ M) : ∃ a b : S, y = ρ * a + x ^ M * b := by
  induction M generalizing y with
  | zero => exact ⟨0, y, by ring⟩
  | succ M ih =>
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun m hm n hn => ?_) ?_
    · obtain ⟨a, b, rfl⟩ := ih hm
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hn
      exact ⟨a * (c * ρ + d * x) + x ^ M * b * c, b * d, by ring⟩
    · rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
      exact ⟨a + c, b + d, by ring⟩

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (g : R) [IsLocalization.Away g R']

theorem exists_quotient_map_of_isCompletedLocalization {ρ x : S} (H : IsCompletedLocalization θ (Ideal.span {ρ, x}) h) (ρ' : S') (hρ : ρ' = θ ρ) (π : R)
    (ι : R →+* S ⧸ Ideal.span {ρ}) (hg : Ideal.Quotient.mk _ h = ι g)
    (hm : ∀ m : ℕ, (∀ s : S, ∃ r : R, ∃ y : S, Ideal.Quotient.mk _ s - ι r = Ideal.Quotient.mk _ (x ^ m * y)) ∧
      ∀ r : R, (∃ y : S, ι r = Ideal.Quotient.mk _ (x ^ m * y)) → ∃ z : R, r = π ^ m * z) :
    ∃ ι' : R' →+* S' ⧸ Ideal.span {ρ'},
      (∀ (r : R) (s : S), Ideal.Quotient.mk _ s = ι r → ι' (algebraMap R R' r) = Ideal.Quotient.mk _ (θ s)) ∧
      ∀ m : ℕ, (∀ s : S', ∃ r : R', ∃ y : S', Ideal.Quotient.mk _ s - ι' r = Ideal.Quotient.mk _ (θ x ^ m * y)) ∧
        ∀ r : R', (∃ y : S', ι' r = Ideal.Quotient.mk _ (θ x ^ m * y)) → ∃ z : R', r = algebraMap R R' π ^ m * z := by
  subst hρ
  let q : S ⧸ Ideal.span {ρ} →+* S' ⧸ Ideal.span {θ ρ} := Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp θ) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hq : ∀ s, q (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (θ s) := fun _ => rfl
  have hu : IsUnit ((q.comp ι) g) := by
    rw [RingHom.comp_apply, ← hg, hq]; exact H.unit.map _
  let ι' : R' →+* S' ⧸ Ideal.span {θ ρ} := IsLocalization.Away.lift g hu
  have hι : ∀ (r : R) (s : S), Ideal.Quotient.mk _ s = ι r → ι' (algebraMap R R' r) = Ideal.Quotient.mk _ (θ s) := by
    intro r s hs
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, ← hs, hq]
  have hmap : (Ideal.span {ρ, x}).map θ = Ideal.span {θ ρ, θ x} := by rw [Ideal.map_span, Set.image_pair]
  have h0 : ∀ a : S', Ideal.Quotient.mk (Ideal.span {θ ρ}) (θ ρ * a) = 0 := fun a =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨gi, hgi⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R') g).exists_right_inv
  refine ⟨ι', hι, fun m => ⟨fun z => ?_, fun r' ⟨y', hy'⟩ => ?_⟩⟩
  · obtain ⟨s, k, hs⟩ := H.dense m z
    rw [hmap] at hs
    obtain ⟨a, b, hab⟩ := exists_eq_mul_add_pow_mul_of_mem_span_pair_pow m hs
    obtain ⟨r, y, hr⟩ := (hm m).1 s
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (ι' gi ^ k)
    obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (ι r)
    refine ⟨algebraMap R R' r * gi ^ k, (b + θ y) * v, ?_⟩
    have e1 : Ideal.Quotient.mk _ (θ h) * ι' gi = 1 := by rw [← hι g h hg, ← map_mul, hgi, map_one]
    have e2 := congrArg q hr
    rw [map_sub, ← hs₀, hq, hq, hq, ← hι r s₀ hs₀] at e2
    have e3 := congrArg (Ideal.Quotient.mk (Ideal.span {θ ρ})) hab
    rw [map_add, h0, zero_add] at e3
    have e4 : (Ideal.Quotient.mk (Ideal.span {θ ρ}) (θ h)) ^ k * ι' gi ^ k = 1 := by rw [← mul_pow, e1, one_pow]
    simp only [map_sub, map_mul, map_pow, map_add, hv] at e2 e3 ⊢
    linear_combination (ι' gi ^ k) * e3 + (ι' gi ^ k) * e2 - (Ideal.Quotient.mk (Ideal.span {θ ρ}) z) * e4
  · obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) r'
    simp only [map_pow] at hr
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ι r)
    have e1 : Ideal.Quotient.mk (Ideal.span {θ ρ}) (θ s) = Ideal.Quotient.mk _ (θ x ^ m * (y' * θ h ^ k)) := by
      rw [← hι r s hs, ← hr, map_mul, map_pow, hy', hι g h hg]
      simp only [map_mul, map_pow]; ring
    obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e1)
    obtain ⟨y, a, hy⟩ := H.dense m (y' * θ h ^ k)
    obtain ⟨w, b, hw⟩ := H.dense m w'
    have e2 : θ (h ^ (a + b) * s - x ^ m * y * h ^ b - ρ * w * h ^ a) ∈ ((Ideal.span {ρ, x}).map θ) ^ m := by
      have e : θ (h ^ (a + b) * s - x ^ m * y * h ^ b - ρ * w * h ^ a) =
          (θ x ^ m * θ h ^ b) * (y' * θ h ^ k * θ h ^ a - θ y) + (θ ρ * θ h ^ a) * (w' * θ h ^ b - θ w) := by
        simp only [map_sub, map_mul, map_pow]
        linear_combination (-(θ h ^ (a + b))) * hw'
      rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hw)
    obtain ⟨n, hn⟩ := H.ker m _ e2
    obtain ⟨c, d, hcd⟩ := exists_eq_mul_add_pow_mul_of_mem_span_pair_pow m hn
    obtain ⟨z, hz⟩ := (hm m).2 (g ^ (n + a + b) * r) ⟨d + h ^ n * y * h ^ b, by
      rw [map_mul, map_pow, ← hg, ← hs, ← map_pow, ← map_mul, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton'.2 ⟨c + h ^ n * w * h ^ a, by linear_combination -hcd⟩⟩
    refine ⟨algebraMap R R' z * gi ^ (n + a + b + k), ?_⟩
    have e3 := congrArg (algebraMap R R') hz
    simp only [map_mul, map_pow] at e3
    have e4 : algebraMap R R' g ^ (n + a + b + k) * gi ^ (n + a + b + k) = 1 := by rw [← mul_pow, hgi, one_pow]
    rw [pow_add (algebraMap R R' g) (n + a + b) k] at e4
    linear_combination (gi ^ (n + a + b + k)) * e3 + (algebraMap R R' g ^ (n + a + b) * gi ^ (n + a + b + k)) * hr - r' * e4

variable {Rb Rb' : Type u} [CommRing Rb] [CommRing Rb'] [Algebra Rb Rb'] (hb : Rb) [IsLocalization.Away hb Rb']

theorem exists_surjective_map_localization_ker_eq_span (π : R) (πb : Rb) (e : R →+* Rb ⧸ Ideal.span {πb}) (hs : Function.Surjective e)
    (hk : RingHom.ker e = Ideal.span {π}) (hg : e g = Ideal.Quotient.mk _ hb) :
    ∃ e' : R' →+* Rb' ⧸ Ideal.span {algebraMap Rb Rb' πb}, Function.Surjective e' ∧
      RingHom.ker e' = Ideal.span {algebraMap R R' π} ∧
      ∀ (r : R) (b : Rb), e r = Ideal.Quotient.mk _ b → e' (algebraMap R R' r) = Ideal.Quotient.mk _ (algebraMap Rb Rb' b) := by
  let q : Rb ⧸ Ideal.span {πb} →+* Rb' ⧸ Ideal.span {algebraMap Rb Rb' πb} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap Rb Rb')) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hu : IsUnit ((q.comp e) g) := by
    rw [RingHom.comp_apply, hg]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Rb') hb).map (Ideal.Quotient.mk _)
  let e' : R' →+* Rb' ⧸ Ideal.span {algebraMap Rb Rb' πb} := IsLocalization.Away.lift g hu
  have he : ∀ (r : R) (b : Rb), e r = Ideal.Quotient.mk _ b →
      e' (algebraMap R R' r) = Ideal.Quotient.mk _ (algebraMap Rb Rb' b) := fun r b h => by
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, h]; rfl
  obtain ⟨gi, hgi⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R') g).exists_right_inv
  have e1 : Ideal.Quotient.mk _ (algebraMap Rb Rb' hb) * e' gi = 1 := by rw [← he g hb hg, ← map_mul, hgi, map_one]
  refine ⟨e', fun z => ?_, le_antisymm (fun r' hr' => ?_) ?_, he⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers hb) z
    simp only [map_pow] at hz
    obtain ⟨r, hr⟩ := hs (Ideal.Quotient.mk _ b)
    refine ⟨algebraMap R R' r * gi ^ k, ?_⟩
    rw [map_mul, map_pow, he r b hr, ← hz, map_mul, map_pow, mul_assoc, ← mul_pow, e1, one_pow, mul_one]
  · obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) r'
    simp only [map_pow] at hr
    obtain ⟨b, hb'⟩ := Ideal.Quotient.mk_surjective (e r)
    have h1 : Ideal.Quotient.mk (Ideal.span {algebraMap Rb Rb' πb}) (algebraMap Rb Rb' b) = 0 := by
      rw [← he r b hb'.symm, ← hr, map_mul, (RingHom.mem_ker).1 hr', zero_mul]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    obtain ⟨⟨c₀, ⟨_, l, rfl⟩⟩, hc₀⟩ := IsLocalization.surj (Submonoid.powers hb) c
    simp only [map_pow] at hc₀
    have h2 : algebraMap Rb Rb' (hb ^ l * b) = algebraMap Rb Rb' (c₀ * πb) := by
      simp only [map_mul, map_pow]; rw [← hc, ← hc₀]; ring
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers hb) Rb').1 h2
    have h3 : g ^ (n + l) * r ∈ RingHom.ker e := by
      rw [RingHom.mem_ker, map_mul, map_pow, hg, ← hb', ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton'.2 ⟨hb ^ n * c₀, by simp only at hn; linear_combination -hn⟩
    rw [hk] at h3
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h3
    refine Ideal.mem_span_singleton'.2 ⟨algebraMap R R' d * gi ^ (n + l + k), ?_⟩
    have e3 := congrArg (algebraMap R R') hd
    simp only [map_mul, map_pow] at e3
    have e4 : algebraMap R R' g ^ (n + l + k) * gi ^ (n + l + k) = 1 := by rw [← mul_pow, hgi, one_pow]
    rw [pow_add (algebraMap R R' g) (n + l) k] at e4
    linear_combination (gi ^ (n + l + k)) * e3 - (algebraMap R R' g ^ (n + l) * gi ^ (n + l + k)) * hr + r' * e4
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      he π 0 (by rw [map_zero, ← RingHom.mem_ker, hk]; exact Ideal.mem_span_singleton_self _), map_zero, map_zero]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
