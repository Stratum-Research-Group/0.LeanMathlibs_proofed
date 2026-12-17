import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Mathlib.RingTheory.AdicCompletion.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.AdicCompleteLift
universe u

theorem sModEq_pow_smul_top_iff_sub_mem {D : Type u} [CommRing D] {I : Ideal D} {n : ℕ} {x y : D} :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule D D)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem exists_ringHom_comp_eq_of_isAdicComplete {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] (ι : A →+* B) (J : Ideal B)
    (πI : Ideal A) (I : Ideal D) [IsAdicComplete I D] (θ : A →+* D)
    (hsurj : ∀ (m : ℕ) (b : B), ∃ r, b - ι r ∈ J ^ m) (hinj : ∀ (m : ℕ) (r : A), ι r ∈ J ^ m → r ∈ πI ^ m)
    (hθ : ∀ a ∈ πI, θ a ∈ I) : ∃ σ : B →+* D, ∀ a, σ (ι a) = θ a := by
  classical
  have hθm : ∀ (m : ℕ), ∀ a ∈ πI ^ m, θ a ∈ I ^ m := by
    intro m a ha
    have hle : πI ≤ I.comap θ := fun x hx => hθ x hx
    have : πI ^ m ≤ (I ^ m).comap θ := by
      refine le_trans (Ideal.pow_right_mono hle m) ?_
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact Ideal.pow_right_mono Ideal.map_comap_le m
    exact this ha
  choose r hr using hsurj
  have happ : ∀ {m : ℕ} {b : B} {a a' : A}, b - ι a ∈ J ^ m → b - ι a' ∈ J ^ m → θ a - θ a' ∈ I ^ m := by
    intro m b a a' h h'
    have hm : ι (a - a') ∈ J ^ m := by
      have e : ι (a - a') = (b - ι a') - (b - ι a) := by rw [map_sub]; ring
      rw [e]; exact sub_mem h' h
    rw [← map_sub]; exact hθm m _ (hinj m _ hm)
  have hlim : ∀ b : B, ∃ L : D, ∀ n, θ (r n b) - L ∈ I ^ n := by
    intro b
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := fun n => θ (r n b)) (by
      intro m n hmn
      rw [sModEq_pow_smul_top_iff_sub_mem]
      exact happ (hr m b) (Ideal.pow_le_pow_right hmn (hr n b)))
    exact ⟨L, fun n => sModEq_pow_smul_top_iff_sub_mem.1 (hL n)⟩
  choose σf hσf using hlim
  have key : ∀ (b : B) (L : D), (∀ n, ∃ a, b - ι a ∈ J ^ n ∧ θ a - L ∈ I ^ n) → σf b = L := by
    intro b L h
    refine (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => ?_
    rw [sModEq_pow_smul_top_iff_sub_mem]
    obtain ⟨a, ha, haL⟩ := h n
    have h1 := hσf b n
    have h2 := happ (hr n b) ha
    have e : σf b - L = (θ a - L) - (θ (r n b) - σf b) + (θ (r n b) - θ a) := by ring
    rw [e]; exact add_mem (sub_mem haL h1) h2
  refine ⟨{ toFun := σf, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun a => ?_⟩
  · exact key 1 1 fun n => ⟨1, by simp, by simp⟩
  · intro x y
    refine key (x * y) (σf x * σf y) fun n => ⟨r n x * r n y, ?_, ?_⟩
    · have e : x * y - ι (r n x * r n y) = (x - ι (r n x)) * y + ι (r n x) * (y - ι (r n y)) := by
        rw [map_mul]; ring
      rw [e]; exact add_mem (Ideal.mul_mem_right _ _ (hr n x)) (Ideal.mul_mem_left _ _ (hr n y))
    · have e : θ (r n x * r n y) - σf x * σf y =
          (θ (r n x) - σf x) * θ (r n y) + σf x * (θ (r n y) - σf y) := by
        rw [map_mul]; ring
      rw [e]; exact add_mem (Ideal.mul_mem_right _ _ (hσf x n)) (Ideal.mul_mem_left _ _ (hσf y n))
  · exact key 0 0 fun n => ⟨0, by simp, by simp⟩
  · intro x y
    refine key (x + y) (σf x + σf y) fun n => ⟨r n x + r n y, ?_, ?_⟩
    · have e : x + y - ι (r n x + r n y) = (x - ι (r n x)) + (y - ι (r n y)) := by rw [map_add]; ring
      rw [e]; exact add_mem (hr n x) (hr n y)
    · have e : θ (r n x + r n y) - (σf x + σf y) = (θ (r n x) - σf x) + (θ (r n y) - σf y) := by
        rw [map_add]; ring
      rw [e]; exact add_mem (hσf x n) (hσf y n)
  · exact key (ι a) (θ a) fun n => ⟨a, by simp, by simp⟩

theorem exists_lift_quotientChart_of_isAdicComplete {p n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {A : Type u} [CommRing A]
    {πI : Ideal A} (fc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C A πI) {D : Type u} [CommRing D] (I : Ideal D) [IsAdicComplete I D]
    (θ : A →+* D) (hθ : ∀ a ∈ πI, θ a ∈ I) :
    ∃ σ : S ⧸ Ideal.span {C.definingEquation p} →+* D, ∀ a, σ (fc.ι a) = θ a := by
  refine exists_ringHom_comp_eq_of_isAdicComplete fc.ι (Ideal.span {Ideal.Quotient.mk _ C.monomial}) πI I θ ?_ ?_ hθ
  · intro m b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨r, y, h⟩ := (fc.modπ m).1 s
    refine ⟨r, ?_⟩
    rw [h, Ideal.span_singleton_pow, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro m r hr
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
    obtain ⟨z, hz⟩ := hr
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (fc.modπ m).2 r ⟨y, by rw [← hz, map_mul, map_pow, mul_comm]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.AdicCompleteLift
