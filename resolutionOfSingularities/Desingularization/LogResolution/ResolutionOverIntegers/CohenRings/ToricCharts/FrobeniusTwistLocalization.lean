import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FrobeniusTwistInclusions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FrobeniusTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [Fact p.Prime]

section
variable (A : Type) (C : Type u) [CommRing A] [CommRing C] [Algebra A C] [CharP A p] [CharP C p]
  (z : Ideal C) [z.IsPrime]

noncomputable abbrev frobeniusTwistPrimeComplSubmonoid : Submonoid (TensorProduct A C (FrobeniusTwist p A)) := z.primeCompl.map (frobeniusTwistIncludeLeft (p := p) A C)

noncomputable abbrev FrobeniusTwistLocalization := Localization (frobeniusTwistPrimeComplSubmonoid (p := p) A C z)

noncomputable def frobeniusTwistLocalizationIncludeLeft : Localization.AtPrime z →+* FrobeniusTwistLocalization (p := p) A C z :=
  IsLocalization.lift (M := z.primeCompl) (S := Localization.AtPrime z)
    (g := (algebraMap _ (FrobeniusTwistLocalization (p := p) A C z)).comp (frobeniusTwistIncludeLeft (p := p) A C))
    (fun y => IsLocalization.map_units (FrobeniusTwistLocalization (p := p) A C z)
      (⟨frobeniusTwistIncludeLeft (p := p) A C y, Submonoid.mem_map_of_mem _ y.2⟩ : frobeniusTwistPrimeComplSubmonoid (p := p) A C z))

theorem isUnit_algebraMap_relativeFrobenius (y : frobeniusTwistPrimeComplSubmonoid (p := p) A C z) :
    IsUnit (((algebraMap C (Localization.AtPrime z)).comp (relativeFrobenius (p := p) A C)) y) := by
  obtain ⟨s, hs, hsy⟩ := y.2
  rw [RingHom.comp_apply, ← hsy, relativeFrobenius_frobeniusTwistIncludeLeft, map_pow]
  exact (IsLocalization.map_units (Localization.AtPrime z) (⟨s, hs⟩ : z.primeCompl)).pow p

noncomputable def localizedRelativeFrobenius : FrobeniusTwistLocalization (p := p) A C z →+* Localization.AtPrime z :=
  IsLocalization.lift (M := frobeniusTwistPrimeComplSubmonoid (p := p) A C z) (g := (algebraMap C (Localization.AtPrime z)).comp (relativeFrobenius (p := p) A C))
    (isUnit_algebraMap_relativeFrobenius A C z)

noncomputable def frobeniusTwistLocalizationIncludeRight : A →+* FrobeniusTwistLocalization (p := p) A C z := (algebraMap _ (FrobeniusTwistLocalization (p := p) A C z)).comp (frobeniusTwistIncludeRight (p := p) A C)

variable {A C z}

theorem frobeniusTwistLocalizationIncludeLeft_algebraMap (c : C) : frobeniusTwistLocalizationIncludeLeft (p := p) A C z (algebraMap C _ c) = algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (frobeniusTwistIncludeLeft (p := p) A C c) :=
  IsLocalization.lift_eq _ c

theorem localizedRelativeFrobenius_algebraMap (x : TensorProduct A C (FrobeniusTwist p A)) :
    localizedRelativeFrobenius (p := p) A C z (algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) x) = algebraMap C _ (relativeFrobenius (p := p) A C x) :=
  IsLocalization.lift_eq _ x

theorem charP_localizationAtPrime : CharP (Localization.AtPrime z) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (algebraMap C (Localization.AtPrime z)), CharP.cast_eq_zero, map_zero])

theorem localizedRelativeFrobenius_includeLeft (d : Localization.AtPrime z) : localizedRelativeFrobenius (p := p) A C z (frobeniusTwistLocalizationIncludeLeft (p := p) A C z d) = d ^ p := by
  haveI := charP_localizationAtPrime (p := p) (z := z)
  have : (localizedRelativeFrobenius (p := p) A C z).comp (frobeniusTwistLocalizationIncludeLeft (p := p) A C z) = frobenius (Localization.AtPrime z) p := by
    refine IsLocalization.ringHom_ext z.primeCompl (RingHom.ext fun c => ?_)
    simp only [RingHom.comp_apply, frobeniusTwistLocalizationIncludeLeft_algebraMap, localizedRelativeFrobenius_algebraMap, relativeFrobenius_frobeniusTwistIncludeLeft, map_pow, frobenius_def]
  simpa [frobenius_def] using RingHom.congr_fun this d

theorem localizedRelativeFrobenius_includeRight (a : A) : localizedRelativeFrobenius (p := p) A C z (frobeniusTwistLocalizationIncludeRight (p := p) A C z a) = algebraMap C _ (algebraMap A C a) := by
  rw [frobeniusTwistLocalizationIncludeRight, RingHom.comp_apply, localizedRelativeFrobenius_algebraMap, relativeFrobenius_frobeniusTwistIncludeRight]

theorem frobeniusTwistLocalizationIncludeLeft_algebraMap_algebraMap (a : A) :
    frobeniusTwistLocalizationIncludeLeft (p := p) A C z (algebraMap C _ (algebraMap A C a)) = frobeniusTwistLocalizationIncludeRight (p := p) A C z (a ^ p) := by
  rw [frobeniusTwistLocalizationIncludeLeft_algebraMap, frobeniusTwistIncludeLeft_algebraMap, frobeniusTwistLocalizationIncludeRight, RingHom.comp_apply]

theorem pow_eq_includeLeft_localizedRelativeFrobenius (x : FrobeniusTwistLocalization (p := p) A C z) : x ^ p = frobeniusTwistLocalizationIncludeLeft (p := p) A C z (localizedRelativeFrobenius (p := p) A C z x) := by
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (frobeniusTwistPrimeComplSubmonoid (p := p) A C z) x
  simp only at hms
  have hu : IsUnit ((algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (s : TensorProduct A C (FrobeniusTwist p A))) ^ p) :=
    (IsLocalization.map_units _ s).pow p
  have eL : (x * algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (s : TensorProduct A C (FrobeniusTwist p A))) ^ p =
      algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (frobeniusTwistIncludeLeft (p := p) A C (relativeFrobenius (p := p) A C m)) := by
    rw [hms, ← map_pow, pow_eq_frobeniusTwistIncludeLeft_relativeFrobenius]
  have eR : frobeniusTwistLocalizationIncludeLeft (p := p) A C z (localizedRelativeFrobenius (p := p) A C z x) *
      (algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (s : TensorProduct A C (FrobeniusTwist p A))) ^ p =
      algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (frobeniusTwistIncludeLeft (p := p) A C (relativeFrobenius (p := p) A C m)) := by
    rw [← map_pow, pow_eq_frobeniusTwistIncludeLeft_relativeFrobenius, ← frobeniusTwistLocalizationIncludeLeft_algebraMap, ← map_mul, ← localizedRelativeFrobenius_algebraMap, ← map_mul, hms, localizedRelativeFrobenius_algebraMap, frobeniusTwistLocalizationIncludeLeft_algebraMap]
  exact hu.mul_right_cancel (by rw [← mul_pow, eL, eR])

end

section

theorem exists_finset_sum_pow_mul_of_frobenius_finite {C : Type u} [CommRing C] [CharP C p] (hffin : (frobenius C p).Finite) :
    ∃ S : Finset C, ∀ c : C, ∃ f : C → C, c = ∑ b ∈ S, f b ^ p * b := by
  letI : Module C C := (frobenius C p).toAlgebra.toModule
  obtain ⟨S, hS⟩ := hffin.1
  refine ⟨S, fun c => ?_⟩
  have hc : c ∈ Submodule.span C (S : Set C) := by rw [hS]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hc
  refine ⟨f, ?_⟩
  rw [← hf]
  refine Finset.sum_congr rfl fun b _ => ?_
  change frobenius C p (f b) * b = f b ^ p * b
  rw [frobenius_def]

theorem exists_not_mem_of_bijective_localizedRelativeFrobenius (A : Type) (C : Type u) [CommRing A] [CommRing C] [Algebra A C] [CharP A p] [CharP C p]
    (z : Ideal C) [z.IsPrime] [IsNoetherianRing (TensorProduct A C (FrobeniusTwist p A))]
    (hffin : (frobenius C p).Finite) (hbij : Function.Bijective (localizedRelativeFrobenius (p := p) A C z)) :
    ∃ g g' : C, g ∉ z ∧ g' ∉ z ∧
      (∀ x, relativeFrobenius (p := p) A C x = 0 → (g ⊗ₜ[A] (1 : FrobeniusTwist p A)) * x = 0) ∧
      ∀ c : C, ∃ x, relativeFrobenius (p := p) A C x = g' * c := by
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian (RingHom.ker (relativeFrobenius (p := p) A C)) :
    (RingHom.ker (relativeFrobenius (p := p) A C)).FG)
  have hex : ∀ x ∈ F, ∃ s : C, s ∉ z ∧ frobeniusTwistIncludeLeft (p := p) A C s * x = 0 := by
    intro x hxF
    have hxK : x ∈ RingHom.ker (relativeFrobenius (p := p) A C) := hF ▸ Submodule.subset_span hxF
    have h0 : algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) x = 0 := by
      apply hbij.1
      rw [localizedRelativeFrobenius_algebraMap, map_zero, RingHom.mem_ker.mp hxK, map_zero]
    obtain ⟨⟨_, s, hs, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (frobeniusTwistPrimeComplSubmonoid (p := p) A C z) (FrobeniusTwistLocalization (p := p) A C z) x).mp h0
    exact ⟨s, hs, hm⟩
  choose s hs hsx using hex
  have hg : (∏ x ∈ F.attach, s x.1 x.2) ∈ z.primeCompl := prod_mem fun x _ => hs x.1 x.2
  have hloc : ∀ b : C, ∃ h : C, h ∉ z ∧ h ^ p * b ∈ (relativeFrobenius (p := p) A C).range := by
    intro b
    obtain ⟨w, hw⟩ := hbij.2 (algebraMap C (Localization.AtPrime z) b)
    obtain ⟨⟨m, s'⟩, hms⟩ := IsLocalization.surj (frobeniusTwistPrimeComplSubmonoid (p := p) A C z) w
    obtain ⟨s0, hs0, hss⟩ := s'.2
    have e1 := congrArg (localizedRelativeFrobenius (p := p) A C z) hms
    simp only at e1
    rw [map_mul, hw, localizedRelativeFrobenius_algebraMap, localizedRelativeFrobenius_algebraMap, ← hss, relativeFrobenius_frobeniusTwistIncludeLeft, ← map_mul] at e1
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists z.primeCompl (Localization.AtPrime z)).mp e1
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
    have htp : (t : C) ^ p = (t : C) ^ k * t := by rw [hk, pow_succ]
    refine ⟨t * s0, fun hm => ?_, frobeniusTwistIncludeLeft (p := p) A C t * m, ?_⟩
    · rcases ‹z.IsPrime›.mem_or_mem hm with h | h
      · exact t.2 h
      · exact hs0 h
    · rw [map_mul, relativeFrobenius_frobeniusTwistIncludeLeft]
      calc (t : C) ^ p * relativeFrobenius (p := p) A C m = (t : C) ^ k * (t * relativeFrobenius (p := p) A C m) := by rw [htp, mul_assoc]
        _ = (t : C) ^ k * (t * (b * s0 ^ p)) := by rw [ht]
        _ = ((t : C) * s0) ^ p * b := by rw [mul_pow, htp]; ring
  choose h hh hhb using hloc
  obtain ⟨S, hS⟩ := exists_finset_sum_pow_mul_of_frobenius_finite hffin
  have hG : (∏ b ∈ S, h b) ∈ z.primeCompl := prod_mem fun b _ => hh b
  refine ⟨∏ x ∈ F.attach, s x.1 x.2, (∏ b ∈ S, h b) ^ p, hg, fun hm => hG (‹z.IsPrime›.mem_of_pow_mem p hm), ?_, ?_⟩
  · intro x hx
    have hxK : x ∈ Submodule.span (TensorProduct A C (FrobeniusTwist p A)) (F : Set (TensorProduct A C (FrobeniusTwist p A))) := by
      rw [hF]; exact RingHom.mem_ker.mpr hx
    change frobeniusTwistIncludeLeft (p := p) A C (∏ x ∈ F.attach, s x.1 x.2) * x = 0
    refine Submodule.span_induction (p := fun x _ => frobeniusTwistIncludeLeft (p := p) A C (∏ x ∈ F.attach, s x.1 x.2) * x = 0)
      ?_ ?_ ?_ ?_ hxK
    · intro y hy
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x : F => s x.1 x.2) (Finset.mem_attach F ⟨y, hy⟩)
      rw [ht, map_mul, mul_comm (frobeniusTwistIncludeLeft (p := p) A C _), mul_assoc, hsx, mul_zero]
    · rw [mul_zero]
    · intro a b _ _ ha hb; rw [mul_add, ha, hb, add_zero]
    · intro a b _ hb; rw [smul_eq_mul, mul_left_comm, hb, mul_zero]
  · intro c
    obtain ⟨f, hf⟩ := hS c
    have hmem : (∏ b ∈ S, h b) ^ p * c ∈ (relativeFrobenius (p := p) A C).range := by
      rw [hf, Finset.mul_sum]
      refine Subring.sum_mem _ fun b hb => ?_
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem h hb
      have e : (∏ b ∈ S, h b) ^ p * (f b ^ p * b) = (t * f b) ^ p * (h b ^ p * b) := by
        rw [ht]; ring
      rw [e]
      exact Subring.mul_mem _ ⟨frobeniusTwistIncludeLeft (p := p) A C (t * f b), relativeFrobenius_frobeniusTwistIncludeLeft _⟩ (hhb b)
    exact hmem

end

end FrobeniusTwist
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
