import Foliation.AllRanks.Global.Stages.GaloisTwistIntoLocalRingStatement
import Foliation.AllRanks.Global.Stages.GaloisTwistOfPrimesStatement
import Foliation.AllRanks.Global.Stages.RingCoreFromTwist
import Foliation.AllRanks.Global.FieldCriterion.ZariskiMainGoingUpSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

private lemma mem_pset_iff_exists_mem {B : Subalgebra k E} {Q : Ideal B} {x : E} :
    x ∈ idealSet Q ↔ ∃ hx : x ∈ B, (⟨x, hx⟩ : B) ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, h, rfl⟩

private lemma pow_mul_mem_pset_iff {A : Subalgebra k E} {I : Ideal A} (hI : I.IsPrime) {u b : E} (hu : u ∈ A)
    (hb : b ∈ A) (huI : u ∉ idealSet I) (m : ℕ) : u ^ m * b ∈ idealSet I ↔ b ∈ idealSet I := by
  have e : ∀ h : u ^ m * b ∈ A, (⟨u ^ m * b, h⟩ : A) = (⟨u, hu⟩ : A) ^ m * ⟨b, hb⟩ :=
    fun _ => Subtype.ext (by simp)
  constructor
  · intro h
    obtain ⟨h0, h⟩ := mem_pset_iff_exists_mem.1 h
    rw [e h0] at h
    rcases hI.mem_or_mem h with h1 | h1
    · exact absurd ⟨_, hI.mem_of_pow_mem m h1, rfl⟩ huI
    · exact ⟨_, h1, rfl⟩
  · intro h
    obtain ⟨_, h⟩ := mem_pset_iff_exists_mem.1 h
    exact ⟨(⟨u, hu⟩ : A) ^ m * ⟨b, hb⟩, I.mul_mem_left _ h, by simp⟩

theorem zariski_main_over_intermediate {C F0 S : Subalgebra k E} (hCF : C ≤ F0) (hFS : F0 ≤ S) (hEt : IsEtaleOver C S) (hSfg : S.FG)
    (Q : Ideal S) (hQ : Q.IsPrime) :
    ∃ r ∈ S, r ∉ idealSet Q ∧ IsIntegral F0 r ∧ ∀ x ∈ S, ∃ m : ℕ, IsIntegral F0 (r ^ m * x) := by
  obtain ⟨r, hr, hrQ, hi, hall⟩ := FieldCriterion.exists_integral_pow_mul_of_isEtaleOver hEt Q hQ
  exact ⟨r, hr, hrQ, FieldCriterion.isIntegral_of_subalgebra_le hCF hi,
    fun x hx => (hall x hx).imp fun _ hm => FieldCriterion.isIntegral_of_subalgebra_le hCF hm⟩

theorem subalgebra_le_locE' (N : Subalgebra k E) (PP : Ideal N) : N ≤ locE N PP := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_locE_of_notMem_idealSet {N : Subalgebra k E} {PP : Ideal N} {b : E} (hb : b ∈ N) (hbP : b ∉ idealSet PP) :
    b⁻¹ ∈ locE N PP := by
  have hne : (⟨b, hb⟩ : N) ∉ PP := fun h => hbP ⟨_, h, rfl⟩
  exact Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, hne, rfl⟩)

theorem locE_isLocalization (N : Subalgebra k E) (PP : Ideal N) (hPP : PP.IsPrime) :
    letI := (Subalgebra.inclusion (subalgebra_le_locE' N PP)).toRingHom.toAlgebra
    IsLocalization PP.primeCompl (locE N PP) := by
  letI : Algebra N (locE N PP) := (Subalgebra.inclusion (subalgebra_le_locE' N PP)).toRingHom.toAlgebra
  show IsLocalization PP.primeCompl (locE N PP)
  have hne0 : ∀ s : N, s ∉ PP → (s : E) ≠ 0 := by
    intro s hs h
    apply hs
    rw [show s = 0 from Subtype.ext h]
    exact PP.zero_mem
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    have hsP : (s : E) ∉ idealSet PP := fun h => hs ((mem_pset_iff_exists_mem.1 h).2)
    refine isUnit_iff_exists_inv.2 ⟨⟨(s : E)⁻¹, inv_mem_locE_of_notMem_idealSet s.2 hsP⟩, ?_⟩
    apply Subtype.ext
    show (s : E) * (s : E)⁻¹ = 1
    exact mul_inv_cancel₀ (hne0 s hs)
  · intro z
    obtain ⟨a, b, hb, hz⟩ := (InvariantIdeals.mem_localizationAt_iff_div hPP).1 z.2
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    show (z : E) * (b : E) = (a : E)
    rw [hz, div_mul_cancel₀ _ (hne0 b hb)]
  · intro x y h
    refine ⟨1, ?_⟩
    have h' := congrArg (Subtype.val : locE N PP → E) h
    have hxy : x = y := Subtype.ext (by exact h')
    rw [hxy]

theorem mul_mem_idealSet {A : Subalgebra k E} (I : Ideal A) {c y : E} (hc : c ∈ A) (hy : y ∈ idealSet I) :
    c * y ∈ idealSet I := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨⟨c, hc⟩ * z, I.mul_mem_left _ hz, rfl⟩

theorem exists_localRing_locE_of_integrallyClosed (N : Subalgebra k E) (hN : ∀ x : E, IsIntegral N x → x ∈ N) (PP : Ideal N) (hPP : PP.IsPrime) :
    ∃ mLo : Ideal (locE N PP), mLo.IsPrime ∧ idealSet mLo ∩ (N : Set E) = idealSet PP ∧
      (∀ x ∈ locE N PP, x ∉ idealSet mLo → x⁻¹ ∈ locE N PP) ∧
      (∀ x : E, IsIntegral (locE N PP) x → x ∈ locE N PP) := by
  letI : Algebra N (locE N PP) := (Subalgebra.inclusion (subalgebra_le_locE' N PP)).toRingHom.toAlgebra
  haveI : IsLocalization PP.primeCompl (locE N PP) := locE_isLocalization N PP hPP
  haveI := hPP
  haveI : IsLocalization.AtPrime (locE N PP) PP := ‹IsLocalization PP.primeCompl (locE N PP)›
  haveI : IsLocalRing (locE N PP) := IsLocalization.AtPrime.isLocalRing (locE N PP) PP
  have hc := IsLocalization.AtPrime.under_maximalIdeal (locE N PP) PP
  have key : ∀ z : N, z ∈ PP ↔ algebraMap N (locE N PP) z ∈ IsLocalRing.maximalIdeal (locE N PP) := by
    intro z
    exact (Ideal.ext_iff.1 hc z).symm
  have hsPP : ∀ s : N, s ∉ PP → (s : E) ∉ idealSet PP := fun s hs h => hs ((mem_pset_iff_exists_mem.1 h).2)
  refine ⟨IsLocalRing.maximalIdeal _, (IsLocalRing.maximalIdeal.isMaximal _).isPrime, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hyN⟩
      refine ⟨⟨z, hyN⟩, (key _).2 ?_, rfl⟩
      have : algebraMap N (locE N PP) ⟨(z : E), hyN⟩ = z := Subtype.ext rfl
      rw [this]
      exact hz
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨⟨z, subalgebra_le_locE' N PP z.2⟩, ?_, rfl⟩, z.2⟩
      exact (key z).1 hz
  · intro x hx hxm
    have hu : IsUnit (⟨x, hx⟩ : locE N PP) := by
      by_contra h
      exact hxm ⟨_, (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h), rfl⟩
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 : x * (v : E) = 1 := congrArg Subtype.val hv
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact v.2
  · intro x hx
    haveI : IsScalarTower N (locE N PP) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization PP.primeCompl x hx
    have hmx' : IsIntegral N ((m : E) * x) := by
      have e : (⟨m, hm⟩ : PP.primeCompl) • x = (m : E) * x := rfl
      rwa [e] at hmx
    have h1 : (m : E) * x ∈ N := hN _ hmx'
    have hm0 : (m : E) ≠ 0 := by
      intro h
      apply hm
      rw [show m = 0 from Subtype.ext h]
      exact PP.zero_mem
    have hxe : x = ((m : E) * x) * (m : E)⁻¹ := by
      rw [mul_comm (m : E) x, mul_assoc, mul_inv_cancel₀ hm0, mul_one]
    rw [hxe]
    exact (locE N PP).mul_mem (subalgebra_le_locE' N PP h1) (inv_mem_locE_of_notMem_idealSet m.2 (hsPP m hm))

set_option maxHeartbeats 1000000 in

theorem galoisTwistIntoLocalRingExists_of_primesOverConjugate (hG : PrimesOverConjugateInIntegralClosure.{u}) : GaloisTwistIntoLocalRingExists.{u} := by
  unfold PrimesOverConjugateInIntegralClosure at hG
  unfold GaloisTwistIntoLocalRingExists
  intro k E _ _ _ hk0 hEc K hKE C F0 Nn B'' hKC hCF hF0n hFN hFB hBfg Q'' P'' hQ'' hP'' hEt hPQ
  obtain ⟨-, g0, hg0, hg0Q, hEtS⟩ := hEt
  have hBS : B'' ≤ awayE B'' g0 := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨Q, hQ, hQB⟩ := FieldCriterion.exists_prime_awayE_over hg0 Q'' hQ'' hg0Q
  have hSfg : (awayE B'' g0).FG := LocalGoodness.awayIn_fg B'' hBfg g0
  have hF0S : F0 ≤ awayE B'' g0 := hFB.trans hBS
  obtain ⟨r, hrS, hrQ, hrint, hrall⟩ := zariski_main_over_intermediate hCF hF0S hEtS hSfg Q hQ
  have hNt : Nn ≤ integralClosureSubalgebra Nn := fun x hx =>
    (isIntegral_algebraMap (R := Nn) (A := E) (x := ⟨x, hx⟩))
  have hF0Nt : integralClosureSubalgebra F0 ≤ integralClosureSubalgebra Nn := fun _ hx => FieldCriterion.isIntegral_of_subalgebra_le hFN hx
  obtain ⟨PP, hPP, hPPN⟩ := FieldCriterion.exists_prime_over_of_integral hNt (fun _ hy => hy) P'' hP''
  haveI := hPP
  let PP0 : Ideal (integralClosureSubalgebra F0) := PP.comap (Subalgebra.inclusion hF0Nt)
  have hPP0 : PP0.IsPrime := Ideal.comap_isPrime _ _
  have hPP0set : ∀ y, y ∈ idealSet PP0 ↔ y ∈ integralClosureSubalgebra F0 ∧ y ∈ idealSet PP := by
    intro y
    rw [mem_pset_iff_exists_mem, mem_pset_iff_exists_mem]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, hF0Nt hy, h⟩
    · rintro ⟨hy, _, h⟩
      exact ⟨hy, h⟩
  have hKF : ∀ a : K, (a : E) ∈ fracE F0 := by
    intro a
    obtain ⟨x, hx, y, hy, hy0, he⟩ := hKC a
    exact ⟨x, hCF hx, y, hCF hy, hy0, he⟩
  have hPQ' := Set.ext_iff.1 hPQ
  have hQB' := Set.ext_iff.1 hQB
  have hPPN' := Set.ext_iff.1 hPPN
  have hcond : idealSet PP0 ∩ (F0 : Set E) = idealSet Q ∩ (F0 : Set E) := by
    ext y
    constructor
    · rintro ⟨h1, hy⟩
      have hPy : y ∈ idealSet PP := ((hPP0set y).1 h1).2
      have h2 : y ∈ idealSet P'' := (hPPN' y).1 ⟨hPy, hFN hy⟩
      have h3 : y ∈ idealSet Q'' := ((hPQ' y).1 ⟨h2, hy⟩).1
      exact ⟨((hQB' y).2 h3).1, hy⟩
    · rintro ⟨h1, hy⟩
      have h2 : y ∈ idealSet Q'' := (hQB' y).1 ⟨h1, hFB hy⟩
      have h3 : y ∈ idealSet P'' := ((hPQ' y).2 ⟨h2, hy⟩).1
      have h4 : y ∈ idealSet PP := ((hPPN' y).2 h3).1
      have hyF : y ∈ integralClosureSubalgebra F0 := (isIntegral_algebraMap (R := F0) (A := E) (x := ⟨y, hy⟩))
      exact ⟨(hPP0set y).2 ⟨hyF, h4⟩, hy⟩
  obtain ⟨τ, hτfix, hτ⟩ := hG hk0 hEc K hKE F0 (awayE B'' g0) hKF hF0n hF0S hSfg Q PP0 hQ hPP0 hcond
  have hNtcl : ∀ x : E, IsIntegral (integralClosureSubalgebra Nn) x → x ∈ integralClosureSubalgebra Nn := fun _ hx =>
    FieldCriterion.isIntegral_trans_subalgebra hNt (fun _ hc => hc) hx
  obtain ⟨mLo, hmLo, hmN, hunit, hic⟩ := exists_localRing_locE_of_integrallyClosed (integralClosureSubalgebra Nn) hNtcl PP hPP
  have hmN' := Set.ext_iff.1 hmN
  have hNtLo : integralClosureSubalgebra Nn ≤ locE (integralClosureSubalgebra Nn) PP := subalgebra_le_locE' _ _
  have hτF0 : ∀ x ∈ F0, τ x = x := fun x hx =>
    hτfix x (IntermediateField.subset_adjoin k (F0 : Set E) hx)
  let φ : E →ₐ[F0] E := { τ.toRingEquiv.toRingHom with commutes' := fun c => hτF0 c c.2 }
  have hτint : ∀ z, IsIntegral F0 z → IsIntegral F0 (τ z) := fun _ hz => hz.map φ
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hrQ ⟨0, Q.zero_mem, rfl⟩
  have hτr0 : τ r ≠ 0 := (map_ne_zero τ).2 hr0
  have hτrNt : τ r ∈ integralClosureSubalgebra Nn := hF0Nt (hτint r hrint)
  have hτrm : τ r ∉ idealSet mLo := by
    intro h
    have h1 : τ r ∈ idealSet PP := (hmN' _).1 ⟨h, hτrNt⟩
    have h2 : τ r ∈ idealSet PP0 := (hPP0set _).2 ⟨hτint r hrint, h1⟩
    exact hrQ ((hτ r hrS hrint).1 h2)
  have hτrinv : (τ r)⁻¹ ∈ locE (integralClosureSubalgebra Nn) PP := hunit _ (hNtLo hτrNt) hτrm
  refine ⟨τ, hτfix, locE (integralClosureSubalgebra Nn) PP, mLo, hmLo, hNt.trans hNtLo, ?_, hunit, hic, ?_⟩
  · ext y
    constructor
    · rintro ⟨h1, hy⟩
      have h2 : y ∈ idealSet PP := (hmN' y).1 ⟨h1, hNt hy⟩
      exact ((hPPN' y).1 ⟨h2, hy⟩)
    · intro h
      obtain ⟨h2, hy⟩ := (hPPN' y).2 h
      exact ⟨((hmN' y).2 h2).1, hy⟩
  · intro x hx
    obtain ⟨m, hm⟩ := hrall x (hBS hx)
    have hyS : r ^ m * x ∈ awayE B'' g0 := (awayE B'' g0).mul_mem ((awayE B'' g0).pow_mem hrS m) (hBS hx)
    have hτy : τ (r ^ m * x) = τ r ^ m * τ x := by rw [map_mul, map_pow]
    have hτyNt : τ (r ^ m * x) ∈ integralClosureSubalgebra Nn := hF0Nt (hτint _ hm)
    have hτx : τ x = τ (r ^ m * x) * ((τ r)⁻¹) ^ m := by
      rw [hτy, inv_pow, mul_comm (τ r ^ m), mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hτr0), mul_one]
    have hτxLo : τ x ∈ locE (integralClosureSubalgebra Nn) PP := by
      rw [hτx]
      exact (locE (integralClosureSubalgebra Nn) PP).mul_mem (hNtLo hτyNt) ((locE (integralClosureSubalgebra Nn) PP).pow_mem hτrinv m)
    refine ⟨hτxLo, ?_⟩
    calc τ x ∈ idealSet mLo ↔ τ (r ^ m * x) ∈ idealSet mLo := by
          rw [hτy]
          exact (pow_mul_mem_pset_iff hmLo (hNtLo hτrNt) hτxLo hτrm m).symm
      _ ↔ τ (r ^ m * x) ∈ idealSet PP :=
          ⟨fun h => (hmN' _).1 ⟨h, hτyNt⟩, fun h => ((hmN' _).2 h).1⟩
      _ ↔ τ (r ^ m * x) ∈ idealSet PP0 :=
          ⟨fun h => (hPP0set _).2 ⟨hτint _ hm, h⟩, fun h => ((hPP0set _).1 h).2⟩
      _ ↔ r ^ m * x ∈ idealSet Q := hτ _ hyS hm
      _ ↔ x ∈ idealSet Q := pow_mul_mem_pset_iff hQ hrS (hBS hx) hrQ m
      _ ↔ x ∈ idealSet Q'' := ⟨fun h => (hQB' x).1 ⟨h, hx⟩, fun h => ((hQB' x).2 h).1⟩

end Foliation.AllRanks.Global.Stages

end
