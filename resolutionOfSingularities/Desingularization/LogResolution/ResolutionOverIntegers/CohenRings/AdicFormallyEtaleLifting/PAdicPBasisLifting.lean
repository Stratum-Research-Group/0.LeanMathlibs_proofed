import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.SquareZeroLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

universe u v

theorem exists_lift_of_ker_inf_pow_eq_bot {p : ℕ} (hp : p.Prime) {S : Type v} [CommRing S] {d : ℕ} {t : Fin d → S}
    (hS : IsSMulRegular S (p : S))
    (hP : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) (N : ℕ) :
    ∀ (B C : Type u) [CommRing B] [CommRing C] (π : B →+* C), Function.Surjective π →
      ∀ J : Ideal B, (p : B) ∈ J → RingHom.ker π ≤ J → RingHom.ker π ⊓ J ^ N = ⊥ →
      ∀ (φ : S →+* C) (b : Fin d → B), (∀ i, π (b i) = φ (t i)) →
        ∃ f : S →+* B, π.comp f = φ ∧ ∀ i, f (t i) = b i := by
  induction N with
  | zero =>
    intro B C _ _ π hπ J _ _ hK φ b hb
    have hker : RingHom.ker π = ⊥ := by simpa using hK
    have hbij : Function.Bijective π := ⟨(RingHom.injective_iff_ker_eq_bot π).mpr hker, hπ⟩
    let e := RingEquiv.ofBijective π hbij
    refine ⟨e.symm.toRingHom.comp φ, ?_, fun i => ?_⟩
    · ext s
      change π (e.symm (φ s)) = φ s
      exact e.apply_symm_apply (φ s)
    · apply hbij.1
      change π (e.symm (φ (t i))) = π (b i)
      rw [hb i]; exact e.apply_symm_apply _
  | succ N ih =>
    intro B C _ _ π hπ J hpJ hKJ hK φ b hb
    set I : Ideal B := RingHom.ker π ⊓ J ^ N with hIdef
    have hIK : I ≤ RingHom.ker π := inf_le_left
    let π' : B ⧸ I →+* C := Ideal.Quotient.lift I π (fun a ha => hIK ha)
    have hπ'mk : ∀ x, π' (Ideal.Quotient.mk I x) = π x := fun x => rfl
    have hπ' : Function.Surjective π' := by
      intro c; obtain ⟨x, rfl⟩ := hπ c; exact ⟨Ideal.Quotient.mk I x, rfl⟩
    let J' := J.map (Ideal.Quotient.mk I)
    have hpJ' : (p : B ⧸ I) ∈ J' := by
      rw [← map_natCast (Ideal.Quotient.mk I)]; exact Ideal.mem_map_of_mem _ hpJ
    have hKJ' : RingHom.ker π' ≤ J' := by
      intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.mem_ker, hπ'mk] at hz
      exact Ideal.mem_map_of_mem _ (hKJ hz)
    have hK' : RingHom.ker π' ⊓ J' ^ N = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨hz1, hz2⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [SetLike.mem_coe, RingHom.mem_ker, hπ'mk] at hz1
      rw [SetLike.mem_coe, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        at hz2
      obtain ⟨j, hj, hjx⟩ := hz2
      have hji : j - x ∈ I := Ideal.Quotient.eq.mp hjx
      have hjk : j ∈ RingHom.ker π := by
        have := hIK hji
        rw [RingHom.mem_ker, map_sub, hz1, sub_zero] at this
        exact this
      have hjI : j ∈ I := ⟨hjk, hj⟩
      rw [Ideal.mem_bot, ← hjx, Ideal.Quotient.eq_zero_iff_mem]
      exact hjI
    obtain ⟨f', hf', hft'⟩ := ih (B ⧸ I) C π' hπ' J' hpJ' hKJ' hK' φ (fun i => Ideal.Quotient.mk I (b i))
      (fun i => by rw [hπ'mk]; exact hb i)
    have hmul : ∀ m ∈ I, ∀ m' ∈ I, m * m' ∈ RingHom.ker π ⊓ J ^ (N + 1) := by
      intro m hm m' hm'
      refine ⟨Ideal.mul_mem_left _ _ (hIK hm'), ?_⟩
      rw [pow_succ]; exact Ideal.mul_mem_mul hm.2 (hKJ (hIK hm'))
    obtain ⟨f, hf, hft⟩ := exists_lift_of_ker_sq_eq_zero (π := Ideal.Quotient.mk I) (φ := f') (b := b) hp
      (fun i => by rw [hft' i])
      (fun m hm m' hm' => by
        rw [Ideal.mk_ker] at hm hm'
        have := hmul m hm m' hm'
        rw [hK] at this; exact this)
      (fun m hm => by
        rw [Ideal.mk_ker] at hm
        have h1 : (p : B) * m ∈ RingHom.ker π ⊓ J ^ (N + 1) :=
          ⟨Ideal.mul_mem_left _ _ (hIK hm), by rw [pow_succ, mul_comm (p : B) m]; exact Ideal.mul_mem_mul hm.2 hpJ⟩
        rw [hK] at h1; exact h1)
      Ideal.Quotient.mk_surjective hS hP
    refine ⟨f, RingHom.ext fun s => ?_, hft⟩
    have := RingHom.congr_fun hf s
    simp only [RingHom.comp_apply] at this ⊢
    rw [← hπ'mk, this, ← RingHom.comp_apply π' f', hf']

theorem nilpotentLiftingOfPAdicPBasisPair (p : ℕ) (hp : p.Prime) : NilpotentLiftingOfPAdicPBasisPair.{u, v} p := by
  intro S _ d t hF B C _ _ π hπ hK hn φ b hb
  obtain ⟨hS, -, hP⟩ := hF
  obtain ⟨k, hk⟩ := hK
  obtain ⟨n, hn⟩ := hn
  let J := RingHom.ker π ⊔ Ideal.span {(p : B)}
  have hJ : J ^ (k + n) = ⊥ := by
    refine le_bot_iff.mp (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_)
    rw [Ideal.span_singleton_pow, hn, hk]
    simp
  exact exists_lift_of_ker_inf_pow_eq_bot hp hS hP (k + n) B C π hπ J (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    le_sup_left (by rw [hJ]; simp) φ b hb

theorem formallyEtaleAdicLifting (p : ℕ) (hp : p.Prime) : FormallyEtaleAdicLifting.{u, v} p :=
  formallyEtaleAdicLifting_of_nilpotentLifting p (nilpotentLiftingOfPAdicPBasisPair.{u, v} p hp)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting
