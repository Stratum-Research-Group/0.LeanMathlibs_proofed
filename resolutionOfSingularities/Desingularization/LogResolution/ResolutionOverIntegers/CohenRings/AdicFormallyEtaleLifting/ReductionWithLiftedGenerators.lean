import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LiftingUniqueness

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

variable {S : Type v} [CommRing S] {p d : ℕ} {t : Fin d → S}
variable {D : Type u} [CommRing D]

theorem sup_span_natCast_pow_le (dd : Ideal D) {N : ℕ} (hN : (p : D) ^ N ∈ dd) :
    (dd ⊔ Ideal.span {(p : D)}) ^ (1 + N) ≤ dd := by
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le (by simp) ?_)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hN

theorem injective_toReductionWithLiftedGenerators (hs : IsPBasisSpanningModPrime p t) (dd : Ideal D) [IsHausdorff dd D] {N : ℕ}
    (hN : (p : D) ^ N ∈ dd) (I : Ideal D) (hI : I ≤ dd) : Function.Injective (toReductionWithLiftedGenerators t I) := by
  intro f g hfg
  have h1 : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp g :=
    congrArg (fun q => q.1.1) hfg
  have h2 : ∀ i, f (t i) = g (t i) := fun i => congrFun (congrArg (fun q => q.1.2) hfg) i
  have hK : ∀ s, f s - g s ∈ dd ⊔ Ideal.span {(p : D)} := fun s =>
    Ideal.mem_sup_left (hI (Ideal.Quotient.eq.mp (RingHom.congr_fun h1 s)))
  have hall := sub_mem_pow_of_sub_mem hs _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) f g h2 hK
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' dd
  intro n s
  rw [Ideal.Quotient.eq]
  have hle : (dd ⊔ Ideal.span {(p : D)}) ^ ((1 + N) * (n + 1)) ≤ dd ^ n := by
    rw [pow_mul]
    exact (Ideal.pow_right_mono (sup_span_natCast_pow_le dd hN) _).trans (Ideal.pow_le_pow_right (by omega))
  exact hle (hall _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) s)

theorem ker_quotientFactor_sup_pow_pow_eq_bot (dd I : Ideal D) (hI : I ≤ dd) (m : ℕ) :
    RingHom.ker (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)) ^ m = ⊥ := by
  have hle : RingHom.ker (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)) ≤
      I.map (Ideal.Quotient.mk (dd ^ m)) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.mem_sup] at hx
    obtain ⟨i, hi, e, he, rfl⟩ := hx
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr he, add_zero]
    exact Ideal.mem_map_of_mem _ hi
  refine le_bot_iff.mp ((Ideal.pow_right_mono hle m).trans ?_)
  rw [← Ideal.map_pow]
  exact (Ideal.map_mono (Ideal.pow_right_mono hI m)).trans (Ideal.map_quotient_self _).le

theorem natCast_pow_mul_eq_zero_in_quotient_pow (dd : Ideal D) {N : ℕ} (hN : (p : D) ^ N ∈ dd) (m : ℕ) :
    (p : D ⧸ dd ^ m) ^ (N * m) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (dd ^ m)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_mul]
  exact Ideal.pow_mem_pow hN m

theorem mk_sup_pow_eq_of_le (dd I : Ideal D) {m n : ℕ} (hle : m ≤ n) {y z : D}
    (h : Ideal.Quotient.mk (I ⊔ dd ^ n) y = Ideal.Quotient.mk (I ⊔ dd ^ n) z) :
    Ideal.Quotient.mk (I ⊔ dd ^ m) y = Ideal.Quotient.mk (I ⊔ dd ^ m) z := by
  rw [Ideal.Quotient.eq] at h ⊢
  exact sup_le_sup_left (Ideal.pow_le_pow_right hle) I h

theorem surjective_toReductionWithLiftedGenerators (hs : IsPBasisSpanningModPrime p t) (hE : HasNilpotentLiftingProperty.{u} p t) (dd : Ideal D) [IsAdicComplete dd D]
    {N : ℕ} (hN : (p : D) ^ N ∈ dd) (I : Ideal D) (hI : I ≤ dd) (hcl : IsAdicClosed dd I) :
    Function.Surjective (toReductionWithLiftedGenerators t I) := by
  rintro ⟨⟨φ0, a⟩, ha⟩
  have hex : ∀ m : ℕ, ∃ f : S →+* D ⧸ dd ^ m,
      (Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)).comp f =
        (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ dd ^ m)).comp φ0 ∧
      ∀ i, f (t i) = Ideal.Quotient.mk (dd ^ m) (a i) := by
    intro m
    refine hE (D ⧸ dd ^ m) (D ⧸ (I ⊔ dd ^ m)) _ (Ideal.Quotient.factor_surjective _)
      ⟨m, ker_quotientFactor_sup_pow_pow_eq_bot dd I hI m⟩ ⟨N * m, natCast_pow_mul_eq_zero_in_quotient_pow dd hN m⟩ _ _ ?_
    intro i
    simp only [RingHom.comp_apply, Ideal.Quotient.factor_mk, ← ha i]
  choose F hF1 hF2 using hex
  have key : ∀ m s (z : D), φ0 s = Ideal.Quotient.mk I z →
      Ideal.Quotient.factor (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m) (F m s) =
        Ideal.Quotient.mk (I ⊔ dd ^ m) z := by
    intro m s z hz
    rw [← RingHom.comp_apply, hF1 m, RingHom.comp_apply, hz, Ideal.Quotient.factor_mk]
  have hcomp : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow dd hle).comp (F n) = F m := by
    intro m n hle
    refine ringHom_eq_of_isNilpotent hs (RingHom.ker (Ideal.Quotient.factor
      (le_sup_right : dd ^ m ≤ I ⊔ dd ^ m)) ⊔ Ideal.span {(p : D ⧸ dd ^ m)})
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) ?_ _ _ ?_ ?_
    · refine ⟨m + N * m, le_bot_iff.mp (Ideal.sup_pow_add_le_pow_sup_pow.trans
        (sup_le (ker_quotientFactor_sup_pow_pow_eq_bot dd I hI m).le ?_))⟩
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot]
      exact natCast_pow_mul_eq_zero_in_quotient_pow dd hN m
    · intro i
      simp [hF2]
    · intro s
      refine Ideal.mem_sup_left ?_
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ0 s)
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (F n s)
      rw [key m s z hz.symm, RingHom.comp_apply, ← hy]
      have h2 := key n s z hz.symm
      rw [← hy, Ideal.Quotient.factor_mk] at h2
      simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
      exact mk_sup_pow_eq_of_le dd I hle h2
  let G : S →+* D := IsAdicComplete.liftRingHom dd F hcomp
  refine ⟨G, Subtype.ext (Prod.ext ?_ ?_)⟩
  · ext s
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ0 s)
    show Ideal.Quotient.mk I (G s) = φ0 s
    rw [← hz, Ideal.Quotient.eq]
    have hmem : G s - z ∈ ⨅ m : ℕ, (I ⊔ dd ^ m) := by
      refine Ideal.mem_iInf.mpr fun m => ?_
      rw [← Ideal.Quotient.eq]
      have := key m s z hz.symm
      rw [← IsAdicComplete.mk_liftRingHom dd F hcomp m s, Ideal.Quotient.factor_mk] at this
      exact this
    rw [hcl] at hmem
    exact hmem
  · funext i
    have := IsHausdorff.funext' dd (f := fun _ : Unit => G (t i)) (g := fun _ => a i)
      (fun n _ => by simp [G, IsAdicComplete.mk_liftRingHom, hF2])
    exact congrFun this ()

theorem bijective_toReductionWithLiftedGenerators (hS : IsPAdicPBasisPair p t) (hE : HasNilpotentLiftingProperty.{u} p t) (dd : Ideal D)
    [IsAdicComplete dd D] {N : ℕ} (hN : (p : D) ^ N ∈ dd) (I : Ideal D) (hI : I ≤ dd)
    (hcl : IsAdicClosed dd I) : Function.Bijective (toReductionWithLiftedGenerators t I) :=
  ⟨injective_toReductionWithLiftedGenerators (isPBasisSpanningModPrime_of_isPBasis hS.2.2) dd hN I hI,
    surjective_toReductionWithLiftedGenerators (isPBasisSpanningModPrime_of_isPBasis hS.2.2) hE dd hN I hI hcl⟩

theorem formallyEtaleAdicLifting_of_nilpotentLifting (p : ℕ) (h : NilpotentLiftingOfPAdicPBasisPair.{u, v} p) : FormallyEtaleAdicLifting.{u, v} p := by
  intro S _ d t hS D _ dd _ hc hN I hI hcl
  obtain ⟨N, hN⟩ := hN
  exact bijective_toReductionWithLiftedGenerators hS (h S d t hS) dd hN I hI hcl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting
