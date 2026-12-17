import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.LocalIntegralSpan
import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.ScaledGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.FiniteOverInt
section

universe u

section

variable {L : Type u} [Field L] [CharZero L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_finset_integral_span_over_int (Gs : Finset L)
    (hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b) :
    ∃ T : Finset L, (∀ t ∈ T, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) t) ∧
      ∀ x : L, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) x →
        x ∈ Submodule.span (Algebra.adjoin ℤ (Gs : Set L)) (T : Set L) := by
  classical
  set A := Algebra.adjoin ℤ (Gs : Set L)
  obtain ⟨n, hn, T0, hT0, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_span_of_isIntegral Gs hF
  have hP : ∀ q : ℕ, q.Prime → ∃ T : Finset L, (∀ t ∈ T, IsIntegral A t) ∧
      ∀ x : L, IsIntegral A x → ∃ e : ℤ, ¬ (q : ℤ) ∣ e ∧ (e : L) * x ∈ Submodule.span A (T : Set L) :=
    fun q hq => haveI : Fact q.Prime := ⟨hq⟩; _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_finset_integral_span_at_prime q Gs hF
  choose! Tq hTq hPq using hP
  refine ⟨T0 ∪ n.primeFactors.biUnion Tq, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact hT0 t h
    · obtain ⟨q, hq, htq⟩ := Finset.mem_biUnion.1 h
      exact hTq q (Nat.prime_of_mem_primeFactors hq) t htq
  · intro x hx
    set M := Submodule.span A ((T0 ∪ n.primeFactors.biUnion Tq : Finset L) : Set L)
    have hsub0 : Submodule.span A (T0 : Set L) ≤ M :=
      Submodule.span_mono (by intro t ht; simp only [Finset.coe_union, Set.mem_union]; left; exact ht)
    have hsubq : ∀ q ∈ n.primeFactors, Submodule.span A (Tq q : Set L) ≤ M := fun q hq =>
      Submodule.span_mono (by
        intro t ht
        simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
        right; exact ⟨q, hq, ht⟩)
    have hcast : ∀ (k : ℤ) {v : L}, v ∈ M → (k : L) * v ∈ M := fun k v hv =>
      M.smul_mem (⟨(k : L), intCast_mem _ _⟩ : A) hv
    let I : Ideal ℤ :=
      { carrier := {c | (c : L) * x ∈ M}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Int.cast_add, add_mul]; exact add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, Int.cast_mul, mul_assoc]; exact hcast c ha }
    have hmemI : ∀ c : ℤ, c ∈ I ↔ (c : L) * x ∈ M := fun c => Iff.rfl
    obtain ⟨e, he⟩ := hG x hx
    have hnI : ((n : ℤ) ^ e) ∈ I := by
      rw [hmemI]; push_cast; exact hsub0 he
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    have hdvd : ∀ c : ℤ, c ∈ I → d ∣ c := fun c hc => by
      rw [hd] at hc; exact Ideal.mem_span_singleton.1 hc
    have hd1 : d.natAbs = 1 := by
      by_contra h
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h
      have hdn := Int.natAbs_dvd_natAbs.2 (hdvd _ hnI)
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hdn
      have hqn : q ∣ n := hq.dvd_of_dvd_pow (hqd.trans hdn)
      have hqP : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, hn.ne'⟩
      obtain ⟨c, hqc, hcM⟩ := hPq q hq x hx
      have hcI : c ∈ I := (hmemI c).2 (hsubq q hqP hcM)
      exact hqc (Int.natCast_dvd.2 (hqd.trans (Int.natAbs_dvd_natAbs.2 (hdvd c hcI))))
    have h1 : (1 : ℤ) ∈ I := by
      rw [hd]
      exact Ideal.mem_span_singleton.2 (Int.natAbs_dvd_natAbs.1 (by rw [hd1]; exact one_dvd _))
    have := (hmemI 1).1 h1
    rwa [Int.cast_one, one_mul] at this

end

section

variable {A B : Type u} [CommRing A] [IsDomain A] [Algebra (ULift.{u} ℤ) A]
  [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_of_fractions_of_noetherian {L : Type u} [Field L] [CharZero L] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
    [IsNoetherianRing A] (hBL : Function.Injective (algebraMap B L))
    (hfrac : ∀ x : L, ∃ a a' : A, algebraMap A L a' ≠ 0 ∧ x = algebraMap A L a / algebraMap A L a')
    (s0 : Finset A) (hs0 : Algebra.adjoin (ULift.{u} ℤ) (s0 : Set A) = ⊤) :
    Module.Finite A B := by
  classical
  set Gs := s0.image (algebraMap A L)
  have hA'Z : ∀ x : L, x ∈ (algebraMap A L).range ↔ x ∈ Algebra.adjoin ℤ (Gs : Set L) := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      have ha : a ∈ Algebra.adjoin (ULift.{u} ℤ) (s0 : Set A) := by rw [hs0]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
      | algebraMap r =>
        have hr : r = ((r.down : ℤ) : ULift.{u} ℤ) := by ext; simp
        rw [hr, map_intCast, map_intCast]; exact intCast_mem _ _
      | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw
      | mul y w _ _ hy hw => rw [map_mul]; exact mul_mem hy hw
    · intro hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
        exact ⟨a, rfl⟩
      | algebraMap r => exact ⟨(r : A), by rw [map_intCast, eq_intCast]⟩
      | add y w _ _ hy hw => exact add_mem hy hw
      | mul y w _ _ hy hw => exact mul_mem hy hw
  have hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, a', h0, rfl⟩ := hfrac x
    exact ⟨_, (hA'Z _).1 ⟨a, rfl⟩, _, (hA'Z _).1 ⟨a', rfl⟩, h0, rfl⟩
  obtain ⟨T, -, hT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_finset_integral_span_over_int Gs hF
  set AZ := Algebra.adjoin ℤ (Gs : Set L)
  letI : Algebra A AZ := ((algebraMap A L).codRestrict AZ fun a => (hA'Z _).1 ⟨a, rfl⟩).toAlgebra
  haveI : IsScalarTower A AZ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hspan : ∀ x ∈ Submodule.span AZ (T : Set L), x ∈ Submodule.span A (T : Set L) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      obtain ⟨a, ha⟩ := (hA'Z c).2 c.2
      have : c • y = a • y := by
        show (c : L) * y = a • y
        rw [← ha, Algebra.smul_def]
      rw [this]; exact Submodule.smul_mem _ _ hy
  have hint : ∀ b : B, algebraMap B L b ∈ Submodule.span A (T : Set L) := by
    intro b
    have h1 : IsIntegral A (algebraMap B L b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)
    have h2 : IsIntegral AZ (algebraMap B L b) := h1.tower_top
    exact hspan _ (hT _ h2)
  let N := Submodule.span A (T : Set L)
  haveI : Module.Finite A N := Module.Finite.iff_fg.2 (Submodule.fg_span (Finset.finite_toSet T))
  haveI : IsNoetherian A N := isNoetherian_of_isNoetherianRing_of_finite A N
  let φ : B →ₗ[A] N := (IsScalarTower.toAlgHom A B L).toLinearMap.codRestrict N hint
  exact Module.Finite.of_injective φ (fun x y h => hBL (congrArg Subtype.val h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_integralClosure_of_fractions_of_finiteType_int [Algebra.FiniteType (ULift.{u} ℤ) A]
    (hk : Function.Injective (algebraMap (ULift.{u} ℤ) A))
    (hAB : Function.Injective (algebraMap A B))
    (hfr : ∀ b : B, ∃ a a' : A, algebraMap A B a' ≠ 0 ∧ algebraMap A B a' * b = algebraMap A B a) :
    Module.Finite A B := by
  classical
  have hBL : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  have hAL : Function.Injective (algebraMap A (FractionRing B)) := hBL.comp hAB
  haveI : CharZero (ULift.{u} ℤ) := ⟨fun a b h => by simpa using congrArg ULift.down h⟩
  haveI : CharZero A := charZero_of_injective_algebraMap (R := ULift.{u} ℤ) hk
  haveI : CharZero (FractionRing B) := charZero_of_injective_algebraMap (R := A) hAL
  haveI : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing (ULift.{u} ℤ) A
  have hBimg : ∀ b : B, ∃ a a' : A, algebraMap A (FractionRing B) a' ≠ 0 ∧
      algebraMap B (FractionRing B) b = algebraMap A _ a / algebraMap A (FractionRing B) a' := by
    intro b
    obtain ⟨a, a', h0, h⟩ := hfr b
    have h0' : algebraMap A (FractionRing B) a' ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
      exact fun h1 => h0 (hBL (by rw [h1, map_zero]))
    refine ⟨a, a', h0', ?_⟩
    rw [eq_div_iff h0', IsScalarTower.algebraMap_apply A B (FractionRing B) a,
      IsScalarTower.algebraMap_apply A B (FractionRing B) a', ← h, map_mul, mul_comm]
  have hfrac : ∀ x : FractionRing B, ∃ a a' : A, algebraMap A (FractionRing B) a' ≠ 0 ∧
      x = algebraMap A _ a / algebraMap A (FractionRing B) a' := by
    intro x
    obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hb2' : algebraMap B (FractionRing B) b2 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hb2 (hBL (by rw [h, map_zero]))
    obtain ⟨a1, a1', h1', e1⟩ := hBimg b1
    obtain ⟨a2, a2', h2', e2⟩ := hBimg b2
    have ha2 : algebraMap A (FractionRing B) a2 ≠ 0 := by
      intro h; apply hb2'; rw [e2, h, zero_div]
    refine ⟨a1 * a2', a1' * a2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h1' ha2
    · rw [e1, e2, map_mul, map_mul, div_div_div_eq]
  obtain ⟨s0, hs0⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (ULift.{u} ℤ) A).FG)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_of_fractions_of_noetherian (L := FractionRing B) hBL hfrac s0 hs0

end

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.FiniteOverInt
