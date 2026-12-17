import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem mem_minimalPrimes_span_singleton_of_mem {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {a π : A} (hπ0 : π ≠ 0) {q : Ideal A}
    (hq : q ∈ (Ideal.span {a}).minimalPrimes) (hπ : π ∈ q) : q ∈ (Ideal.span {π}).minimalPrimes := by
  have : q.IsPrime := hq.1.1
  obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {π}) (J := q)
    ((Ideal.span_singleton_le_iff_mem q).2 hπ)
  have : q'.IsPrime := hq'.1.1
  rcases eq_or_lt_of_le hle with h | h
  · rw [← h]; exact hq'
  · exfalso
    have h1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) q hq
    have h2 : q'.height + 1 ≤ q.height := Ideal.height_add_one_le_of_lt_of_isPrime h
    have h3 : q'.height = 0 := by
      have h4 : q'.height + 1 ≤ 0 + 1 := by simpa using h2.trans h1
      have := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).1 h4
      exact le_antisymm this zero_le
    rw [Ideal.height_eq_zero_iff_eq_bot] at h3
    have : π ∈ q' := hq'.1.2 (Ideal.mem_span_singleton_self π)
    rw [h3] at this
    exact hπ0 this

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem mul_isUnitIn_subalgebra {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem inv_isUnitIn_subalgebra {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem finite_setOf_nonunits_eq_span_monomials (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hN : IsNoetherianRing A) {π : K} (hπA : π ∈ A) (hπ0 : π ≠ 0) :
    {ξ | ξ ∈ spec A ∧ nonunitsIn ξ = span ξ (nonunitsIn ξ ∩ monomials (fun S => span S {π}) ξ)}.Finite := by
  classical
  set π' : A := ⟨π, hπA⟩ with hπ'
  have hπ'0 : π' ≠ 0 := fun h => hπ0 (congrArg Subtype.val h)
  set PP : Set (Ideal A) := (Ideal.span {π'}).minimalPrimes with hPP
  have hPPf : PP.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  set T : Set (Ideal A) := ⋃ I ∈ {I | I ⊆ PP}, (sSup I).minimalPrimes with hT
  have hTf : T.Finite := hPPf.finite_subsets.biUnion fun I _ => Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  refine (hTf.image (localizationAt A)).subset ?_
  rintro ξ ⟨hξ, hm⟩
  have hLO : IsLocalizationOf A ξ := (hB.spec_iff.1 hξ).2
  obtain ⟨p, hp, hpU, hξp, -⟩ := hB.atPrime hLO.1 hξ
  refine ⟨p, ?_, hξp.symm⟩
  refine Set.mem_biUnion (x := {P | P ∈ PP ∧ P ≤ p}) (fun P hP => hP.1) ?_
  refine ⟨⟨hp, sSup_le fun P hP => hP.2⟩, ?_⟩
  rintro p' ⟨hp', hJ'⟩ hle
  have key : ∀ y ∈ Submodule.span ξ (nonunitsIn ξ ∩ monomials (fun S => span S {π}) ξ), ∃ a b : A, a ∈ p' ∧ b ∉ p ∧ y * (b : K) = (a : K) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem m hmm =>
      obtain ⟨⟨hmξ, hmU⟩, -, hm0, hrad⟩ := hmm
      obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span (Set.mem_singleton π) : π ∈ span ξ {π})
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
      obtain ⟨a, ha, b, hb, hbU, hab⟩ := hLO.2 m hmξ
      obtain ⟨c, hc, d, hd, hdU, hcd⟩ := hLO.2 (r : K) r.2
      have hbp : (⟨b, hb⟩ : A) ∉ p := fun h => (hpU _).1 h hbU
      have hdp : (⟨d, hd⟩ : A) ∉ p := fun h => (hpU _).1 h hdU
      have hap : (⟨a, ha⟩ : A) ∈ p := by
        rw [hpU]
        intro haU
        exact hmU (by rw [hab, div_eq_mul_inv]; exact mul_isUnitIn_subalgebra haU (inv_isUnitIn_subalgebra hbU))
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {(⟨a, ha⟩ : A)}) (J := p)
        ((Ideal.span_singleton_le_iff_mem p).2 hap)
      have : q.IsPrime := hq.1.1
      have haq : (⟨a, ha⟩ : A) ∈ q := hq.1.2 (Ideal.mem_span_singleton_self _)
      have heq : π' ^ n * ((⟨b, hb⟩ : A) * ⟨d, hd⟩) = ⟨c, hc⟩ * ⟨a, ha⟩ := by
        apply Subtype.ext
        show π ^ n * (b * d) = c * a
        rw [← hr, Subalgebra.smul_def, smul_eq_mul, hcd, hab]
        field_simp [hbU.2.1, hdU.2.1]
      have hπq : π' ∈ q := by
        have h1 : π' ^ n * ((⟨b, hb⟩ : A) * ⟨d, hd⟩) ∈ q := by rw [heq]; exact q.mul_mem_left _ haq
        rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› h1 with h | h
        · exact Ideal.IsPrime.mem_of_pow_mem ‹q.IsPrime› n h
        · exfalso
          rcases Ideal.IsPrime.mem_or_mem hp (hqp h) with h | h
          · exact hbp h
          · exact hdp h
      have hqPP : q ∈ PP := mem_minimalPrimes_span_singleton_of_mem hπ'0 hq hπq
      have hqs : q ≤ sSup {P | P ∈ PP ∧ P ≤ p} := le_sSup (show q ∈ {P | P ∈ PP ∧ P ≤ p} from ⟨hqPP, hqp⟩)
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hJ' (hqs haq), hbp, ?_⟩
      show m * b = a
      rw [hab]; field_simp [hbU.2.1]
    | zero => exact ⟨0, 1, p'.zero_mem, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h), by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, b, ha, hb, h1⟩ := hy
      obtain ⟨a', b', ha', hb', h2⟩ := hz
      refine ⟨a * b' + a' * b, b * b', p'.add_mem (p'.mul_mem_right _ ha) (p'.mul_mem_right _ ha'), fun h => ?_, ?_⟩
      · rcases Ideal.IsPrime.mem_or_mem hp h with h | h
        · exact hb h
        · exact hb' h
      · push_cast
        rw [← h1, ← h2]; ring
    | smul r y _ hy =>
      obtain ⟨a, b, ha, hb, h1⟩ := hy
      obtain ⟨c, hc, d, hd, hdU, hcd⟩ := hLO.2 (r : K) r.2
      have hdp : (⟨d, hd⟩ : A) ∉ p := fun h => (hpU _).1 h hdU
      refine ⟨⟨c, hc⟩ * a, ⟨d, hd⟩ * b, p'.mul_mem_left _ ha, fun h => ?_, ?_⟩
      · rcases Ideal.IsPrime.mem_or_mem hp h with h | h
        · exact hdp h
        · exact hb h
      · show (r • y) * (d * (b : K)) = c * (a : K)
        rw [Subalgebra.smul_def, smul_eq_mul, hcd, ← h1]
        field_simp [hdU.2.1]
  intro x hx
  have hxN : (x : K) ∈ nonunitsIn ξ := ⟨hLO.1 x.2, (hpU x).1 hx⟩
  rw [hm] at hxN
  obtain ⟨a, b, ha, hb, h1⟩ := key _ hxN
  have h2 : x * b = a := Subtype.ext h1
  rcases Ideal.IsPrime.mem_or_mem hp' (by rw [h2]; exact ha : x * b ∈ p') with h | h
  · exact h
  · exact absurd (hle h) hb
end

end Desingularization.SemistableReduction.LevelIdeals
