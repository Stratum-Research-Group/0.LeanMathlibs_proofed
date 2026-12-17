import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.LogMonomials

theorem le_sq_of_formallySmooth_quotient {P B : Type u} [CommRing P] [CommRing B] [Algebra P B] [Algebra.FormallyUnramified P B] (q : Ideal B)
    [Algebra.FormallySmooth P (B ⧸ q)] : q ≤ q ^ 2 := by
  have hle : q ^ 2 ≤ q := Ideal.pow_le_self two_ne_zero
  let g : (B ⧸ q ^ 2) →ₐ[P] (B ⧸ q) := Ideal.Quotient.factorₐ P hle
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hle
  have hker : ∀ z : B ⧸ q ^ 2, g z = 0 → ∃ b ∈ q, z = Ideal.Quotient.mk _ b := by
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨b, ?_, rfl⟩
    have : g (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk q b := rfl
    rw [this] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.1 hz
  have hnil : IsNilpotent (RingHom.ker (g : (B ⧸ q ^ 2) →+* (B ⧸ q))) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    refine (pow_two _).le.trans (Ideal.mul_le.2 ?_)
    intro z hz w hw
    obtain ⟨b, hb, rfl⟩ := hker z hz
    obtain ⟨c, hc, rfl⟩ := hker w hw
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hb hc
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P (B ⧸ q)) g hg hnil
  have hs : g.comp s = AlgHom.id P _ := Algebra.FormallySmooth.comp_liftOfSurjective _ g hg hnil
  have heq : Ideal.Quotient.mkₐ P (q ^ 2) = s.comp (Ideal.Quotient.mkₐ P q) := by
    refine Algebra.FormallyUnramified.lift_unique' g hnil _ _ ?_
    rw [← AlgHom.comp_assoc, hs]
    ext x; rfl
  intro x hx
  have h1 := AlgHom.congr_fun heq x
  have h2 : (Ideal.Quotient.mkₐ P q) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
  rw [AlgHom.comp_apply, h2, map_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

theorem exists_not_mem_mul_eq_zero_of_etale {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (P B : Type u) [CommRing P] [CommRing B] [IsDomain P] [IsIntegrallyClosed P] [Algebra vk.integer P]
    [Algebra.FiniteType vk.integer P] [Algebra P B] [Algebra.Etale P B] (𝔭 : Ideal B) [h𝔭 : 𝔭.IsPrime]
    (a b s : B) (hs : s ∉ 𝔭) (h : s * (a * b) = 0) : ∃ t, t ∉ 𝔭 ∧ (t * a = 0 ∨ t * b = 0) := by
  obtain ⟨q, hq, hq𝔭⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ 𝔭)
  have : q.IsPrime := hq.1.1
  have hinj : Function.Injective (algebraMap P (B ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hxq : algebraMap P B x ∈ q := Ideal.Quotient.eq_zero_iff_mem.1 hx
    have hnz : algebraMap P B x ∈ nonZeroDivisors B := by
      have : Module.IsTorsionFree P B := inferInstance
      rw [mem_nonZeroDivisors_iff_right]
      intro z hz
      rw [mul_comm, ← Algebra.smul_def] at hz
      exact (smul_eq_zero.1 hz).resolve_left hx0
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq) hxq hnz
  have : Algebra.FiniteType P (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
  have : Algebra.FormallyUnramified P (B ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
  have : Algebra.Etale P (B ⧸ q) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective vk P (B ⧸ q) hinj inferInstance
  have hidem : IsIdempotentElem q := by
    refine le_antisymm Ideal.mul_le_right ?_
    rw [← pow_two]; exact le_sq_of_formallySmooth_quotient (P := P) q
  have hfg : q.FG := by
    have := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
    simpa using this
  obtain ⟨e, he, hqe⟩ := (Ideal.isIdempotentElem_iff_of_fg q hfg).1 hidem
  have heq : e ∈ q := by rw [hqe]; exact Ideal.mem_span_singleton_self e
  have hkill : ∀ z ∈ q, (1 - e) * z = 0 := by
    intro z hz
    rw [hqe, Ideal.mem_span_singleton'] at hz
    obtain ⟨c, rfl⟩ := hz
    have : e * e = e := he
    linear_combination (-c) * this
  have h1e : (1 - e) ∉ 𝔭 := fun h1 => h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔭.add_mem h1 (hq𝔭 heq)))
  have hmem : s * (a * b) ∈ q := h ▸ q.zero_mem
  have hsq : s ∉ q := fun h' => hs (hq𝔭 h')
  rcases (Ideal.IsPrime.mem_or_mem inferInstance ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hsq)) with ha | hb
  · exact ⟨1 - e, h1e, Or.inl (hkill a ha)⟩
  · exact ⟨1 - e, h1e, Or.inr (hkill b hb)⟩

end Desingularization.SemistableReduction.LevelSubrings.LogMonomials
