import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace KernelLocalization
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} (hx : x ∈ localizationAt A P) :
    ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a
    obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
      push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
  | mul x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a
    obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩

theorem mem_span_singleton_of_forall_mem_spanIn {A : Subalgebra Λ K} (a f : A)
    (h : ∀ R ∈ spec A, (a : K) ∈ spanIn R {(f : K)}) : a ∈ Ideal.span {f} := by
  let I : Ideal A := Submodule.comap (LinearMap.toSpanSingleton A A a) (Ideal.span {f})
  have hI : ∀ x : A, x ∈ I ↔ x * a ∈ Ideal.span {f} := fun x => by
    exact Iff.rfl
  by_cases htop : I = ⊤
  · have := (hI 1).1 (htop ▸ Submodule.mem_top)
    simpa using this
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I htop
  have hR : localizationAt A P ∈ spec A := ⟨P, hP.isPrime, rfl⟩
  have h1 := h _ hR
  unfold spanIn at h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 h1)
  obtain ⟨c, b, hb, hcb⟩ := exists_eq_div_of_mem_localizationAt hP.isPrime r.2
  have hK : ((b * a : A) : K) = ((c * f : A) : K) := by
    have e1 : (r : K) * (f : K) = (a : K) := hr
    rw [hcb] at e1
    push_cast
    rw [← e1]
    field_simp [coe_ne_zero_of_not_mem hb]
  have hba : b * a = c * f := Subtype.ext hK
  exact (hb (hIP ((hI b).2 (by rw [hba]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))))).elim

end KernelLocalization

variable (p : ℕ) [Fact p.Prime]

theorem kerLeKerReductionOfBoundary (Λ : Type u) [CommRing Λ] : KerLeKerReductionOfBoundary p Λ := by
  intro kb _ red m t K _ _ π U c ek ht
  have hzero : ∀ s : c.S, s ∈ Ideal.span {(p : c.S), ∏ i, c.C.coord i ^ c.C.α i} →
      (Ideal.Quotient.mk _ s : QuotientPMonomial p c.C) = 0 := fun s hs => Ideal.Quotient.eq_zero_iff_mem.2 hs
  have key : Ideal.span (insert (p : Λ) (Set.range t)) ≤ RingHom.ker ((reductionModPMonomial c).comp (algebraMap Λ c.A)) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk _) p]
      exact hzero _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply]
      have hmem : algebraMap Λ c.A (t i) ∈ Ideal.span {∏ j, c.xA j ^ c.C.α j} := by
        refine KernelLocalization.mem_span_singleton_of_forall_mem_spanIn _ _ fun R hR => ?_
        have := ht R (c.sub hR) i
        rw [c.pi R hR] at this
        exact this
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
      have hf : c.fch.ι (∏ j, c.xA j ^ c.C.α j) ∈ Ideal.span {Ideal.Quotient.mk _ c.C.monomial} := by
        rw [← c.fch.hπ]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hf
      rw [← hy]
      show factorToModPMonomial p c.C (c.fch.ι (y * ∏ j, c.xA j ^ c.C.α j)) = 0
      rw [map_mul, ← hz, map_mul, map_mul, factorToModPMonomial, Ideal.Quotient.factor_mk,
        hzero c.C.monomial (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)), mul_zero, mul_zero]
  intro x hx
  rw [ek.ker] at hx
  exact key hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
