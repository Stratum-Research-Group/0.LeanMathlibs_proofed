import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_away (A : Subalgebra Λ K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra Λ K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)

theorem mem_away_iff {A : Subalgebra Λ K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [e]
      exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (inv_mem_away A f) _) (le_away A f hn)

noncomputable def awayAlgebra (A : Subalgebra Λ K) (f : K) : Algebra A (away A f) :=
  (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra

theorem awayAlgebra_apply (A : Subalgebra Λ K) (f : K) (a : A) :
    ((@algebraMap A (away A f) _ _ (awayAlgebra A f) a : away A f) : K) = a := rfl

theorem isLocalization_away {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    @IsLocalization.Away A _ ⟨f, hf⟩ (away A f) _ (awayAlgebra A f) := by
  letI := awayAlgebra A f
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, inv_mem_away A f⟩, Subtype.ext ?_⟩)
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · intro z
    obtain ⟨n, hn⟩ := (mem_away_iff hf h0).1 z.2
    refine ⟨(⟨_, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show (z : K) * ((⟨f, hf⟩ ^ n : A) : K) = f ^ n * z
    rw [SubmonoidClass.coe_pow, mul_comm]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h2 : (x : K) = y := congrArg (fun z : away A f => (z : K)) hxy
    rw [Subtype.ext h2]

theorem isNoetherianRing_away {A : Subalgebra Λ K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) (hA : IsNoetherianRing A) :
    IsNoetherianRing (away A f) := by
  letI := awayAlgebra A f
  haveI := isLocalization_away hf h0
  exact IsLocalization.isNoetherianRing (Submonoid.powers (⟨f, hf⟩ : A)) (away A f) hA

end

section

theorem span_pair_pow_le_span_pow {S : Type*} [CommRing S] (F a : S) : ∀ m : ℕ, (Ideal.span {F, a}) ^ m ≤ Ideal.span {F, a ^ m}
  | 0 => by
    rw [pow_zero, pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  | m + 1 => by
    rw [pow_succ]
    refine (Ideal.mul_mono_left (span_pair_pow_le_span_pow F a m)).trans ?_
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hF : F ∈ Ideal.span {F, a ^ (m + 1)} := Ideal.subset_span (Set.mem_insert _ _)
    have ha : a ^ (m + 1) ∈ Ideal.span {F, a ^ (m + 1)} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    show x * y ∈ Ideal.span {F, a ^ (m + 1)}
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · exact Ideal.mul_mem_right _ _ hF
    · exact Ideal.mul_mem_right _ _ hF
    · exact Ideal.mul_mem_left _ _ hF
    · rw [← pow_succ]; exact ha

theorem span_pair_eq_of_eq_sub_mul {S : Type*} [CommRing S] (p F a g : S) (h : F = p - a * g) :
    Ideal.span {p, a} = Ideal.span {F, a} := by
  have ha1 : a ∈ Ideal.span {p, a} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hp1 : p ∈ Ideal.span {p, a} := Ideal.subset_span (Set.mem_insert _ _)
  have ha2 : a ∈ Ideal.span {F, a} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hF2 : F ∈ Ideal.span {F, a} := Ideal.subset_span (Set.mem_insert _ _)
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz <;> rw [hz]
    · have e : p = F + a * g := by rw [h]; ring
      rw [e]
      exact Ideal.add_mem _ hF2 (Ideal.mul_mem_right _ _ ha2)
    · exact ha2
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz <;> rw [hz]
    · rw [h]
      exact Ideal.sub_mem _ hp1 (Ideal.mul_mem_right _ _ ha1)
    · exact ha1

end

section
variable {L : Type u} [CommRing L] (cc : Ideal L) (hfg : cc.FG)
include hfg

theorem exists_sub_algebraMap_mem_map_pow (n : ℕ) (s' : AdicCompletion cc L) :
    ∃ x : L, s' - algebraMap L (AdicCompletion cc L) x ∈ (cc.map (algebraMap L (AdicCompletion cc L))) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n s')
  exact ⟨x, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq cc hfg s' x hx.symm⟩

theorem mem_pow_of_algebraMap_mem_map_pow (n : ℕ) (x : L)
    (hx : algebraMap L (AdicCompletion cc L) x ∈ (cc.map (algebraMap L (AdicCompletion cc L))) ^ n) : x ∈ cc ^ n := by
  have hev : AdicCompletion.eval cc L n (algebraMap L (AdicCompletion cc L) x) = Submodule.Quotient.mk x := by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow cc hfg _ hx] at hev
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 hev.symm
  rwa [smul_eq_mul, Ideal.mul_top] at h2

theorem mem_of_algebraMap_mem_map_of_pow_le (I : Ideal L) (n : ℕ) (hI : cc ^ n ≤ I) (x : L)
    (hx : algebraMap L (AdicCompletion cc L) x ∈ I.map (algebraMap L (AdicCompletion cc L))) : x ∈ I := by
  set ψ := algebraMap L (AdicCompletion cc L)
  set J := cc.map ψ
  let M : Ideal (AdicCompletion cc L) :=
    { carrier := {y | ∃ l ∈ I, y - ψ l ∈ J ^ n}
      add_mem' := by
        rintro a b ⟨l, hl, ha⟩ ⟨l', hl', hb⟩
        refine ⟨l + l', I.add_mem hl hl', ?_⟩
        have e : a + b - ψ (l + l') = (a - ψ l) + (b - ψ l') := by rw [map_add]; ring
        rw [e]
        exact Ideal.add_mem _ ha hb
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      smul_mem' := by
        rintro c y ⟨l, hl, hy⟩
        obtain ⟨l', hl'⟩ := exists_sub_algebraMap_mem_map_pow cc hfg n c
        refine ⟨l' * l, I.mul_mem_left _ hl, ?_⟩
        have e : c • y - ψ (l' * l) = (c - ψ l') * y + ψ l' * (y - ψ l) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hl') (Ideal.mul_mem_left _ _ hy) }
  have hle : I.map ψ ≤ M := Ideal.map_le_iff_le_comap.2 fun l hl => ⟨l, hl, by simp⟩
  obtain ⟨l, hl, h⟩ := hle hx
  rw [← map_sub] at h
  have h2 := hI (mem_pow_of_algebraMap_mem_map_pow cc hfg n _ h)
  have e : x = (x - l) + l := by ring
  rw [e]
  exact I.add_mem h2 hl

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChartAway
