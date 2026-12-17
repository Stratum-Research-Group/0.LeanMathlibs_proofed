import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_spec_face_of_isPositiveOrthant {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsChartPoint R) (hπR : π R ⊆ R)
    (C₀ : LogCoordinates R (π R)) (hs : IsPositiveOrthant C₀) (C : LogCoordinates R (π R)) (G : AddSubmonoid (Fin C.r → ℤ))
    (hGQ : G ≤ C.Q) (hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ G → a ∈ G) :
    ∃ η ∈ spec R, (∀ a ∈ G, IsUnitIn η (unitMonomial C.e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ G → ¬ IsUnitIn R' (unitMonomial C.e a)) ↔ R' ≤ η) := by
  classical
  have hx : ∀ i, C₀.boundaryEquation i ∈ R := MonomialDegreeIdeal.boundaryEquation_mem C₀ hs
  have hxc : ∀ c, monomial C₀.boundaryEquation c ∈ R := fun c =>
    Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _
  have L4 : ∀ c : Fin C₀.r → ℕ, ∃ b ∈ C.Q, ∃ u, IsUnitIn R u ∧ monomial C₀.boundaryEquation c = u * unitMonomial C.e b := by
    intro c
    have hc : (fun i => ((c i : ℕ) : ℤ)) ∈ C₀.Q := (hs _).2 fun i => Int.natCast_nonneg _
    have he : unitMonomial C₀.e (fun i => ((c i : ℕ) : ℤ)) = monomial C₀.boundaryEquation c := MonomialDegreeIdeal.coe_prod_chartUnits_zpow C₀ c
    have hsub := subset_radicalIn_unitMonomial C₀ hπR hc
    rw [he] at hsub
    obtain ⟨b, hb, u, hu, h⟩ := C.mono (monomial C₀.boundaryEquation c) (hxc c) (he ▸ Units.ne_zero _) hsub
    exact ⟨b, hb, u, hu, h⟩
  have L3 : ∀ a ∈ C.Q, ∃ c : Fin C₀.r → ℕ, ∃ u, IsUnitIn R u ∧ unitMonomial C.e a = u * monomial C₀.boundaryEquation c :=
    fun a ha => MonomialHull.exists_eq_mul_monomial_of_mem_boundaryMonoid C₀ hs ⟨C.mem a ha, Units.ne_zero _, subset_radicalIn_unitMonomial C hπR ha⟩
  let S : Set (Fin C₀.r) := {i | ∃ b ∈ C.Q, b ∉ G ∧ ∃ u, IsUnitIn R u ∧ C₀.boundaryEquation i = u * unitMonomial C.e b}
  have Kf : ∀ a ∈ G, ∀ c : Fin C₀.r → ℕ, ∀ u, IsUnitIn R u → unitMonomial C.e a = u * monomial C₀.boundaryEquation c →
      ∀ i, c i ≠ 0 → i ∉ S := by
    rintro a haG c u hu hac i hci ⟨b, hb, hbG, u', hu', hxi⟩
    obtain ⟨b', hb', v, hv, hc'⟩ := L4 (c - Pi.single i 1)
    have h2 : 1 * unitMonomial C.e a = (u * u' * v) * unitMonomial C.e (b + b') := by
      rw [one_mul, hac, eq_sub_single_add_single hci, monomial_add, monomial_single, hxi, hc', unitMonomial_add]; ring
    have hab := eq_of_mul_unitMonomial_eq C (hGQ haG) (C.Q.add_mem hb hb') isUnitIn_one (isUnitIn_mul (isUnitIn_mul hu hu') hv) h2
    exact hbG (hface b hb b' hb' (hab ▸ haG))
  have Kb : ∀ n, ∀ c : Fin C₀.r → ℕ, ∑ i, c i = n → (∀ i, c i ≠ 0 → i ∉ S) →
      ∀ b ∈ C.Q, ∀ u, IsUnitIn R u → monomial C₀.boundaryEquation c = u * unitMonomial C.e b → b ∈ G := by
    intro n
    induction n with
    | zero =>
      intro c hc _ b hb u hu h
      have hc0 : c = 0 := funext fun i => by
        have := (Finset.sum_eq_zero_iff.1 hc) i (Finset.mem_univ _); simpa using this
      rw [hc0, monomial_zero] at h
      have : b = 0 := eq_of_mul_unitMonomial_eq C hb C.Q.zero_mem hu isUnitIn_one (by rw [unitMonomial_zero, ← h, one_mul])
      rw [this]; exact G.zero_mem
    | succ n ih =>
      intro c hc hS b hb u hu h
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra hno; push Not at hno
        simp [hno] at hc
      obtain ⟨bi, hbi, ui, hui, hxi⟩ := L4 (Pi.single i 1)
      rw [monomial_single] at hxi
      have hbiG : bi ∈ G := by
        by_contra hn; exact hS i hi ⟨bi, hbi, hn, ui, hui, hxi⟩
      obtain ⟨b', hb', v, hv, hc'⟩ := L4 (c - Pi.single i 1)
      have hsum : ∑ j, (c - Pi.single i 1 : Fin C₀.r → ℕ) j = n := by
        have h3 := congrArg (fun f : Fin C₀.r → ℕ => ∑ j, f j) (eq_sub_single_add_single hi)
        simp only [Pi.add_apply, Finset.sum_add_distrib] at h3
        rw [Finset.sum_pi_single'] at h3
        simp only [Finset.mem_univ, if_true] at h3
        omega
      have hb'G := ih (c - Pi.single i 1) hsum
        (fun j hj => hS j (fun h0 => hj (by simp [h0]))) b' hb' v hv hc'
      have h4 : u * unitMonomial C.e b = (ui * v) * unitMonomial C.e (bi + b') := by
        rw [← h, eq_sub_single_add_single hi, monomial_add, monomial_single, hxi, hc', unitMonomial_add]; ring
      have := eq_of_mul_unitMonomial_eq C hb (C.Q.add_mem hbi hb') hu (isUnitIn_mul hui hv) h4
      rw [this]; exact G.add_mem hbiG hb'G
  let T : Set R := (fun i => (⟨C₀.boundaryEquation i, hx i⟩ : R)) '' S
  have hJP : faceIdeal R C.Q C.e G = Ideal.span T := by
    apply le_antisymm
    · rw [faceIdeal, Ideal.span_le]
      rintro y ⟨a, ha, haG, hy⟩
      obtain ⟨c, u, hu, hac⟩ := L3 a ha
      obtain ⟨i, hci, hiS⟩ : ∃ i, c i ≠ 0 ∧ i ∈ S := by
        by_contra hno; push Not at hno
        exact haG (Kb _ c rfl (fun i hi => hno i hi) a ha u⁻¹ (isUnitIn_inv hu)
          (by rw [hac, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]))
      have hy' : y = (⟨u, hu.1⟩ : R) * ⟨monomial C₀.boundaryEquation (c - Pi.single i 1), hxc _⟩ *
          ⟨C₀.boundaryEquation i, hx i⟩ := by
        apply Subtype.ext
        rw [hy, hac]
        show u * monomial C₀.boundaryEquation c = u * monomial C₀.boundaryEquation (c - Pi.single i 1) * C₀.boundaryEquation i
        conv_lhs => rw [eq_sub_single_add_single hci]
        rw [monomial_add, monomial_single]; ring
      rw [SetLike.mem_coe, hy']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hiS, rfl⟩)
    · rw [Ideal.span_le]
      rintro y ⟨i, ⟨b, hb, hbG, u, hu, hxi⟩, rfl⟩
      have : (⟨C₀.boundaryEquation i, hx i⟩ : R) = ⟨u, hu.1⟩ * ⟨unitMonomial C.e b, C.mem b hb⟩ := Subtype.ext hxi
      show (⟨C₀.boundaryEquation i, hx i⟩ : R) ∈ faceIdeal R C.Q C.e G
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, hb, hbG, rfl⟩)
  obtain ⟨-, hcolon, hprime⟩ := MonomialDegreeIdeal.monomialIdealIntersectColonPrime_of_isNoetherianRing k K π R C₀ hpt hs
  have hmemB : ∀ z : R, (z : K) ∈ boundaryStratumIdeal R C₀.boundaryEquation S ↔ z ∈ Ideal.span T := by
    intro z; rw [MonomialDegreeIdeal.boundaryStratumIdeal_eq_spanIn hx S]; exact MonomialDegreeIdeal.coe_mem_spanIn_iff _ z
  obtain ⟨h1, hmul⟩ := hprime S
  have hJprime : (Ideal.span T).IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]; intro h; exact h1 ((hmemB 1).2 h)
    · intro z w hzw
      rcases hmul z z.2 w w.2 ((hmemB (z * w)).2 hzw) with h | h
      · exact Or.inl ((hmemB z).1 h)
      · exact Or.inr ((hmemB w).1 h)
  refine exists_spec_of_faceIdeal_isPrime C.Q C.e G hGQ (fun a ha => C.mem a ha) (hJP ▸ hJprime) (fun a haG hmem => ?_)
  rw [hJP] at hmem
  obtain ⟨c, u, hu, hac⟩ := L3 a (hGQ haG)
  have hcS := Kf a haG c u hu hac
  have hxcJ : (⟨monomial C₀.boundaryEquation c, hxc c⟩ : R) ∈ Ideal.span T := by
    have : (⟨monomial C₀.boundaryEquation c, hxc c⟩ : R) =
        ⟨u⁻¹, (isUnitIn_inv hu).1⟩ * ⟨unitMonomial C.e a, C.mem a (hGQ haG)⟩ :=
      Subtype.ext (by
        show monomial C₀.boundaryEquation c = u⁻¹ * unitMonomial C.e a
        rw [hac, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul])
    rw [this]; exact Ideal.mul_mem_left _ _ hmem
  have hxcB := (hmemB _).2 hxcJ
  let E : Set (Fin C₀.r → ℕ) := {b | ∃ i ∈ S, b i ≠ 0}
  have hEup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E := fun a ⟨i, hi, hai⟩ b hab =>
    ⟨i, hi, fun h0 => hai (Nat.le_zero.1 (h0 ▸ hab i))⟩
  have hBE : boundaryStratumIdeal R C₀.boundaryEquation S ⊆ monomialIdeal R C₀.boundaryEquation E := by
    unfold boundaryStratumIdeal monomialIdeal spanIn
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨Pi.single i 1, ⟨i, hi, by simp⟩, (monomial_single _ i).symm⟩
  have hEB : monomialIdeal R C₀.boundaryEquation E ⊆ boundaryStratumIdeal R C₀.boundaryEquation S := by
    unfold boundaryStratumIdeal monomialIdeal spanIn
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, ⟨i, hi, hbi⟩, rfl⟩
    rw [eq_sub_single_add_single hbi, monomial_add, monomial_single]
    exact mul_mem_spanIn (hxc _) (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hEc : {b | b + c ∈ E} = E := by
    ext b
    simp only [Set.mem_ofPred_eq, E, Pi.add_apply]
    constructor
    · rintro ⟨i, hi, h⟩
      have : c i = 0 := by by_contra h0; exact hcS i h0 hi
      exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by omega⟩
  have h1E : (1 : K) ∈ {f | f ∈ R ∧ monomial C₀.boundaryEquation c * f ∈ monomialIdeal R C₀.boundaryEquation E} :=
    ⟨R.one_mem, by rw [mul_one]; exact hBE hxcB⟩
  rw [hcolon E c hEup, hEc] at h1E
  exact h1 (hEB h1E)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal
