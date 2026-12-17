import Mathlib
import Foliation.AllRanks.Global.Stages.ChartZariskiMainInclusionProof
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ChartLocalization.integralClosureIn_isIntClosedInFracE (K : IntermediateField k E) (A : Subalgebra k K) (L0 : IntermediateField k E)
    (hKL0 : ∀ x : K, (x : E) ∈ L0) : IsIntClosedInFracE (integralClosureIn K A L0) := by
  intro x hx hi
  have hle : Statement.mapToExtension K A ≤ integralClosureIn K A L0 := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, hKL0 y⟩
    exact isIntegral_algebraMap (x := (⟨K.val y, ⟨y, hy, rfl⟩⟩ : Statement.mapToExtension K A))
  refine ⟨isIntegral_trans_of_le hle (fun t ht => ht.1) hi, ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact L0.div_mem ha.2 hb.2

theorem ChartLocalization.le_awayE_integralClosureIn_of_le_normE {K : IntermediateField k E} {A : Subalgebra k K} {B C : Subalgebra k E} {H : E}
    (hCA : C ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H) (hBC : B ≤ normE C)
    (hKB : ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B : Set E))
    (hH : H ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) (hH0 : H ≠ 0) :
    B ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H := by
  intro x hx
  have hx' := hBC hx
  have hice := isIntClosedInFracE_awayE (integralClosureIn_isIntClosedInFracE K A _ hKB) hH hH0
  refine hice x ?_ (isIntegral_mono_subalgebra hCA hx'.1)
  have h2 : x ∈ IntermediateField.adjoin k (C : Set E) := hx'.2
  rw [IntermediateField.mem_adjoin_iff_div] at h2
  obtain ⟨u, hu, v, hv, rfl⟩ := h2
  rw [Algebra.adjoin_eq] at hu hv
  by_cases hv0 : v = 0
  · exact ⟨0, (awayE _ H).zero_mem, 1, (awayE _ H).one_mem, one_ne_zero, by rw [hv0]; simp⟩
  · exact ⟨u, hCA hu, v, hCA hv, hv0, rfl⟩

set_option maxHeartbeats 2000000 in
theorem ChartLocalization.chartLeIntegralClosureBasicOpen_of_le_normE (K : IntermediateField k E) (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime)
    (B C : Subalgebra k E) (hCfg : C.FG) (hCB : C ≤ B) (hBC : B ≤ normE C)
    (hKB : ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B : Set E)) (Q : Ideal B) (hQ : Q.IsPrime)
    (M : Ideal (integralClosureIn K (Desingularization.LogRegularModels.localizationAt A p) (IntermediateField.adjoin k (B : Set E)))) (hM : M.IsMaximal)
    (hloc : locE B Q = locE _ M) :
    ∃ H ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)), H ≠ 0 ∧ H⁻¹ ∈ locE B Q ∧
      B ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H := by
  classical
  haveI : M.IsPrime := hM.isPrime

  let Mo : Submonoid E :=
    { carrier := {x | ∃ a : A, a ∉ p ∧ x = ((a : K) : E)}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, fun h => (hp.mem_or_mem h).elim ha hb, rfl⟩
      one_mem' := ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
  have hMoA : ∀ u ∈ Mo, u ∈ Statement.mapToExtension K A := by
    rintro _ ⟨a, _, rfl⟩; exact ⟨(a : K), a.2, rfl⟩
  have hST : ∀ c ∈ Statement.mapToExtension K (Desingularization.LogRegularModels.localizationAt A p), ∃ u ∈ Mo, u * c ∈ Statement.mapToExtension K A := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, t, ht, hrat⟩ := exists_eq_div_of_mem_locE A p hp hr
    have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
    refine ⟨((t : K) : E), ⟨t, ht, rfl⟩, ⟨(a : K), a.2, ?_⟩⟩
    show ((a : K) : E) = ((t : K) : E) * ((r : K) : E)
    have ht0' : ((t : K) : E) ≠ 0 := by simpa using ht0
    rw [hrat]; push_cast; field_simp [ht0']
  have hAA' : ∀ a : A, ((a : K) : E) ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)) := fun a =>
    ⟨by
      have e : ((a : K) : E) = algebraMap (Statement.mapToExtension K A) E ⟨((a : K) : E), ⟨(a : K), a.2, rfl⟩⟩ := rfl
      show IsIntegral _ _
      rw [e]; exact isIntegral_algebraMap, hKB (a : K)⟩
  have hclear : ∀ x ∈ integralClosureIn K (Desingularization.LogRegularModels.localizationAt A p) (IntermediateField.adjoin k (B : Set E)), ∃ a : A, a ∉ p ∧ ((a : K) : E) * x ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)) := by
    intro x hx
    obtain ⟨u, ⟨a, ha, rfl⟩, hu⟩ := exists_mul_isIntegral_of_denominators Mo hMoA hST hx.1
    exact ⟨a, ha, hu, (IntermediateField.adjoin k (B : Set E)).mul_mem (hKB (a : K)) hx.2⟩

  have hRloc : ∀ r ∈ Desingularization.LogRegularModels.localizationAt A p, ((r : K) : E) ∈ locE B Q := by
    intro r hr
    rw [hloc]
    refine Algebra.subset_adjoin (Or.inl ?_)
    refine ⟨?_, hKB r⟩
    have e : ((r : K) : E) = algebraMap (Statement.mapToExtension K (Desingularization.LogRegularModels.localizationAt A p)) E ⟨((r : K) : E), ⟨r, hr, rfl⟩⟩ := rfl
    show IsIntegral _ _
    rw [e]; exact isIntegral_algebraMap
  have hAinv : ∀ a : A, a ∉ p → (((a : K) : E))⁻¹ ∈ locE B Q := by
    intro a ha
    have h1 : (a : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
    simpa using hRloc _ h1

  have hgen : ∀ b ∈ B, ∃ nb ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)), ∃ db ∈ integralClosureIn K A (IntermediateField.adjoin k (B : Set E)), db ≠ 0 ∧ db⁻¹ ∈ locE B Q ∧ b = nb / db := by
    intro b hb
    have hb' : b ∈ locE B Q := Algebra.subset_adjoin (Or.inl hb)
    rw [hloc] at hb'
    obtain ⟨x, y, hy, hbxy⟩ := exists_eq_div_of_mem_locE _ M hM.isPrime hb'
    obtain ⟨ax, hax, hxA⟩ := hclear x x.2
    obtain ⟨ay, hay, hyA⟩ := hclear y y.2
    have hy0 : (y : E) ≠ 0 := fun h => hy (by rw [show y = 0 from Subtype.ext h]; exact M.zero_mem)
    have hax0 : ((ax : K) : E) ≠ 0 := by
      intro h; apply hax; rw [show ax = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem
    have hay0 : ((ay : K) : E) ≠ 0 := by
      intro h; apply hay; rw [show ay = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem
    refine ⟨((ax : K) : E) * x * ((ay : K) : E), (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).mul_mem hxA (hAA' ay),
      ((ay : K) : E) * y * ((ax : K) : E), (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).mul_mem hyA (hAA' ax),
      mul_ne_zero (mul_ne_zero hay0 hy0) hax0, ?_, ?_⟩
    · have hyinv : (y : E)⁻¹ ∈ locE B Q := by
        rw [hloc]; exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
      rw [mul_inv, mul_inv]
      exact (locE B Q).mul_mem ((locE B Q).mul_mem (hAinv ay hay) hyinv) (hAinv ax hax)
    · rw [hbxy]; field_simp
  obtain ⟨sB, hsB⟩ := hCfg
  choose! nb hnb db hdb hdb0 hdbinv hbnd using hgen
  have hsBB : ∀ b ∈ sB, b ∈ B := fun b hb => hCB (hsB ▸ Algebra.subset_adjoin hb)
  let H : E := ∏ b ∈ sB, db b
  refine ⟨H, (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).prod_mem fun b hb => hdb b (hsBB b hb),
    Finset.prod_ne_zero_iff.2 fun b hb => hdb0 b (hsBB b hb), ?_, ?_⟩
  · show (∏ b ∈ sB, db b)⁻¹ ∈ locE B Q
    rw [← Finset.prod_inv_distrib]
    exact (locE B Q).prod_mem fun b hb => hdbinv b (hsBB b hb)
  · have key : Algebra.adjoin k (sB : Set E) ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H := by
      refine Algebra.adjoin_le fun b hb => ?_
      have hprod : H = db b * ∏ b' ∈ sB.erase b, db b' := (Finset.mul_prod_erase sB _ hb).symm
      have h1 : ∏ b' ∈ sB.erase b, db b' ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b' hb' => hdb0 b' (hsBB b' (Finset.mem_of_mem_erase hb'))
      have e : b = nb b * (∏ b' ∈ sB.erase b, db b') * H⁻¹ := by
        rw [hprod]
        conv_lhs => rw [hbnd b (hsBB b hb)]
        field_simp [hdb0 b (hsBB b hb), h1]
      rw [e]
      exact (awayE _ H).mul_mem ((awayE _ H).mul_mem (le_awayE _ H (hnb b (hsBB b hb)))
        (le_awayE _ H ((integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).prod_mem
          fun b' hb' => hdb b' (hsBB b' (Finset.mem_of_mem_erase hb'))))) (inv_mem_awayE _ H)
    have hCA : C ≤ awayE (integralClosureIn K A (IntermediateField.adjoin k (B : Set E))) H := fun x hx => key (by rw [hsB]; exact hx)
    exact le_awayE_integralClosureIn_of_le_normE hCA hBC hKB ((integralClosureIn K A (IntermediateField.adjoin k (B : Set E))).prod_mem fun b hb => hdb b (hsBB b hb))
      (Finset.prod_ne_zero_iff.2 fun b hb => hdb0 b (hsBB b hb))

end Foliation.AllRanks.Global.Stages
