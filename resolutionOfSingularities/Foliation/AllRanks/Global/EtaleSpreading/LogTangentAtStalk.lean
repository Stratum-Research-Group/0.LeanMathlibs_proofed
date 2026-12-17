import Foliation.AllRanks.Global.EtaleSpreading.LogTangentSpread
import Foliation.AllRanks.Global.Assembly.TangentFormsLogarithmicRoute

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.EtaleSpreading

open Compat.Torification
open Statement.RationalCharts InvariantIdeals LocalGoodness Classical IsLocalRing

theorem isPartOfRegularSystem_not_mem_maximalIdeal_sq {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ι : Type*} [Fintype ι]
    (nb : ι → O) (h : CodimOne.Local.Statement.IsPartOfRegularSystem nb) (i : ι) : nb i ∉ maximalIdeal O ^ 2 := by
  intro hsq
  obtain ⟨e, nl, hspan, hcard⟩ := h
  set S : Finset O := (Finset.univ.image nb ∪ Finset.univ.image nl).erase (nb i) with hS
  have hSm : Ideal.span (S : Set O) ≤ maximalIdeal O := by
    rw [Ideal.span_le]
    intro x hx
    simp only [hS, Finset.coe_erase, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rw [← hspan]
    exact Ideal.subset_span hx.1
  have hmS : maximalIdeal O ≤ Ideal.span (S : Set O) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (I := maximalIdeal O)
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
    rw [← hspan, Ideal.span_le]
    intro x hx
    by_cases hxi : x = nb i
    · subst hxi
      apply Submodule.mem_sup_right
      rw [hspan, Ideal.smul_eq_mul, ← pow_two]
      exact hsq
    · apply Submodule.mem_sup_left
      apply Ideal.subset_span
      simp only [hS, Finset.coe_erase, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨hx, hxi⟩
  have heq : Ideal.span (S : Set O) = maximalIdeal O := le_antisymm hSm hmS
  have h1 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le S
  rw [heq] at h1
  have h2 := ringKrullDim_le_spanFinrank_maximalIdeal O
  rw [← hcard] at h2
  have h3 : Fintype.card ι + e ≤ (maximalIdeal O).spanFinrank := by exact_mod_cast h2
  have hmem : nb i ∈ Finset.univ.image nb ∪ Finset.univ.image nl :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem nb (Finset.mem_univ i))
  have h4 : S.card + 1 = (Finset.univ.image nb ∪ Finset.univ.image nl).card := Finset.card_erase_add_one hmem
  have h5 : (Finset.univ.image nb ∪ Finset.univ.image nl).card ≤ Fintype.card ι + e := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.card_image_le).trans (by rw [Finset.card_univ])
    · exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  omega

theorem derivation_prod_pow_of_logarithmic {k R : Type*} [Field k] [CommRing R] [Algebra k R] (D : Derivation k R R) {ι : Type*}
    (s : Finset ι) (x : ι → R) (a : ι → ℕ) (w : ι → R) (h : ∀ i, D (x i) = w i * x i) :
    D (∏ i ∈ s, x i ^ a i) = (∑ i ∈ s, (a i : R) * w i) * ∏ i ∈ s, x i ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow, h j,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (a j) with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨m, hm⟩ : ∃ m, a j = m + 1 := ⟨a j - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

set_option maxHeartbeats 1000000 in

theorem tsharp_eq_tto_of_monomial_centre [CharZero k] (O : Subalgebra k E) [IsRegularLocalRing O] {r : ℕ} (n : Fin r → E)
    (hnO : ∀ i, n i ∈ O) (nb : {i : Fin r // (n i)⁻¹ ∉ O} → O) (hnb : ∀ i, (nb i : E) = n i)
    (hbd : CodimOne.Local.Statement.IsPartOfRegularSystem nb) (P : Set E) (f u : E) (hf0 : f ≠ 0) (huO : u ∈ O) (hui : u⁻¹ ∈ O)
    (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hf : f = u * ∏ i, n i ^ a i) (hP : Desingularization.LogRegularModels.spanIn O P = Desingularization.LogRegularModels.spanIn O {f}) :
    foliationLogDerivations K F O P = logFoliationOn K F O nb := by
  let nO : Fin r → O := fun i => ⟨n i, hnO i⟩
  let uO : O := ⟨u, huO⟩
  let fO : O := uO * ∏ i, nO i ^ a i
  have hfO : (fO : E) = f := by rw [hf]; simp [fO, uO, nO]
  have hfO0 : fO ≠ 0 := fun h0 => hf0 (by rw [← hfO, h0]; rfl)
  have hu0 : u ≠ 0 := by
    intro h0; apply hf0; rw [hf, h0, zero_mul]
  have hfspan : ∀ x : O, (x : E) ∈ Desingularization.LogRegularModels.spanIn O P ↔ ∃ c : O, x = c * fO := by
    intro x
    rw [hP]
    change (x : E) ∈ Submodule.span O ({f} : Set E) ↔ _
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by rw [← hc, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, hfO])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, hfO]⟩
  ext V
  constructor
  · rintro ⟨hVF, hVP⟩
    refine ⟨fun j => ?_, hVF⟩
    obtain ⟨θ, hθF, hθ⟩ := hVF
    have hθO : ∀ z ∈ O, θ z ∈ O := fun z hz => by rw [hθ ⟨z, hz⟩]; exact (V ⟨z, hz⟩).2
    obtain ⟨w, hw⟩ := (hfspan (V fO)).1 (hVP fO ((hfspan fO).2 ⟨1, (one_mul _).symm⟩))
    set x : O := nb j with hx
    have hxm : x ∈ maximalIdeal O := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨⟨x', y, hxy, -⟩, rfl⟩
      apply j.2
      have hxy' : n j.1 * (y : E) = 1 := by rw [← hnb j]; exact congrArg Subtype.val hxy
      rw [inv_eq_of_mul_eq_one_right hxy']
      exact y.2
    have hx2 : x ∉ maximalIdeal O ^ 2 := isPartOfRegularSystem_not_mem_maximalIdeal_sq nb hbd j
    have hprime : (Ideal.span {x} : Ideal O).IsPrime := by
      haveI := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hxm hx2
      haveI : IsDomain (O ⧸ Ideal.span {x}) := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
      exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
    have hKr := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x} : Ideal O) (fun htop => by
      have h' : (Ideal.span {x} : Ideal O) ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).2 hxm
      rw [htop] at h'
      exact (maximalIdeal.isMaximal O).ne_top (top_le_iff.1 h'))
    have hxn : x = nO j.1 := Subtype.ext (hnb j)
    have hfx : fO ∈ (Ideal.span {x} : Ideal O) := by
      rw [Ideal.mem_span_singleton, hxn]
      refine Dvd.dvd.mul_left ?_ _
      exact (dvd_pow_self _ (Nat.pos_iff_ne_zero.1 (ha j.1))).trans
        (Finset.dvd_prod_of_mem (fun i => nO i ^ a i) (Finset.mem_univ j.1))
    have hθf : θ (fO : E) = (w : E) * fO := by rw [hθ fO, hw, Subalgebra.coe_mul]
    obtain ⟨w', hw'O, hw'⟩ := Assembly.logarithmic_of_prime_charZero O θ hθO x hprime hKr fO hfO0 hfx w hθf
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨w', hw'O⟩, Subtype.ext (by rw [Subalgebra.coe_mul, ← hθ x, hw'])⟩
  · rintro ⟨hLog, hVF⟩
    refine ⟨hVF, fun x hx => ?_⟩

    have hwi : ∀ i, ∃ wi : O, V (nO i) = wi * nO i := by
      intro i
      by_cases hi : (n i)⁻¹ ∈ O
      · refine ⟨V (nO i) * ⟨(n i)⁻¹, hi⟩, Subtype.ext ?_⟩
        have hni0 : n i ≠ 0 := by
          intro h0; apply hf0; rw [hf, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_pow (ha i).ne']),
            mul_zero]
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc]
        show ((V (nO i) : O) : E) = (V (nO i) : E) * ((n i)⁻¹ * n i)
        rw [inv_mul_cancel₀ hni0, mul_one]
      · have hl := hLog ⟨i, hi⟩
        rw [Ideal.mem_span_singleton'] at hl
        obtain ⟨wi, hwi⟩ := hl
        refine ⟨wi, ?_⟩
        have : nb ⟨i, hi⟩ = nO i := Subtype.ext (hnb _)
        rw [← this, hwi]
    choose wv hwv using hwi
    have huu : uO * ⟨u⁻¹, hui⟩ = 1 := Subtype.ext (by
      show u * u⁻¹ = 1
      exact mul_inv_cancel₀ hu0)
    have hVf : V fO = (V uO * ⟨u⁻¹, hui⟩ + ∑ i, (a i : O) * wv i) * fO := by
      show V (uO * ∏ i, nO i ^ a i) = _
      rw [Derivation.leibniz, derivation_prod_pow_of_logarithmic V Finset.univ nO a wv hwv, smul_eq_mul, smul_eq_mul]
      have e : V uO = V uO * ⟨u⁻¹, hui⟩ * uO := by rw [mul_assoc, mul_comm _ uO, huu, mul_one]
      conv_lhs => rw [e]
      ring
    obtain ⟨c, rfl⟩ := (hfspan x).1 hx
    refine (hfspan _).2 ⟨V c + c * (V uO * ⟨u⁻¹, hui⟩ + ∑ i, (a i : O) * wv i), ?_⟩
    rw [Derivation.leibniz, hVf, smul_eq_mul, smul_eq_mul]
    ring

end Foliation.AllRanks.Global.EtaleSpreading
