import Foliation.Curves.Local.Derivations.AdjoinLocalization

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem norm_multiset_prod_eq_one (s : Multiset Ω) (hs : ∀ x ∈ s, ‖x‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, hs a (Multiset.mem_cons_self a s),
      ih fun x hx => hs x (Multiset.mem_cons_of_mem hx), one_mul]

theorem norm_eval_le_one_of_ultrametric [IsUltrametricDist Ω] (p : Polynomial Ω) (hp : ∀ i, ‖p.coeff i‖ ≤ 1)
    {x : Ω} (hx : ‖x‖ ≤ 1) : ‖p.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hp i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_coeff_zero_eq_one_of_norm_eval_eq_one [IsUltrametricDist Ω] (p : Polynomial Ω) (hp : ∀ i, ‖p.coeff i‖ ≤ 1)
    {x : Ω} (hx : ‖x‖ < 1) (h1 : ‖p.eval x‖ = 1) : ‖p.coeff 0‖ = 1 := by
  have e : p.eval x = x * (divX p).eval x + p.coeff 0 := by
    calc p.eval x = (X * divX p + C (p.coeff 0)).eval x := by rw [X_mul_divX_add]
      _ = x * (divX p).eval x + p.coeff 0 := by rw [eval_add, eval_mul, eval_X, eval_C]
  have hlt : ‖x * (divX p).eval x‖ < 1 := by
    rw [norm_mul]
    have : ‖(divX p).eval x‖ ≤ 1 :=
      norm_eval_le_one_of_ultrametric _ (fun i => by rw [coeff_divX]; exact hp _) hx.le
    calc ‖x‖ * ‖(divX p).eval x‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ < 1 := by simpa using hx
  have e2 : p.coeff 0 = p.eval x + -(x * (divX p).eval x) := by rw [e]; ring
  rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, h1]; exact hlt.ne'),
    norm_neg, h1]
  exact max_eq_left hlt.le

set_option synthInstance.maxHeartbeats 400000 in
theorem norm_aeval_derivative_minpoly_eq_one [CharZero k] [IsUltrametricDist Ω] (hac : IsAlgClosed Ω) (S : Subalgebra k Ω)
    (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hSn : IsIntegrallyClosed S) {η : Ω} (hint : IsIntegral S η)
    (hη : ‖η‖ < 1)
    (hconj : ∀ η' : Ω, aeval η' (minpoly (fractionField S) η) = 0 → η' ≠ η → ‖η'‖ = 1) :
    ‖aeval η (derivative (minpoly S η))‖ = 1 ∧ ‖(((minpoly S η).coeff 1 : S) : Ω)‖ = 1 ∧
      ∀ z ∈ IntermediateField.adjoin (fractionField S) {η}, IsIntegral S z → z ∈ adjoinLocalization S η := by
  classical
  have := hac
  have := hSn
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set K0 := fractionField S with hK0
  have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective
  have hSK : S ≤ K0.toSubalgebra := fun s hs => IntermediateField.subset_adjoin k _ hs
  letI : Algebra S K0 := (Subalgebra.inclusion hSK).toAlgebra
  haveI : IsScalarTower S K0 Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FaithfulSMul S K0 :=
    (faithfulSMul_iff_algebraMap_injective S K0).2 (Subalgebra.inclusion_injective hSK)
  haveI : IsFractionRing S K0 := by
    refine IsFractionRing.of_field S K0 fun z => ?_
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
    rw [Algebra.adjoin_eq S] at hr hs
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [e, IntermediateField.coe_div]
    rfl
  have hint0 : IsIntegral K0 η := hint.tower_top
  have hK : minpoly K0 η = (minpoly S η).map (algebraMap S K0) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K0 hint
  set f := minpoly S η with hf
  set fΩ := f.map (algebraMap S Ω) with hfΩdef
  have hfΩ : fΩ = (minpoly K0 η).map (algebraMap K0 Ω) := by
    rw [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsep : fΩ.Separable := by rw [hfΩ]; exact (minpoly.irreducible hint0).separable.map
  have hfm : fΩ.Monic := (minpoly.monic hint).map _
  have hfroot : fΩ.IsRoot η := by
    rw [IsRoot, hfΩdef, eval_map_algebraMap]; exact minpoly.aeval S η
  have hmem : η ∈ fΩ.roots := (mem_roots hfm.ne_zero).2 hfroot
  have hprod := (IsAlgClosed.splits fΩ).eq_prod_roots_of_monic hfm
  have hder : eval η (derivative fΩ) = ((fΩ.roots.erase η).map (fun a => η - a)).prod := by
    have := congrArg (fun p => eval η (derivative p)) hprod
    rw [this, eval_multiset_prod_X_sub_C_derivative hmem]
  have hnd := nodup_roots hsep
  have hD : ‖eval η (derivative fΩ)‖ = 1 := by
    rw [hder]
    refine norm_multiset_prod_eq_one _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨hne, ha'⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 ha
    have hra : fΩ.IsRoot a := (mem_roots hfm.ne_zero).1 ha'
    have ha1 : ‖a‖ = 1 := by
      refine hconj a ?_ hne
      have := hra
      rw [IsRoot, hfΩ, eval_map_algebraMap] at this
      exact this
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, ha1]; exact hη.ne), norm_neg, ha1]
    exact max_eq_right hη.le
  have hDeq : eval η (derivative fΩ) = aeval η (derivative f) := by
    rw [hfΩdef, derivative_map, eval_map_algebraMap]
  have hcoef : ∀ i, ‖fΩ.coeff i‖ ≤ 1 := fun i => by
    rw [hfΩdef, coeff_map]; exact hS _ (f.coeff i).2
  have hdcoef : ∀ i, ‖(derivative fΩ).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_derivative, norm_mul]
    refine mul_le_one₀ (hcoef _) (norm_nonneg _) ?_
    have := IsUltrametricDist.norm_natCast_le_one Ω (i + 1)
    simpa using this
  have hi : ‖aeval η (derivative f)‖ = 1 := hDeq ▸ hD
  refine ⟨hi, ?_, ?_⟩
  · have h0 := norm_coeff_zero_eq_one_of_norm_eval_eq_one _ hdcoef hη hD
    rw [coeff_derivative] at h0
    simpa [hfΩdef, coeff_map] using h0
  · intro z hz hzint
    haveI hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 ({η} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hint0
    set L := IntermediateField.adjoin K0 ({η} : Set Ω) with hL
    let x : L := IntermediateField.AdjoinSimple.gen K0 η
    have hx : Algebra.adjoin K0 {x} = ⊤ := by
      have := (IntermediateField.adjoin.powerBasis hint0).adjoin_gen_eq_top
      rwa [IntermediateField.adjoin.powerBasis_gen hint0] at this
    let ι : L →ₐ[S] Ω := (IntermediateField.val L).restrictScalars S
    have hι : Function.Injective ι := (IntermediateField.val L).injective
    have hιx : ι x = η := IntermediateField.AdjoinSimple.coe_gen K0 η
    have hAx : IsIntegral S x := (isIntegral_algHom_iff ι hι).1 (by rw [hιx]; exact hint)
    have key := traceForm_dualSubmodule_adjoin S K0 hx hAx
    let z' : L := ⟨z, hz⟩
    have hz'int : IsIntegral S z' := (isIntegral_algHom_iff ι hι).1 hzint
    have hmem2 : z' ∈ (Algebra.traceForm K0 L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin S {x})) := by
      rw [LinearMap.BilinForm.mem_dualSubmodule]
      intro y hy
      rw [Submodule.mem_one]
      have hyint : IsIntegral S y := adjoin_le_integralClosure hAx hy
      have := Algebra.isIntegral_trace (R := S) (L := K0) (F := L) (hz'int.mul hyint)
      rw [Algebra.traceForm_apply]
      exact IsIntegrallyClosed.isIntegral_iff.1 this
    rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem2
    obtain ⟨w, hw, hwz⟩ := hmem2
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨P, rfl⟩ := hw
    refine ⟨P, derivative f, hi, ?_⟩
    have e := congrArg (fun t : L => (t : Ω)) hwz
    simp only [smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_inv,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
    have e1 : ((aeval x P : L) : Ω) = aeval η P := by
      rw [← hιx, aeval_algHom_apply]; rfl
    have e2 : ((aeval x (derivative (minpoly K0 x)) : L) : Ω) = aeval η (derivative f) := by
      have : ((aeval x (derivative (minpoly K0 x)) : L) : Ω) =
          aeval η (derivative (minpoly K0 x)) := by
        rw [← IntermediateField.AdjoinSimple.coe_gen K0 η, ← IntermediateField.coe_val,
          ← aeval_algHom_apply]
      rw [this, IntermediateField.minpoly_gen, hK, derivative_map, aeval_map_algebraMap]
    rw [e1, e2] at e
    rw [div_eq_inv_mul]
    exact e.symm

end Foliation.Curves.Local.Derivations
