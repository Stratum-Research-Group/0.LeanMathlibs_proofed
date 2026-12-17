import Foliation.AllRanks.Local.GradedData.KummerGradingLocal
import Foliation.Curves.LocalToGlobal.KummerInertiaKernelLattice
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal IsLocalRing

section aux

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem base_mem_localizationAt_iff_mem {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {M : Ideal (normalizationInExtension (L := L) y)} (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M)
    (c : K) : algebraMap K L c ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M ↔ c ∈ y := by
  have h := mul_laurentMonomial_mem_normalisationInKummerField_iff hS hW c 0
  rw [kummerMonomial_zero, mul_one] at h
  rw [← h, base_mem_normalisationInKummerField_iff hS]

theorem prod_zpow_prod_zpow_roots {r : ℕ} (n : Fin r → L) (hn0 : ∀ i, n i ≠ 0) (A : Fin r → Fin r → ℤ) (c : Fin r → ℤ) :
    ∏ t, (∏ j, n j ^ A j t) ^ c t = ∏ j, n j ^ (∑ t, c t * A j t) := by
  have e1 : ∀ t, (∏ j, n j ^ A j t) ^ c t = ∏ j, n j ^ (c t * A j t) := fun t => by
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_mul, mul_comm]
  simp_rw [e1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact prod_zpow_eq_zpow_sum _ _ (hn0 j) _

end aux

theorem kummerBranchPrimesDistinct : KummerBranchPrimesDistinct.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hS hW
  classical
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have hS0 := hS
  obtain ⟨-, -, -, -, hm, hG, hn, -, -, -⟩ := hS0
  haveI := hW.1.isPrime
  set S := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M with hSdef
  haveI : IsRegularLocalRing S := hW.2.1
  let nS : Fin r → S := fun i => ⟨n i, (hW.2.2.1 i).1⟩
  have hnonunit : ∀ z : S, IsNonunitIn ((S : Subalgebra k L) : Set L) (z : L) ↔ z ∈ maximalIdeal S := by
    intro z
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_coe_ne_zero_and_inv_mem]
    unfold IsNonunitIn
    simp only [SetLike.mem_coe]
    tauto
  have hmax : maximalIdealOf k S = maximalIdeal S := by
    unfold maximalIdealOf
    have e : {x : S | IsNonunitIn ((S : Subalgebra k L) : Set L) (x : L)} = (maximalIdeal S : Set S) := by
      ext t; exact hnonunit t
    rw [e, Ideal.span_eq]
  have hnSmax : ∀ i, nS i ∈ maximalIdeal S := fun i => (hnonunit (nS i)).1 (hW.2.2.1 i).2
  have hcritS : ∀ c : Fin r → S, (∑ i, c i * nS i) ∈ maximalIdeal S ^ 2 → ∀ i, c i ∈ maximalIdeal S := by
    intro c hc i
    have h1 : (∑ i, (c i : L) * n i) ∈ maximalIdealSqSet S := by
      refine ⟨∑ i, c i * nS i, ?_, ?_⟩
      · rw [hmax]; exact hc
      · simp [nS]
    exact (hnonunit (c i)).1 (hW.2.2.2 (fun i => (c i : L)) (fun i => (c i).2) h1 i)
  have hli := linearIndependent_cotangent_of_coeff_mem_maximalIdeal nS hnSmax hcritS
  obtain ⟨hprime, -, hindep⟩ := generator_conditions_of_regularParameters nS hnSmax hli
  let ψ : y →+* S :=
    { toFun := fun c => ⟨algebraMap K L c, Curves.LocalToGlobal.le_localizationAt _ M ((mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y c.2))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c c' => Subtype.ext (by simp) }
  let pp : Fin r → Ideal y := fun i => (Ideal.span {nS i}).comap ψ
  have hmem : ∀ i (g : y), g ∈ pp i ↔ ∃ c ∈ S, algebraMap K L (g : K) = n i * c := by
    intro i g
    show ψ g ∈ Ideal.span {nS i} ↔ _
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, b.2, ?_⟩
      have := congrArg Subtype.val hb
      simp only [MulMemClass.coe_mul] at this
      rw [mul_comm]; exact this.symm
    · rintro ⟨c, hc, hgc⟩
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      simp only [MulMemClass.coe_mul]
      show c * n i = algebraMap K L (g : K)
      rw [hgc, mul_comm]
  have hpp : ∀ i, (pp i).IsPrime := fun i => by
    haveI := hprime i
    exact Ideal.comap_isPrime ψ _
  have hGpp : ∀ i, (⟨G i, hG i⟩ : y) ∈ pp i := fun i =>
    (hmem i _).2 ⟨n i ^ (m - 1), pow_mem (hW.2.2.1 i).1 _, by
      show algebraMap K L (G i) = _
      rw [← hn i, ← pow_succ', Nat.sub_add_cancel hm]⟩
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)
  have hrad : ∀ i (g : y), (g : K) = G i → (Ideal.span {g}).radical = pp i := by
    intro i g hg
    apply le_antisymm
    · rw [(hpp i).radical_le_iff, Ideal.span_le, Set.singleton_subset_iff]
      have : g = ⟨G i, hG i⟩ := Subtype.ext hg
      rw [this]; exact hGpp i
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := (hmem i x).1 hx
      refine ⟨m, ?_⟩
      rw [Ideal.mem_span_singleton']
      have hcm : c ^ m = algebraMap K L ((x : K) ^ m / G i) := by
        rw [map_div₀, map_pow, hxc, mul_pow, hn i, mul_div_cancel_left₀ _ ((map_ne_zero _).2 (hG0 i))]
      have hy : (x : K) ^ m / G i ∈ y := (base_mem_localizationAt_iff_mem hS hW _).1 (by rw [← hcm]; exact pow_mem hc m)
      refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      show (x : K) ^ m / G i * (g : K) = (x : K) ^ m
      rw [hg, div_mul_cancel₀ _ (hG0 i)]
  have hne' : ∀ i j, i ≠ j → pp i ≠ pp j := by
    intro i j hij h
    have hGj := hGpp j
    rw [← h, hmem] at hGj
    obtain ⟨c, hc, hGc⟩ := hGj
    have h1 : nS j ^ m ∈ Ideal.span {nS i} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      show c * n i = n j ^ m
      rw [hn j, hGc, mul_comm]
    exact hindep i j hij ((hprime i).mem_of_pow_mem m h1)
  exact ⟨pp, hpp, hmem, hrad, hne'⟩

set_option maxHeartbeats 1000000 in

theorem monomialCoefficientsPrincipal : MonomialCoefficientsPrincipal.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hS hW
  classical
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have hS0 := hS
  obtain ⟨hloc, hnoeth, hic, hfrac, hm, hG, hn, hζ, hadj, -⟩ := hS0
  haveI := hloc; haveI := hnoeth; haveI := hic
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨A, Q, hQA, f, υ, hf0, hυ, hfυ, hMIb⟩ := Foliation.Curves.LocalToGlobal.exists_inertiaKernelBasis_and_prod_zpow_eq_unit_mul essEtaleOverReducedIsReduced
    Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField y hfrac hm G hG L n ζ hn hn0 hζ hadj M hW.1 hW.2.1
    hW.2.2.1 hW.2.2.2
  set S := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M with hSdef
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)

  let N : Fin r → L := fun t => ∏ j, n j ^ A j t
  have hN0 : ∀ t, N t ≠ 0 := fun t => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hn0 j)
  let F : Fin r → L := fun t => algebraMap K L (f t) / N t
  have hF0 : ∀ t, F t ≠ 0 := fun t => div_ne_zero ((map_ne_zero _).2 (hf0 t)) (hN0 t)
  have hfF : ∀ t, algebraMap K L (f t) = F t * ∏ j, n j ^ A j t := fun t =>
    (div_mul_cancel₀ _ (hN0 t)).symm
  have hV : ∀ i, ∏ t, F t ^ Q i t = algebraMap K L (υ i) := by
    intro i
    have e := prod_zpow_unit_mul_monomial_eq m A Q hQA n F (fun t => algebraMap K L (f t)) hn0 hfF i
    have e2 : ∏ t, algebraMap K L (f t) ^ Q i t = algebraMap K L (υ i) * n i ^ m := by
      rw [hn i, ← map_mul, ← hfυ i, map_prod]; simp only [map_zpow₀]
    rw [e2] at e
    exact (mul_right_cancel₀ (pow_ne_zero _ (hn0 i)) e).symm
  have hFm : ∀ t, F t ^ m = algebraMap K L (∏ i, υ i ^ A i t) := by
    intro t
    have e := prod_kummerRoot_zpow_eq_prod_zpow m hm.ne' A Q hQA F (fun j => F j ^ m) hF0 (fun j => rfl)
      (fun j => if j = t then 1 else 0) (fun k => A k t) (fun k => by simp)
    have e1 : ∏ i, (∏ j, F j ^ Q i j) ^ A i t = algebraMap K L (∏ i, υ i ^ A i t) := by
      rw [map_prod]; simp only [map_zpow₀, hV]
    rw [← e1, e]
    rw [Finset.prod_eq_single t (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ t) h)]
    simp
  have hυy : ∀ t, (∏ i, υ i ^ A i t) ∈ y ∧ (∏ i, υ i ^ A i t)⁻¹ ∈ y := by
    intro t
    have hz : ∀ (z : K), z ∈ y → z⁻¹ ∈ y → ∀ e : ℤ, z ^ e ∈ y := by
      intro z hz hz' e
      rcases Int.eq_nat_or_neg e with ⟨e, rfl | rfl⟩
      · rw [zpow_natCast]; exact pow_mem hz e
      · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hz' e
    refine ⟨prod_mem fun i _ => hz _ (hυ i).1 (hυ i).2.2 _, ?_⟩
    rw [← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => by
      rw [← inv_zpow]; exact hz _ (hυ i).2.2 (by rw [inv_inv]; exact (hυ i).1) _
  have hintS : ∀ (x : L) (u : K), u ∈ y → x ^ m = algebraMap K L u → x ∈ S := by
    intro x u hu hx
    refine Curves.LocalToGlobal.le_localizationAt _ M (mem_otv_of_isIntegral (IsIntegral.of_pow hm ?_))
    rw [hx]
    exact isIntegral_algebraMap (R := baseRingInExtension (L := L) y) (x := ⟨algebraMap K L u, mem_baseRingInExtension.2 ⟨u, hu, rfl⟩⟩)
  have hFS : ∀ t, F t ∈ S ∧ (F t)⁻¹ ∈ S := fun t =>
    ⟨hintS _ _ (hυy t).1 (hFm t), hintS _ _ (hυy t).2 (by rw [inv_pow, hFm t, map_inv₀])⟩
  have hzS : ∀ (x : L), x ∈ S → x⁻¹ ∈ S → ∀ e : ℤ, x ^ e ∈ S := by
    intro x hx hx' e
    rcases Int.eq_nat_or_neg e with ⟨e, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem hx e
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hx' e
  intro a ha
  obtain ⟨c, hc⟩ := hMIb a (fun τ hτ => by
    have hI : InInertiaAt (normalizationInExtension (L := L) y) M τ := fun x =>
      ⟨algEquiv_apply_mem_otv y τ x.2, hτ x ⟨τ x, algEquiv_apply_mem_otv y τ x.2⟩ rfl⟩
    exact ha τ hI)
  let fa : K := ∏ t, f t ^ c t
  have hfa0 : fa ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hf0 t)
  have hmon : laurentMonomial n a = ∏ t, N t ^ c t := by
    rw [prod_zpow_prod_zpow_roots n hn0 A c]
    exact Finset.prod_congr rfl fun j _ => by rw [hc j]
  have hmon0 : laurentMonomial n a ≠ 0 := by rw [hmon]; exact Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hN0 t)
  have hquot : algebraMap K L fa / laurentMonomial n a = ∏ t, F t ^ c t := by
    rw [hmon, map_prod]
    simp only [map_zpow₀, F, div_zpow, Finset.prod_div_distrib]
  have hUS : algebraMap K L fa / laurentMonomial n a ∈ S := by
    rw [hquot]; exact prod_mem fun t _ => hzS _ (hFS t).1 (hFS t).2 _
  have hUS' : (algebraMap K L fa / laurentMonomial n a)⁻¹ ∈ S := by
    rw [hquot, ← Finset.prod_inv_distrib]
    exact prod_mem fun t _ => by rw [← inv_zpow]; exact hzS _ (hFS t).2 (by rw [inv_inv]; exact (hFS t).1) _
  refine ⟨fa, hfa0, hUS, hUS', fun g => ⟨fun hg => ?_, fun ⟨h, hh, hgh⟩ => ?_⟩⟩
  · have hg' : algebraMap K L g / laurentMonomial n a ∈ S := hg
    have e : algebraMap K L (g / fa) = algebraMap K L g / laurentMonomial n a * (algebraMap K L fa / laurentMonomial n a)⁻¹ := by
      rw [map_div₀, inv_div]
      field_simp [(map_ne_zero (algebraMap K L)).2 hfa0, hmon0]
    have hgy : g / fa ∈ y := (base_mem_localizationAt_iff_mem hS hW _).1 (by rw [e]; exact S.mul_mem hg' hUS')
    exact ⟨g / fa, hgy, (div_mul_cancel₀ _ hfa0).symm⟩
  · show algebraMap K L g / laurentMonomial n a ∈ S
    rw [hgh, map_mul, mul_div_assoc]
    exact S.mul_mem (Curves.LocalToGlobal.le_localizationAt _ M ((mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y hh))) hUS

end Foliation.AllRanks.Local.GradedData
