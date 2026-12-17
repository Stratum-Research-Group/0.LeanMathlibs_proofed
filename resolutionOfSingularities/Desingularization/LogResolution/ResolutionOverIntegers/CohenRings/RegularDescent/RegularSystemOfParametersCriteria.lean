import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KernelSpanMonomialProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalQuotientMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.QuotientByPartRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemOfSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCompInjective
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem prod_pow_eq_prod_pow_comp_of_injective {R : Type*} [CommMonoid R] {r n : ℕ} (y : Fin r → R) (α : Fin r → ℕ) (ι : Fin n → Fin r)
    (hι : Function.Injective ι) (hsupp : ∀ i, α i ≠ 0 → ∃ j, ι j = i) :
    ∏ i, y i ^ α i = ∏ j, y (ι j) ^ α (ι j) := by
  classical
  rw [← Finset.prod_image (f := fun i => y i ^ α i) (fun a _ b _ h => hι h)]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hzero : α i = 0 := by
    by_contra h
    obtain ⟨j, rfl⟩ := hsupp i h
    exact hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [hzero, pow_zero]

theorem isPartRegularSystemOfParameters_snoc {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (a : Fin n → R) (ha : IsPartRegularSystemOfParameters a)
    {b : R} (hb : b ∈ maximalIdeal R) (hbn : b ∉ spanRange a ⊔ maximalIdeal R ^ 2) :
    IsPartRegularSystemOfParameters (Fin.snoc a b : Fin (n + 1) → R) := by
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hb
    | cast j => simpa using ha.1 j
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last n) ∈ maximalIdeal R := by
    by_contra hcl
    apply hbn
    obtain ⟨u, hu⟩ := (notMem_maximalIdeal.mp hcl).exists_left_inv
    have hS : ∑ i, (u * c (Fin.castSucc i)) * a i = u * ∑ i, c (Fin.castSucc i) * a i := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    have e : b = u * (∑ i, c (Fin.castSucc i) * a i + c (Fin.last n) * b) -
        ∑ i, (u * c (Fin.castSucc i)) * a i := by
      rw [hS]; linear_combination (-b) * hu
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hc))
      (Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)))
  have hrest : ∑ i, c (Fin.castSucc i) * a i ∈ maximalIdeal R ^ 2 := by
    have h2 : c (Fin.last n) * b ∈ maximalIdeal R ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hlast hb
    have hsub := Ideal.sub_mem _ hc h2
    simpa using hsub
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast j => exact ha.2 _ hrest j

theorem card_le_spanFinrank_of_isPartRegularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (a : Fin n → R)
    (ha : IsPartRegularSystemOfParameters a) : n ≤ (maximalIdeal R).spanFinrank := by
  obtain ⟨hreg, hdim⟩ := regularQuotientOfPartRegularSystem R n a ha
  have h1 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have h0 : 0 ≤ ringKrullDim (R ⧸ spanRange a) := ringKrullDim_nonneg_of_nontrivial
  have key : ((n : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
    rw [h1, ← hdim]
    calc ((n : ℕ) : WithBot ℕ∞) = 0 + n := by rw [zero_add]
      _ ≤ _ := by gcongr
  exact_mod_cast key

theorem exists_append_isPartRegularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {r K : ℕ} (X : Fin r → R) (hX : IsPartRegularSystemOfParameters X)
    (S : Fin K → R) (hS : ∀ i, S i ∈ maximalIdeal R) :
    ∃ (k : ℕ) (e : Fin k → Fin K), IsPartRegularSystemOfParameters (Fin.append X (S ∘ e)) ∧
      ∀ i, S i ∈ spanRange (Fin.append X (S ∘ e)) ⊔ maximalIdeal R ^ 2 := by
  classical
  let P : ℕ → Prop := fun k => ∃ e : Fin k → Fin K, IsPartRegularSystemOfParameters (Fin.append X (S ∘ e))
  have hP0 : P 0 := ⟨Fin.elim0, by
    have hx : Fin.append X (S ∘ (Fin.elim0 : Fin 0 → Fin K)) = X := by
      funext i; rw [Fin.append_right_nil _ _ rfl]; rfl
    rw [hx]; exact hX⟩
  have hbound : ∀ k, P k → k ≤ (maximalIdeal R).spanFinrank := fun k ⟨e, he⟩ => by
    have hc := card_le_spanFinrank_of_isPartRegularSystemOfParameters _ he; omega
  obtain ⟨e, he⟩ : P (Nat.findGreatest P (maximalIdeal R).spanFinrank) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hnot : ¬ P (Nat.findGreatest P (maximalIdeal R).spanFinrank + 1) := by
    intro h
    by_cases hle : Nat.findGreatest P (maximalIdeal R).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h
    · exact hle (hbound _ h)
  refine ⟨_, e, he, fun i => ?_⟩
  by_contra hi
  apply hnot
  refine ⟨Fin.snoc e i, ?_⟩
  rw [Fin.comp_snoc, Fin.append_snoc]
  exact isPartRegularSystemOfParameters_snoc _ he (hS i) hi

theorem eq_maximalIdeal_of_le_sup_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R)
    (hJ : J ≤ maximalIdeal R) (h : maximalIdeal R ≤ J ⊔ maximalIdeal R ^ 2) : J = maximalIdeal R := by
  refine le_antisymm hJ ?_
  have h' : maximalIdeal R ≤ J ⊔ maximalIdeal R • maximalIdeal R := by
    rwa [Ideal.smul_eq_mul, ← pow_two]
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge h'

theorem map_mem_maximalIdeal_of_surjective {B Q : Type*} [CommRing B] [IsLocalRing B] [CommRing Q] [IsLocalRing Q] (π : B →+* Q)
    (hπ : Function.Surjective π) {b : B} (hb : b ∈ maximalIdeal B) : π b ∈ maximalIdeal Q := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨c', hc'⟩ := hu.exists_left_inv
  obtain ⟨c, rfl⟩ := hπ c'
  have hk : 1 - c * b ∈ maximalIdeal B := by
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π)
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, hc', sub_self]
  have hcb : c * b ∈ maximalIdeal B := Ideal.mul_mem_left _ _ hb
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ hk hcb))

theorem mem_maximalIdeal_of_map_mem {B Q : Type*} [CommRing B] [IsLocalRing B] [CommRing Q] [IsLocalRing Q] (π : B →+* Q)
    {b : B} (hb : π b ∈ maximalIdeal Q) : b ∈ maximalIdeal B := by
  by_contra h
  exact (mem_maximalIdeal _).mp hb ((notMem_maximalIdeal.mp h).map π)

theorem ne_zero_of_isPartRegularSystemOfParameters {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} {a : Fin n → R} (ha : IsPartRegularSystemOfParameters a)
    (i : Fin n) : a i ≠ 0 := by
  classical
  intro h0
  have hm := ha.2 (Pi.single i 1) (by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [h0])
  have h1 := hm i
  simp only [Pi.single_eq_same] at h1
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem isRegularLocalRing_of_spanRange_eq_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {r : ℕ} (x : Fin r → O)
    (hxm : spanRange x = maximalIdeal O) (hdim : ringKrullDim O = r) : IsRegularLocalRing O := by
  have hle : (maximalIdeal O).spanFinrank ≤ r := by
    rw [← hxm]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le O (by rw [hdim]; exact_mod_cast hle)

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
