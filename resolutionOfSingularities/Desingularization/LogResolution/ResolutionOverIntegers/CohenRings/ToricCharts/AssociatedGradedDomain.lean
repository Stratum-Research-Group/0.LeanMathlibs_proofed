import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ExtendedReesAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace WeightFiltrationGraded
universe u

open IsLocalRing LaurentPolynomial AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

variable {O : Type u} [CommRing O]

theorem coeff_C_mul_T (a : O) (m n : ℤ) :
    (C a * T m : LaurentPolynomial O).coeff n = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T a m, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

def filtrationCoeffSubmodule (F : IdealFiltration O) : Submodule O (LaurentPolynomial O) where
  carrier := {x | ∀ n : ℕ, x.coeff (n : ℤ) ∈ F.F n}
  add_mem' := fun ha hb n => by rw [coeff_add, Finsupp.add_apply]; exact add_mem (ha n) (hb n)
  zero_mem' := fun n => by simp
  smul_mem' := fun c x hx n => by
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul]; exact (F.F n).mul_mem_left c (hx n)

theorem exists_eq_C_mul_T_of_mem_closure (F : IdealFiltration O) (x : LaurentPolynomial O)
    (hx : x ∈ Submonoid.closure ({T (-1)} ∪ {x | ∃ n : ℕ, ∃ a ∈ F.F n, x = C a * T (n : ℤ)})) :
    ∃ a : O, ∃ m : ℤ, x = C a * T m ∧ ∀ n : ℕ, m = n → a ∈ F.F n := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨n, a, ha, rfl⟩
    · exact ⟨1, -1, by simp, fun n h => by omega⟩
    · exact ⟨a, n, rfl, fun k h => by rw [show k = n by omega]; exact ha⟩
  | one =>
    refine ⟨1, 0, by simp, fun n h => ?_⟩
    obtain rfl : n = 0 := by omega
    rw [F.zero]; trivial
  | mul x y _ _ hx hy =>
    obtain ⟨a, m, rfl, ha⟩ := hx
    obtain ⟨b, m', rfl, hb⟩ := hy
    refine ⟨a * b, m + m', by rw [map_mul, T_add]; ring, fun n h => ?_⟩
    rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m' = k := ⟨m'.toNat, by omega⟩
      exact (F.F n).mul_mem_left a (F.anti (by omega : n ≤ k) (hb k rfl))
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
      rcases lt_or_ge m' 0 with hm' | hm'
      · exact (F.F n).mul_mem_right b (F.anti (by omega : n ≤ k) (ha k rfl))
      · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, m' = k' := ⟨m'.toNat, by omega⟩
        have := F.mul k k' (Ideal.mul_mem_mul (ha k rfl) (hb k' rfl))
        rwa [show k + k' = n by omega] at this

theorem coeff_mem_ideal_of_mem_extendedReesAlgebra (F : IdealFiltration O) {x : LaurentPolynomial O} (hx : x ∈ extendedReesAlgebra F) (n : ℕ) :
    x.coeff (n : ℤ) ∈ F.F n := by
  have hx' : x ∈ Submodule.span O (Submonoid.closure ({T (-1)} ∪
      {x | ∃ n : ℕ, ∃ a ∈ F.F n, x = C a * T (n : ℤ)}) : Set (LaurentPolynomial O)) := by
    rw [← Algebra.adjoin_eq_span]; exact hx
  refine (Submodule.span_le (p := filtrationCoeffSubmodule F)).2 ?_ hx' n
  intro y hy k
  obtain ⟨a, m, rfl, ha⟩ := exists_eq_C_mul_T_of_mem_closure F y hy
  rw [coeff_C_mul_T]; split_ifs with h
  · exact ha k h
  · exact zero_mem _

variable {M : Type*} [AddCommMonoid M] (χ : Multiplicative M →* O) (lam : M →+ ℕ)

theorem reesToAssociatedGraded_reesMonomial_eq_zero_iff (s : ℕ) (f : O) (hf : f ∈ (weightFiltration χ lam).F s) :
    reesToAssociatedGraded χ lam (reesMonomial χ lam s f hf) = 0 ↔ f ∈ (weightFiltration χ lam).F (s + 1) := by
  constructor
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨y, hy⟩ := h
    have hy' : (y : LaurentPolynomial O) = C f * T ((s + 1 : ℕ) : ℤ) := by
      have := congrArg (fun z : extendedReesAlgebra (weightFiltration χ lam) => (z : LaurentPolynomial O) * T 1) hy
      simp only [reesMonomial, invT, Subalgebra.coe_mul, mul_assoc, ← T_add] at this
      simpa [add_comm] using this
    have := coeff_mem_ideal_of_mem_extendedReesAlgebra _ y.2 (s + 1)
    rwa [hy', coeff_C_mul_T, if_pos rfl] at this
  · intro h
    have : reesMonomial χ lam s f hf = reesMonomial χ lam (s + 1) f h * invT _ := by
      apply Subtype.ext
      simp only [reesMonomial, invT, Subalgebra.coe_mul, mul_assoc, ← T_add]
      congr 2; push_cast; ring
    rw [this, map_mul, reesToAssociatedGraded_invT, mul_zero]

theorem reesToAssociatedGraded_reesMonomial_mul (s t : ℕ) (f g : O) (hf : f ∈ (weightFiltration χ lam).F s) (hg : g ∈ (weightFiltration χ lam).F t) :
    reesToAssociatedGraded χ lam (reesMonomial χ lam s f hf) * reesToAssociatedGraded χ lam (reesMonomial χ lam t g hg) =
      reesToAssociatedGraded χ lam (reesMonomial χ lam (s + t) (f * g) ((weightFiltration χ lam).mul s t (Ideal.mul_mem_mul hf hg))) := by
  rw [← map_mul]; congr 1; apply Subtype.ext
  simp only [reesMonomial, Subalgebra.coe_mul, map_mul, Nat.cast_add, T_add]; ring

theorem eq_zero_of_forall_mem_weightFiltration [IsNoetherianRing O] [IsLocalRing O] [AddMonoid.FG M]
    (hF1 : (weightFiltration χ lam).F 1 ≤ maximalIdeal O) (f : O) (hf : ∀ s, f ∈ (weightFiltration χ lam).F s) : f = 0 := by
  classical
  obtain ⟨G, hG, -⟩ := (AddMonoid.FG.fg_top (M := M)).exists_minimal_closure_eq
  set L := 1 + ∑ g ∈ G, lam g with hLdef
  have hL : ∀ g ∈ G, lam g ≤ L := fun g hg => by
    have := Finset.single_le_sum (f := fun g => lam g) (fun _ _ => Nat.zero_le _) hg; omega
  set I := (weightFiltration χ lam).F 1
  have key : ∀ q : M, ∀ k : ℕ, k * L < lam q + L → χ (Multiplicative.ofAdd q) ∈ I ^ k := by
    intro q
    have : q ∈ AddSubmonoid.closure (G : Set M) := hG ▸ AddSubmonoid.mem_top q
    induction this using AddSubmonoid.closure_induction with
    | mem g hg =>
      intro k hk
      have := hL g hg
      rcases k with _ | _ | k
      · simp
      · have : χ (Multiplicative.ofAdd g) ∈ I := Ideal.subset_span ⟨g, by simp at hk; omega, rfl⟩
        simpa using this
      · exfalso
        have : 2 * L ≤ (k + 1 + 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
    | zero =>
      intro k hk
      rcases k with _ | k
      · simp
      · exfalso
        have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
        simp at hk; omega
    | add a b _ _ ha hb =>
      intro k hk
      have hdm := Nat.div_add_mod (lam a + L - 1) L
      have hml := Nat.mod_lt (lam a + L - 1) (by omega : L > 0)
      set k1 := (lam a + L - 1) / L
      have hL1 : 1 ≤ L := by omega
      have hk1 : k1 * L ≤ lam a + L - 1 ∧ lam a ≤ k1 * L := by rw [mul_comm]; omega
      rw [map_add] at hk
      have e : χ (Multiplicative.ofAdd (a + b)) = χ (Multiplicative.ofAdd a) * χ (Multiplicative.ofAdd b) := by
        rw [ofAdd_add, map_mul]
      rw [e]
      rcases le_or_gt k k1 with hkk | hkk
      · have hkL : k * L ≤ k1 * L := Nat.mul_le_mul_right L hkk
        have h1 := ha k (by omega)
        have h2 := hb 0 (by simp; omega)
        simpa using Ideal.mul_mem_mul h1 h2
      · have h1 := ha k1 (by omega)
        have hs : (k - k1) * L = k * L - k1 * L := Nat.sub_mul _ _ _
        have h2 := hb (k - k1) (by rw [hs]; omega)
        have := Ideal.mul_mem_mul h1 h2
        rwa [← pow_add, show k1 + (k - k1) = k by omega] at this
  have hsub : ∀ k, (weightFiltration χ lam).F (k * L) ≤ I ^ k := fun k => by
    change weightIdeal χ lam (k * L) ≤ _
    rw [weightIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact key q k (by omega)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hF1
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing I hI
  have : f ∈ ⨅ k, I ^ k := Submodule.mem_iInf _ |>.2 fun k => hsub k (hf _)
  rw [hbot] at this
  exact (Submodule.mem_bot O).1 this

theorem exists_mem_weightFiltration_notMem_succ [IsNoetherianRing O] [IsLocalRing O] [AddMonoid.FG M]
    (hF1 : (weightFiltration χ lam).F 1 ≤ maximalIdeal O) (f : O) (hf0 : f ≠ 0) :
    ∃ s, f ∈ (weightFiltration χ lam).F s ∧ f ∉ (weightFiltration χ lam).F (s + 1) := by
  classical
  have hex : ∃ s, f ∉ (weightFiltration χ lam).F s := by
    by_contra h; push Not at h; exact hf0 (eq_zero_of_forall_mem_weightFiltration χ lam hF1 f h)
  have hs : f ∉ (weightFiltration χ lam).F (Nat.find hex) := Nat.find_spec hex
  have hs0 : Nat.find hex ≠ 0 := fun h => hs (by rw [h, (weightFiltration χ lam).zero]; trivial)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hs0
  refine ⟨t, ?_, by rw [ht] at hs; exact hs⟩
  have := Nat.find_min hex (show t < Nat.find hex by omega)
  push Not at this; exact this

theorem isDomain_associatedGraded_of_bijective (hbij : Function.Bijective (monoidAlgebraToAssociatedGraded χ lam))
    [IsDomain (AddMonoidAlgebra (O ⧸ (weightFiltration χ lam).F 1) M)] : IsDomain (associatedGraded (weightFiltration χ lam)) :=
  MulEquiv.isDomain _ (RingEquiv.ofBijective _ hbij).symm.toMulEquiv

theorem mul_notMem_weightFiltration_add_succ [IsDomain (associatedGraded (weightFiltration χ lam))] {s t : ℕ} {f g : O} (hf : f ∈ (weightFiltration χ lam).F s)
    (hf' : f ∉ (weightFiltration χ lam).F (s + 1)) (hg : g ∈ (weightFiltration χ lam).F t) (hg' : g ∉ (weightFiltration χ lam).F (t + 1)) :
    f * g ∉ (weightFiltration χ lam).F (s + t + 1) := by
  intro h
  have h1 : reesToAssociatedGraded χ lam (reesMonomial χ lam s f hf) ≠ 0 := fun h0 => hf' ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam s f hf).1 h0)
  have h2 : reesToAssociatedGraded χ lam (reesMonomial χ lam t g hg) ≠ 0 := fun h0 => hg' ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam t g hg).1 h0)
  have := mul_ne_zero h1 h2
  rw [reesToAssociatedGraded_reesMonomial_mul] at this
  exact this ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam _ _ _).2 h)

theorem isDomain_of_isDomain_associatedGraded [IsNoetherianRing O] [IsLocalRing O] [AddMonoid.FG M]
    (hF1 : (weightFiltration χ lam).F 1 ≤ maximalIdeal O) [IsDomain (associatedGraded (weightFiltration χ lam))] : IsDomain O := by
  have : NoZeroDivisors O := ⟨fun {f g} h => by
    by_contra hc; push Not at hc
    obtain ⟨s, hs, hs'⟩ := exists_mem_weightFiltration_notMem_succ χ lam hF1 f hc.1
    obtain ⟨t, ht, ht'⟩ := exists_mem_weightFiltration_notMem_succ χ lam hF1 g hc.2
    exact mul_notMem_weightFiltration_add_succ χ lam hs hs' ht ht' (by rw [h]; exact zero_mem _)⟩
  exact NoZeroDivisors.to_isDomain O

theorem sum_mem_weightFiltration_inf_and_notMem_succ (hinj : Function.Injective (monoidAlgebraToAssociatedGraded χ lam)) (A : Finset M) (hA : A.Nonempty) (h : M → O)
    (hh : ∀ q ∈ A, h q ∉ (weightFiltration χ lam).F 1) :
    (∑ q ∈ A, χ (Multiplicative.ofAdd q) * h q) ∈ (weightFiltration χ lam).F (A.inf' hA lam) ∧
    (∑ q ∈ A, χ (Multiplicative.ofAdd q) * h q) ∉ (weightFiltration χ lam).F (A.inf' hA lam + 1) := by
  classical
  set m := A.inf' hA lam
  have hmem : ∀ q ∈ A, χ (Multiplicative.ofAdd q) * h q ∈ (weightFiltration χ lam).F m := fun q hq =>
    Ideal.mul_mem_right _ _ ((weightFiltration χ lam).anti (Finset.inf'_le _ hq) (apply_ofAdd_mem_weightIdeal χ lam q))
  have hsum := Ideal.sum_mem _ hmem
  have hmle : ∀ q ∈ A, m ≤ lam q := fun q hq => Finset.inf'_le _ hq
  refine ⟨hsum, fun hf => ?_⟩
  set t : M → extendedReesAlgebra (weightFiltration χ lam) := fun q => algebraMap O _ (h q) *
    reesMonomial χ lam (lam q) _ (apply_ofAdd_mem_weightIdeal χ lam q) * invT _ ^ (lam q - m)
  have ht : reesMonomial χ lam m _ hsum = ∑ q ∈ A, t q := by
    apply Subtype.ext
    simp only [reesMonomial, t, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
      SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap, invT, LaurentPolynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [T_natCast_eq_T_mul_T_neg_one_pow (hmle q hq), map_mul]; ring
  have hterm : ∀ q ∈ A, reesToAssociatedGraded χ lam (t q) =
      monoidAlgebraToAssociatedGraded χ lam (if lam q = m then single q (Ideal.Quotient.mk _ (h q)) else 0) := by
    intro q hqA
    have := hmle q hqA
    simp only [t, map_mul, map_pow, reesToAssociatedGraded_invT]
    split_ifs with hq
    · have : lam q - m = 0 := by omega
      rw [this, pow_zero, mul_one, monoidAlgebraToAssociatedGraded_single, map_mul]
    · rw [zero_pow (by omega), mul_zero, map_zero]
  have h0 := (reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam m _ hsum).2 hf
  rw [ht, (reesToAssociatedGraded χ lam).map_finsetSum] at h0
  rw [Finset.sum_congr rfl hterm, ← (monoidAlgebraToAssociatedGraded χ lam).map_finsetSum] at h0
  have h1 := hinj (h0.trans (map_zero _).symm)
  obtain ⟨q0, hq0, hm0⟩ := Finset.exists_mem_eq_inf' hA lam
  have h2 := congrArg (fun x => x.coeff q0) h1
  simp only [coeff_sum, Finset.sum_apply', coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single q0] at h2
  · rw [if_pos hm0.symm, coeff_single, Finsupp.single_eq_same] at h2
    exact hh q0 hq0 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  · intro q _ hq; split_ifs
    · rw [coeff_single, Finsupp.single_apply, if_neg hq]
    · simp
  · intro h'; exact absurd hq0 h'

end WeightFiltrationGraded

namespace WeightFiltrationGraded
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension
variable {O : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} (χ : Multiplicative Q →* O) (lam : Q →+ ℕ)

theorem bijective_and_isDomain_of_ringKrullDim_eq (hbb : KrullDimAssociatedGradedEq.{u}) (hQ : Q.FG) (hlam0 : ∀ q, lam q = 0 → q = 0)
    (hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O)
    [IsDomain (O ⧸ (weightFiltration χ lam).F 1)]
    (hdim : ringKrullDim O = ringKrullDim (O ⧸ (weightFiltration χ lam).F 1) + (MonoidAlgebraDimension.spanFinrank Q : WithBot ℕ∞)) :
    Function.Bijective (monoidAlgebraToAssociatedGraded χ lam) ∧ IsDomain (associatedGraded (weightFiltration χ lam)) ∧ IsDomain O := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  have hb := bijective_monoidAlgebraToAssociatedGraded_of_dim_eq χ lam hbb hQ hlam0 hχ hdim
  have := isDomain_addMonoidAlgebra (Q := Q) (O ⧸ (weightFiltration χ lam).F 1)
  have hg := isDomain_associatedGraded_of_bijective χ lam hb
  exact ⟨hb, hg, isDomain_of_isDomain_associatedGraded χ lam (weightFiltration_ideal_one_le_maximalIdeal χ lam hlam0 hχ)⟩

end WeightFiltrationGraded
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
