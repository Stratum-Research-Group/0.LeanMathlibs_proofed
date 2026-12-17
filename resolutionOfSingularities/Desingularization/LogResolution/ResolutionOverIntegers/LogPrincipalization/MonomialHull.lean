import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem coe_prod_zpow_natCast {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℕ) :
    ((∏ i, e i ^ ((b i : ℤ)) : Kˣ) : K) = ∏ i, (e i : K) ^ b i := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem monomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsPositiveOrthant C)
    (b : Fin C.r → ℕ) : monomial C.boundaryEquation b ∈ R := by
  have hb : (fun i => (b i : ℤ)) ∈ C.Q := (hC _).2 fun i => by simp
  have := C.mem _ hb
  rw [coe_prod_zpow_natCast] at this
  exact this

theorem monomial_add {r : ℕ} (x : Fin r → K) (a b : Fin r → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pow_add]

theorem monomialHullInChart_subset_spanIn {π I : IdealSheaf k K} {R1 : Subalgebra k K} (C : LogCoordinates R1 (π R1)) (hC : IsPositiveOrthant C)
    {T : Set K} (hT : T ⊆ boundaryMonoid π R1) (hI : I R1 ⊆ spanIn R1 T) : monomialHullInChart R1 C.boundaryEquation (I R1) ⊆ spanIn R1 T := by
  set E : Set (Fin C.r → ℕ) := {a | monomial C.boundaryEquation a ∈ spanIn R1 T} with hE
  have hup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E := by
    intro a ha b hab
    have hb : b = (b - a) + a := by
      funext i; simp [Nat.sub_add_cancel (hab i)]
    show monomial C.boundaryEquation b ∈ spanIn R1 T
    rw [hb, monomial_add]
    have := Submodule.smul_mem (Submodule.span R1 T) (⟨monomial C.boundaryEquation (b - a), monomial_mem C hC _⟩ : R1) ha
    simp only [Subalgebra.smul_def, smul_eq_mul] at this; exact this
  have hEsub : monomialIdeal R1 C.boundaryEquation E ⊆ spanIn R1 T := by
    unfold monomialIdeal
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨a, ha, rfl⟩
    exact ha
  have hTE : T ⊆ monomialIdeal R1 C.boundaryEquation E := by
    intro t ht
    obtain ⟨htR, ht0, hrad⟩ := hT ht
    obtain ⟨a, ha, u, hu, hta⟩ := C.mono t htR ht0 hrad
    have hpos : ∀ i, 0 ≤ a i := (hC a).1 ha
    set b : Fin C.r → ℕ := fun i => (a i).toNat
    have hab : a = fun i => (b i : ℤ) := by funext i; simp [b, Int.toNat_of_nonneg (hpos i)]
    rw [hab, coe_prod_zpow_natCast] at hta
    change t = u * monomial C.boundaryEquation b at hta
    have hbE : b ∈ E := by
      show monomial C.boundaryEquation b ∈ spanIn R1 T
      have hu0 : u ≠ 0 := hu.2.1
      have heq : monomial C.boundaryEquation b = u⁻¹ * t := by rw [hta]; field_simp
      rw [heq]
      have := Submodule.smul_mem (Submodule.span R1 T) (⟨u⁻¹, hu.2.2⟩ : R1) (subset_spanIn (R := R1) ht)
      simp only [Subalgebra.smul_def, smul_eq_mul] at this; exact this
    have hm : monomial C.boundaryEquation b ∈ monomialIdeal R1 C.boundaryEquation E := subset_spanIn ⟨b, hbE, rfl⟩
    have := Submodule.smul_mem (Submodule.span R1 {f | ∃ a ∈ E, f = monomial C.boundaryEquation a}) (⟨u, hu.1⟩ : R1) hm
    rw [hta]
    simp only [Subalgebra.smul_def, smul_eq_mul] at this; exact this
  unfold monomialHullInChart
  apply spanIn_subset_spanIn_of_subset
  refine Set.iUnion₂_subset fun f hf => ?_
  have hfE : f ∈ monomialIdeal R1 C.boundaryEquation E := spanIn_subset_spanIn_of_subset hTE (hI hf)
  have hsub : exponentUpperSet R1 C.boundaryEquation f ⊆ E := Set.sInter_subset_of_mem ⟨hup, hfE⟩
  refine le_trans (spanIn_mono ?_) hEsub
  rintro g ⟨a, ha, rfl⟩
  exact ⟨a, hsub ha, rfl⟩

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 fun h => h.2.1 rfl

theorem toFun_le_of_mem_spanIn {w : LocalSeminorm k K} {R1 : Subalgebra k K} (hc : w.IsCentredAt R1) {T : Set K} (hTR : T ⊆ R1) {c : ℝ}
    (hc0 : 0 ≤ c) (hT : ∀ m ∈ T, w.v m ≤ c) : ∀ f ∈ spanIn R1 T, w.v f ≤ c := by
  intro f hf
  have key : f ∈ R1 ∧ w.v f ≤ c := by
    refine Submodule.span_induction (p := fun x _ => x ∈ R1 ∧ w.v x ≤ c) (fun y hy => ⟨hTR hy, hT y hy⟩) ?_ ?_ ?_ hf
    · exact ⟨R1.zero_mem, by rw [toFun_zero]; exact hc0⟩
    · rintro a b _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨R1.add_mem ha hb, le_trans (w.add a (hc.1 ha) b (hc.1 hb)) (max_le ha' hb')⟩
    · rintro a b _ ⟨hb, hb'⟩
      rw [Subalgebra.smul_def]
      refine ⟨R1.mul_mem a.2 hb, ?_⟩
      rw [smul_eq_mul, w.mul _ (hc.1 a.2) _ (hc.1 hb)]
      have h1 := (hc.2 _ a.2).1
      calc w.v a * w.v b ≤ 1 * c := mul_le_mul h1 hb' (w.nonneg _) zero_le_one
        _ = c := one_mul c
  exact key.2

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
