import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialIdealWeights
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularWeightFiltration

theorem exists_forall_le_of_inf_add_inf_eq {ι : Type*} (A B : Finset ι) (hA : A.Nonempty) (hB : B.Nonempty) (P : Set (ι → ℕ))
    (hP : ∀ φ ∈ P, ∀ ψ ∈ P, φ + ψ ∈ P) (c : ι) (hsum : ∀ φ ∈ P, A.inf' hA φ + B.inf' hB φ = φ c) :
    ∃ a ∈ A, ∀ φ ∈ P, ∀ q ∈ A, φ a ≤ φ q := by
  classical
  by_contra hcon
  push Not at hcon
  choose! Φ hΦP q hqA hlt using hcon
  set L : ι → ℕ := ∑ a ∈ A, Φ a with hL
  have hsumP : ∀ (s : Finset ι) (hs : s.Nonempty), s ⊆ A → (∑ a ∈ s, Φ a) ∈ P := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => intro h; rw [Finset.sum_singleton]; exact hΦP a (h (Finset.mem_singleton_self a))
    | cons a s ha hs ih =>
      intro h
      rw [Finset.sum_cons]
      exact hP _ (hΦP a (h (Finset.mem_cons_self a s))) _ (ih ((Finset.subset_cons ha).trans h))
  have hMemParts : L ∈ P := hsumP A hA subset_rfl
  have hLq : ∀ x, L x = ∑ a ∈ A, Φ a x := fun x => by rw [hL, Finset.sum_apply]
  have hsupA : ∑ a ∈ A, A.inf' hA (Φ a) ≤ A.inf' hA L :=
    Finset.le_inf' hA _ fun x hx => by
      rw [hLq]; exact Finset.sum_le_sum fun a _ => Finset.inf'_le _ hx
  have hsupB : ∑ a ∈ A, B.inf' hB (Φ a) ≤ B.inf' hB L :=
    Finset.le_inf' hB _ fun x hx => by
      rw [hLq]; exact Finset.sum_le_sum fun a _ => Finset.inf'_le _ hx
  have hc : A.inf' hA L + B.inf' hB L =
      ∑ a ∈ A, A.inf' hA (Φ a) + ∑ a ∈ A, B.inf' hB (Φ a) := by
    rw [hsum L hMemParts, hLq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => (hsum (Φ a) (hΦP a ha)).symm
  have hEq : A.inf' hA L = ∑ a ∈ A, A.inf' hA (Φ a) := by omega
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image A L hA
  have h1 : A.inf' hA L = L a0 := le_antisymm (Finset.inf'_le _ ha0) (Finset.le_inf' hA _ hmin)
  have h2 : ∑ a ∈ A, A.inf' hA (Φ a) < ∑ a ∈ A, Φ a a0 :=
    Finset.sum_lt_sum (fun a _ => Finset.inf'_le _ ha0)
      ⟨a0, ha0, lt_of_le_of_lt (Finset.inf'_le _ (hqA a0 ha0)) (hlt a0 ha0)⟩
  rw [← hLq, ← h1, hEq] at h2
  exact lt_irrefl _ h2

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {r c : ℕ}
  {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}

theorem sub_mem_of_forall_weight_le (H : KatoForm R e Q y) {x z : Fin r → ℤ}
    (h : ∀ l : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, a ≠ 0 → 0 < l a) → l x ≤ l z) : z - x ∈ Q :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.sharpToricDuality Q H.toric (isSharp H) _ fun lam _ hpos => by
    rw [map_sub]; linarith [h lam hpos]

theorem eq_of_forall_weight_eq (H : KatoForm R e Q y) {x z : Fin r → ℤ}
    (h : ∀ l : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, a ≠ 0 → 0 < l a) → l x = l z) : x = z := by
  have h1 := sub_mem_of_forall_weight_le H fun l hl => (h l hl).le
  have h2 := sub_mem_of_forall_weight_le H fun l hl => (h l hl).ge
  have := isSharp H _ h1 (by rw [neg_sub]; exact h2)
  exact (sub_eq_zero.1 this).symm

theorem monomial_coe_eq_unitMonomial (H : KatoForm R e Q y) (q : Q) : ((monomial H q : R) : K) = unitMonomial e q := rfl

theorem unitMonomial_nsmul (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, unitMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

def HasWeightOrder (H : KatoForm R e Q y) (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) (f : R) (s : ℕ) : Prop :=
  f ∈ (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).F s ∧ f ∉ (weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).F (s + 1)

theorem hasWeightOrder_unique {H : KatoForm R e Q y} {l : (Fin r → ℤ) →+ ℤ} {hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a} {f : R} {s t : ℕ}
    (h1 : HasWeightOrder H l hl f s) (h2 : HasWeightOrder H l hl f t) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h1.2 ((weightFiltration _ _).anti (by omega) h2.1)
  · exact h2.2 ((weightFiltration _ _).anti (by omega) h1.1)

section
variable [IsLocalRing R] [IsNoetherianRing R]

theorem hasWeightOrder_mul (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) (H : KatoForm R e Q y)
    (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) {f g : R} {s t : ℕ}
    (hf : HasWeightOrder H l hl f s) (hg : HasWeightOrder H l hl g t) : HasWeightOrder H l hl (f * g) (s + t) := by
  have := (bijective_monoidAlgebraToAssociatedGraded_and_isDomain hbb hreg H l hl).2
  exact ⟨(weightFiltration _ _).mul s t (Ideal.mul_mem_mul hf.1 hg.1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded.mul_notMem_weightFiltration_add_succ _ _ hf.1 hf.2 hg.1 hg.2⟩

theorem hasWeightOrder_sum_monomial_mul (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) (H : KatoForm R e Q y)
    (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) (A : Finset Q) (hA : A.Nonempty) (h : Q → R)
    (hh : ∀ q ∈ A, h q ∉ nonUnitMonomialIdeal R e Q) :
    HasWeightOrder H l hl (∑ q ∈ A, monomial H q * h q) (A.inf' hA (weightToNat Q l hl)) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded.sum_mem_weightFiltration_inf_and_notMem_succ _ _ (bijective_monoidAlgebraToAssociatedGraded_and_isDomain hbb hreg H l hl).1.1 A hA h (by rw [weightFiltration_ideal_one_eq_nonUnitMonomialIdeal H l hl]; exact hh)

theorem hasWeightOrder_monomial (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) (H : KatoForm R e Q y)
    (l : (Fin r → ℤ) →+ ℤ) (hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a) (q : Q) :
    HasWeightOrder H l hl (monomial H q) (weightToNat Q l hl q) := by
  have h := hasWeightOrder_sum_monomial_mul hbb hreg H l hl {q} (Finset.singleton_nonempty q) (fun _ => 1)
    (fun _ _ h1 => (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (nonUnitMonomialIdeal_le_maximalIdeal H h1)))
  simpa only [Finset.sum_singleton, mul_one, Finset.inf'_singleton] using h

theorem exists_monomial_mul_unit_of_mul_eq_monomial (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) (H : KatoForm R e Q y)
    (M X : R) (cq : Q) (hMX : M * X = monomial H cq) :
    ∃ a : Q, ∃ w w' : R, w * w' = 1 ∧ M = monomial H a * w := by
  classical
  have hc0 : ((monomial H cq : R) : K) ≠ 0 := unitMonomial_ne_zero e cq
  have hM0 : M ≠ 0 := by rintro rfl; rw [zero_mul] at hMX; exact hc0 (by rw [← hMX]; simp)
  have hX0 : X ≠ 0 := by rintro rfl; rw [mul_zero] at hMX; exact hc0 (by rw [← hMX]; simp)
  obtain ⟨A, h, hA, hhA, hM⟩ := exists_sum_monomial_mul_eq H M hM0
  obtain ⟨B, h', hB, hhB, hX⟩ := exists_sum_monomial_mul_eq H X hX0
  set P : Set (Q → ℕ) := {φ | ∃ l : (Fin r → ℤ) →+ ℤ, ∃ hl : ∀ a ∈ Q, a ≠ 0 → 0 < l a, φ = ⇑(weightToNat Q l hl)}
  have hP : ∀ φ ∈ P, ∀ ψ ∈ P, φ + ψ ∈ P := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    have hpos : ∀ a ∈ Q, a ≠ 0 → 0 < (l + l') a := fun a ha h0 => by
      simp only [AddMonoidHom.add_apply]; linarith [hl a ha h0, hl' a ha h0]
    refine ⟨l + l', hpos, ?_⟩
    funext q
    have h1 := coe_weightToNat Q l hl q; have h2 := coe_weightToNat Q l' hl' q; have h3 := coe_weightToNat Q (l + l') hpos q
    simp only [AddMonoidHom.add_apply] at h3; simp only [Pi.add_apply]; omega
  have hsum : ∀ φ ∈ P, A.inf' hA φ + B.inf' hB φ = φ cq := by
    rintro _ ⟨l, hl, rfl⟩
    have h1 := hasWeightOrder_sum_monomial_mul hbb hreg H l hl A hA h hhA
    have h2 := hasWeightOrder_sum_monomial_mul hbb hreg H l hl B hB h' hhB
    rw [← hM] at h1; rw [← hX] at h2
    have h3 := hasWeightOrder_mul hbb hreg H l hl h1 h2
    rw [hMX] at h3
    exact hasWeightOrder_unique h3 (hasWeightOrder_monomial hbb hreg H l hl cq)
  obtain ⟨a, ha, hamin⟩ := exists_forall_le_of_inf_add_inf_eq A B hA hB P hP cq hsum
  obtain ⟨b, hb, hbmin⟩ := exists_forall_le_of_inf_add_inf_eq B A hB hA P hP cq (fun φ hφ => by rw [add_comm]; exact hsum φ hφ)
  have hle : ∀ (A : Finset Q) (a : Q), (∀ φ ∈ P, ∀ q ∈ A, φ a ≤ φ q) → ∀ q ∈ A, (q : Fin r → ℤ) - a ∈ Q := by
    intro A a hmin q hq
    apply sub_mem_of_forall_weight_le H; intro l hl
    have := hmin _ ⟨l, hl, rfl⟩ q hq
    have h1 := coe_weightToNat Q l hl a; have h2 := coe_weightToNat Q l hl q
    omega
  have hinf : ∀ (A : Finset Q) (hA : A.Nonempty) (a : Q), a ∈ A → (∀ φ ∈ P, ∀ q ∈ A, φ a ≤ φ q) →
      ∀ φ ∈ P, A.inf' hA φ = φ a := fun A hA a ha hmin φ hφ =>
    le_antisymm (Finset.inf'_le _ ha) (Finset.le_inf' hA _ fun q hq => hmin φ hφ q hq)
  have hab : (a : Fin r → ℤ) + b = cq := by
    apply eq_of_forall_weight_eq H; intro l hl
    have := hsum _ ⟨l, hl, rfl⟩
    rw [hinf A hA a ha hamin _ ⟨l, hl, rfl⟩, hinf B hB b hb hbmin _ ⟨l, hl, rfl⟩] at this
    have h1 := coe_weightToNat Q l hl a; have h2 := coe_weightToNat Q l hl b; have h3 := coe_weightToNat Q l hl cq
    rw [map_add]; omega
  have factor : ∀ (A : Finset Q) (h : Q → R) (a : Q), (∀ q ∈ A, (q : Fin r → ℤ) - a ∈ Q) →
      ∃ w : R, ∑ q ∈ A, monomial H q * h q = monomial H a * w := by
    intro A h a hd
    refine ⟨∑ q ∈ A, (if hq : (q : Fin r → ℤ) - a ∈ Q then monomial H ⟨_, hq⟩ else 0) * h q, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dif_pos (hd q hq), ← mul_assoc, ← monomial_add]
    congr 2; apply Subtype.ext; simp
  obtain ⟨w, hw⟩ := factor A h a (hle A a hamin)
  obtain ⟨w', hw'⟩ := factor B h' b (hle B b hbmin)
  refine ⟨a, w, w', ?_, hM.trans hw⟩
  have hc : cq = a + b := Subtype.ext (by rw [AddSubmonoid.coe_add]; exact hab.symm)
  have key : monomial H a * monomial H b * (w * w') = monomial H a * monomial H b * 1 := by
    calc monomial H a * monomial H b * (w * w') = (monomial H a * w) * (monomial H b * w') := by ring
      _ = M * X := by rw [← hw, ← hw', ← hM, ← hX]
      _ = _ := by rw [hMX, hc, monomial_add, mul_one]
  have key' : ((monomial H a : R) : K) * (monomial H b : R) * ((w : K) * w') = ((monomial H a : R) : K) * (monomial H b : R) * 1 := by
    have := congrArg Subtype.val key
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_one] using this
  have hne : ((monomial H a : R) : K) * (monomial H b : R) ≠ 0 := mul_ne_zero (unitMonomial_ne_zero e _) (unitMonomial_ne_zero e _)
  exact Subtype.ext (by simpa only [Subalgebra.coe_mul, Subalgebra.coe_one] using mul_left_cancel₀ hne key')

end

theorem logRegularMonomialUnique_of_krullDimAssociatedGradedEq (hbb : KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u}) :
    ToricChartCriterion.LogRegularMonomialUnique.{u} := by
  intro k K _ _ _ R _ _ r c Q e y hQ hmem hy hmaxl hdimq hdim
  have H : KatoForm R e Q y := ⟨hQ, hmem, hy, hmaxl, hdimq, hdim⟩
  refine ⟨fun a₀ ha₀ _ m hm hm0 hrad => ?_, fun a ha b hb u hu hab => ?_⟩
  · obtain ⟨-, n, hn⟩ := hrad
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
    have hna : n • a₀ ∈ Q := Q.nsmul_mem ha₀ n
    have hMX : (⟨m, hm⟩ : R) * t = monomial H ⟨n • a₀, hna⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, monomial_coe_eq_unitMonomial, unitMonomial_nsmul, ← ht, mul_comm]
      exact (Subalgebra.smul_def t m).symm
    obtain ⟨a, w, w', hww, hMw⟩ := exists_monomial_mul_unit_of_mul_eq_monomial hbb hreg H _ t _ hMX
    have hww' : (w : K) * w' = 1 := by
      have := congrArg Subtype.val hww
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_one] using this
    refine ⟨a, a.2, w, ⟨w.2, fun h0 => ?_, ?_⟩, ?_⟩
    · rw [h0, zero_mul] at hww'; exact zero_ne_one hww'
    · rw [inv_eq_of_mul_eq_one_right hww']; exact w'.2
    · have := congrArg Subtype.val hMw
      rw [Subalgebra.coe_mul, monomial_coe_eq_unitMonomial] at this
      rw [show m = ((⟨m, hm⟩ : R) : K) from rfl, this, mul_comm]
  · have hU : (⟨u, hu.1⟩ : R) ∉ maximalIdeal R := fun h => not_isUnitIn_of_mem_maximalIdeal h hu
    have hR : monomial H ⟨a, ha⟩ = ⟨u, hu.1⟩ * monomial H ⟨b, hb⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul, monomial_coe_eq_unitMonomial, monomial_coe_eq_unitMonomial]; exact hab)
    apply eq_of_forall_weight_eq H; intro l hl
    have h0 : HasWeightOrder H l hl (⟨u, hu.1⟩ : R) 0 := by
      refine ⟨by rw [(weightFiltration (monomialHom e Q H.mem) (weightToNat Q l hl)).zero]; exact Submodule.mem_top, fun h1 => hU (nonUnitMonomialIdeal_le_maximalIdeal H ?_)⟩
      rw [← weightFiltration_ideal_one_eq_nonUnitMonomialIdeal H l hl]; exact h1
    have h1 := hasWeightOrder_mul hbb hreg H l hl h0 (hasWeightOrder_monomial hbb hreg H l hl ⟨b, hb⟩)
    rw [← hR, zero_add] at h1
    have h2 := hasWeightOrder_unique (hasWeightOrder_monomial hbb hreg H l hl ⟨a, ha⟩) h1
    have e1 : ((weightToNat Q l hl ⟨a, ha⟩ : ℕ) : ℤ) = l a := coe_weightToNat Q l hl ⟨a, ha⟩
    have e2 : ((weightToNat Q l hl ⟨b, hb⟩ : ℕ) : ℤ) = l b := coe_weightToNat Q l hl ⟨b, hb⟩
    omega

end MonomialIdealWeights
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
