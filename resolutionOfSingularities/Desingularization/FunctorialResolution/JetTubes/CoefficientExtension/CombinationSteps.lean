import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.NearOneExpansions
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def IsCombinationOf (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (T : Set K) (z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (y : E → K) (d : E → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), (∀ e, y e ∈ T) ∧ (∀ e, d e ∈ R) ∧
    z = ∑ e, d e * algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y e)

theorem combination_mono {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hle : R ≤ R') {T : Set K} {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h : IsCombinationOf R T z) :
    IsCombinationOf R' T z := by
  obtain ⟨E, hE, y, d, hy, hd, hz⟩ := h
  exact ⟨E, hE, y, d, hy, fun e => hle (hd e), hz⟩

theorem combination_mul_inv_mem {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (hle : R ≤ R') {T : Set K} {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h : IsCombinationOf R T z)
    {g : K} (hT : ∀ y ∈ T, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y / g) ∈ R') : z * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) g)⁻¹ ∈ R' := by
  obtain ⟨E, hE, y, d, hy, hd, rfl⟩ := h
  rw [Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun e _ => ?_
  rw [mul_assoc, ← div_eq_mul_inv, ← map_div₀]
  exact Subalgebra.mul_mem _ (hle (hd e)) (hT _ (hy e))

theorem le_blowupChart (A : Subalgebra k K) (S : Set K) (s : K) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin k (↑A ∪ (fun f => f / s) '' S) := Algebra.subset_adjoin (Or.inl hx)
  exact le_normalize _ hx'

theorem div_mem_blowupChart (A : Subalgebra k K) (S : Set K) (s : K) {y : K} (hy : y ∈ S) : y / s ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s := by
  have hy' : y / s ∈ Algebra.adjoin k (↑A ∪ (fun f => f / s) '' S) :=
    Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  exact le_normalize _ hy'

theorem fraction_subalgebra_mono {A B : Subalgebra k K} (h : A ≤ B) (hA : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA x
  exact ⟨a, h ha, b, h hb, hb0, hx⟩

theorem action_map_ne_zero {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {x : K} (hx : x ≠ 0) : α x ≠ 0 := by
  exact (map_ne_zero α).mpr hx

theorem inv_eq_mul_mul_inv_of_ne {G : Type*} [Field G] (x : G) {y : G} (hy : y ≠ 0) : x⁻¹ = y * (y * x)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]

theorem inv_eq_mul_inv_mul_of_ne {G : Type*} [Field G] (x : G) {y : G} (hy : y ≠ 0) : x⁻¹ = y * (x * y)⁻¹ := by
  rw [mul_comm x y]
  exact inv_eq_mul_mul_inv_of_ne x hy

theorem div_eq_mul_inv_mul_inv_of_ne {G : Type*} [Field G] (a c : G) {b : G} (hb : b ≠ 0) :
    a / c = (a * b⁻¹) * (c * b⁻¹)⁻¹ := by
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_mul_mul_comm, inv_mul_cancel₀ hb, mul_one]

theorem exists_sum_eq_one_of_pow_mem {A : Type*} [CommRing A] [Algebra k A] (R : Subalgebra k A) {Λ Λ' : Type}
    (s : Finset Λ) (t : Finset Λ') (u : Λ → A) (v : Λ' → A) (hv : ∀ p ∈ t, v p ∈ R) (hus : ∀ w ∈ s, u w ∈ R)
    (c : Λ → A) (hc : ∀ w, c w ∈ R) (hcu : ∑ w ∈ s, c w * u w = 1)
    (hpow : ∀ w ∈ s, ∃ (m : ℕ) (E : Type) (_ : Fintype E) (sel : E → Λ') (b : E → A),
      (∀ e, sel e ∈ t) ∧ (∀ e, b e ∈ R) ∧ u w ^ m = ∑ e, b e * v (sel e)) :
    ∃ c' : Λ' → A, (∀ p, c' p ∈ R) ∧ ∑ p ∈ t, c' p * v p = 1 := by
  classical
  let I : Ideal R :=
    { carrier := {x | ∃ c' : Λ' → A, (∀ p, c' p ∈ R) ∧ ∑ p ∈ t, c' p * v p = (x : A)}
      add_mem' := by
        rintro x y ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩
        refine ⟨c₁ + c₂, fun p => R.add_mem (h₁ p) (h₂ p), ?_⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e₁, e₂, Subalgebra.coe_add]
      zero_mem' := ⟨0, fun _ => R.zero_mem, by simp⟩
      smul_mem' := by
        rintro a x ⟨c₁, h₁, e₁⟩
        refine ⟨fun p => (a : A) * c₁ p, fun p => R.mul_mem a.2 (h₁ p), ?_⟩
        simp only [smul_eq_mul, Subalgebra.coe_mul, ← e₁, Finset.mul_sum, mul_assoc] }
  have hmem : ∀ p (hp : p ∈ t), (⟨v p, hv p hp⟩ : R) ∈ I := by
    intro p hp
    refine ⟨fun p' => if p' = p then 1 else 0, fun p' => ?_, ?_⟩
    · show (if p' = p then (1 : A) else 0) ∈ R
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · simp [ite_mul, Finset.sum_ite_eq', hp]
  have hrad : ∀ w (hw : w ∈ s), (⟨u w, hus w hw⟩ : R) ∈ I.radical := by
    intro w hw
    obtain ⟨m, E, _, sel, b, hsel, hb, he⟩ := hpow w hw
    refine ⟨m, ?_⟩
    have hx : (⟨u w, hus w hw⟩ : R) ^ m = ∑ e, (⟨b e, hb e⟩ : R) * ⟨v (sel e), hv _ (hsel e)⟩ :=
      Subtype.ext (by simp [he])
    rw [hx]
    exact I.sum_mem fun e _ => I.mul_mem_left _ (hmem _ (hsel e))
  have h1 : (1 : R) ∈ I.radical := by
    have hx : (1 : R) = ∑ w ∈ s.attach, (⟨c w, hc w⟩ : R) * ⟨u w, hus w w.2⟩ := by
      apply Subtype.ext
      simp only [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      rw [Finset.sum_attach s (fun w => c w * u w), hcu]
    rw [hx]
    exact I.radical.sum_mem fun w _ => I.radical.mul_mem_left _ (hrad w w.2)
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  obtain ⟨c', hc', he⟩ := hn
  exact ⟨c', hc', by simpa using he⟩

open Classical in
theorem blowup_chart_step' {ι Λ ι' : Type} [Fintype Λ] [Fintype ι'] {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hact : IsRationalAction ρ α) {Ch : ι → Subalgebra k K} {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hS : IsNearOneChartSystem α Ch ci cj h)
    (hF : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Ch i)) (π : ι' → ι) (S : ι → Set K) (g : ι' → K)
    (hg : ∀ i', g i' ∈ S (π i')) (hg0 : ∀ i', g i' ≠ 0)
    (stab : ∀ w, ∀ s ∈ S (cj w), IsCombinationOf (localizedCoordinateRing r L (Ch (ci w)) (h w)) (S (ci w)) (α s))
    (cov : ∀ w i', π i' = ci w → ∃ (E : Type) (_ : Fintype E) (sel : E → ι') (d : E → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ e, π (sel e) = cj w) ∧ (∀ e, d e ∈ localizedCoordinateRing r L (Ch (ci w)) (h w)) ∧
      algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g i') = ∑ e, d e * α (g (sel e))) :
    ∃ h' : {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1} → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K,
      IsNearOneChartSystem α (fun i' => Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) (fun p => p.1.2.1) (fun p => p.1.2.2) h' ∧
      ∀ p, localizedCoordinateRing r L (Ch (ci p.1.1)) (h p.1.1) ≤
          localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) ∧
        (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹)⁻¹ ∈
          localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) := by
  classical
  have hle : ∀ {w : Λ} {i' : ι'}, π i' = ci w →
      Ch (ci w) ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i') := by
    intro w i' hw
    rw [← hw]
    exact le_blowupChart _ _ _
  have hspan : ∀ i', Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField
      (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) :=
    fun i' => fraction_subalgebra_mono (le_blowupChart _ _ _) (hF _)
  have hgi : ∀ i', algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g i') ≠ 0 := fun i' => (map_ne_zero _).mpr (hg0 i')
  have hT : ∀ {w : Λ} {i' : ι'}, π i' = ci w → ∀ y ∈ S (ci w),
      algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (y / g i') ∈
        localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) (h w) := by
    intro w i' hw y hy
    rw [← hw] at hy
    exact mem_away_of_mem _ _ (algebraMap_mem_extRing _ (div_mem_blowupChart _ _ _ hy))
  have hRw : ∀ {w : Λ} {i' : ι'}, π i' = ci w →
      localizedCoordinateRing r L (Ch (ci w)) (h w) ≤
        localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) (h w) :=
    fun hw => extRingAway_le (extRing_le_extRingAway (hle hw) _) (inv_mem_away _ _)
  have hwm : ∀ {w : Λ} {i' : ι'}, π i' = ci w →
      h w ∈ coordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) :=
    fun hw => extRing_mono (hle hw) (hS.isCharts.mem_coordinateRing _)
  have hQ : ∀ p : {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1},
      α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹ ∈
        localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h p.1.1) := by
    intro p
    refine combination_mul_inv_mem (hRw p.2.1) (stab p.1.1 _ ?_) (hT p.2.1)
    rw [← p.2.2]
    exact hg _
  have hq0 : ∀ p : {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1},
      α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹ ≠ 0 :=
    fun p => mul_ne_zero (action_map_ne_zero (hg0 _)) (inv_ne_zero (hgi _))
  choose n hn using fun p : {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1} =>
    exists_pow_mul_mem_extRing _ (hwm p.2.1) (hQ p)
  obtain ⟨h', hh'⟩ : ∃ h' : {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1} → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K,
      ∀ p, h' p = h p.1.1 * (h p.1.1 ^ n p * (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹)) :=
    ⟨_, fun _ => rfl⟩
  have ha : ∀ p, h p.1.1 ^ n p * (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹) ∈
      coordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) :=
    fun p => hn p _ le_rfl
  have ha0 : ∀ p, h p.1.1 ^ n p * (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹) ≠ 0 :=
    fun p => mul_ne_zero (pow_ne_zero _ (hS.ne_zero _)) (hq0 p)
  have hmem : ∀ p, h' p ∈ coordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) := by
    intro p
    rw [hh']
    exact Subalgebra.mul_mem _ (hwm p.2.1) (ha p)
  have hne : ∀ p, h' p ≠ 0 := by
    intro p
    rw [hh']
    exact mul_ne_zero (hS.ne_zero _) (ha0 p)
  have hinvh : ∀ p, (h p.1.1)⁻¹ ∈
      localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) := by
    intro p
    rw [inv_eq_mul_inv_mul_of_ne (h p.1.1) (ha0 p), ← hh']
    exact Subalgebra.mul_mem _ (mem_away_of_mem _ _ (ha p)) (inv_mem_away _ _)
  have hqinv : ∀ p, (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹)⁻¹ ∈
      localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) := by
    intro p
    have hy : h p.1.1 * h p.1.1 ^ n p ≠ 0 := mul_ne_zero (hS.ne_zero _) (pow_ne_zero _ (hS.ne_zero _))
    have hx : h p.1.1 * h p.1.1 ^ n p * (α (g p.1.2.2) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g p.1.2.1))⁻¹) = h' p := by
      rw [hh', mul_assoc]
    rw [inv_eq_mul_mul_inv_of_ne _ hy, hx]
    exact Subalgebra.mul_mem _
      (mem_away_of_mem _ _ (Subalgebra.mul_mem _ (hwm p.2.1) (Subalgebra.pow_mem _ (hwm p.2.1) _)))
      (inv_mem_away _ _)
  have hRle : ∀ p, localizedCoordinateRing r L (Ch (ci p.1.1)) (h p.1.1) ≤
      localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) :=
    fun p => extRingAway_le (extRing_le_extRingAway (hle p.2.1) _) (hinvh p)
  have hBle : ∀ p, localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h p.1.1) ≤
      localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p) :=
    fun p => extRingAway_le (extRing_le_extRingAway le_rfl _) (hinvh p)
  refine ⟨h', ⟨⟨hmem, fun i' => ?_, fun p => ?_⟩, fun i' => ?_, hne⟩, fun p => ⟨hRle p, hqinv p⟩⟩
  · 
    obtain ⟨c, hc, hcu⟩ := hS.isCharts.partition_unity (π i')
    refine exists_sum_eq_one_of_pow_mem _ _ _ h h' ?_ ?_ c
      (fun w => extRing_mono (le_blowupChart _ _ _) (hc w)) hcu ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      subst hp
      exact hmem p
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hwm hw.symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨E, hE, sel, d, hsel, hd, heq⟩ := cov w i' hw.symm
      let pe : E → {p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1} :=
        fun e => ⟨(w, i', sel e), hw.symm, hsel e⟩
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_extRing_fintype _ (hwm hw.symm) d (fun e => hRw hw.symm (hd e))
      have hsum : ∀ e, n (pe e) + 1 ≤ ∑ e', (n (pe e') + 1) := fun e =>
        Finset.single_le_sum (f := fun e' => n (pe e') + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      refine ⟨N + ∑ e', (n (pe e') + 1), E, hE, pe,
        fun e => h w ^ (N + ∑ e', (n (pe e') + 1) - (n (pe e) + 1)) * d e, ?_, ?_, ?_⟩
      · intro e
        simp [pe]
      · intro e
        exact hN _ (by have := hsum e; omega) e
      · have hone : (1 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = ∑ e, d e * (α (g (sel e)) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g i'))⁻¹) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← heq, mul_inv_cancel₀ (hgi i')]
        calc h w ^ (N + ∑ e', (n (pe e') + 1))
            = h w ^ (N + ∑ e', (n (pe e') + 1)) * 1 := (mul_one _).symm
          _ = ∑ e, h w ^ (N + ∑ e', (n (pe e') + 1)) *
                (d e * (α (g (sel e)) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g i'))⁻¹)) := by
            rw [hone, Finset.mul_sum]
          _ = _ := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hh']
            have hM : h w ^ (N + ∑ e', (n (pe e') + 1)) =
                h w ^ (N + ∑ e', (n (pe e') + 1) - (n (pe e) + 1)) * (h w * h w ^ n (pe e)) := by
              rw [← pow_succ', ← pow_add, Nat.sub_add_cancel (by have := hsum e; omega)]
            rw [hM]
            dsimp only [pe]
            ring
  · 
    intro f hf
    refine map_normalize_mem α
      (Algebra.adjoin k (↑(Ch (π p.1.2.2)) ∪ (fun f => f / g p.1.2.2) '' S (π p.1.2.2))) _
      (fun z hz => mem_localizedExtension_of_isIntegral _ (normal_normalize _) (hspan _) (hmem p) hz) ?_ f hf
    have hsub : Algebra.adjoin k (↑(Ch (π p.1.2.2)) ∪ (fun f => f / g p.1.2.2) '' S (π p.1.2.2)) ≤
        (localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p)).comap α := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨y, hy, rfl⟩)
      · rw [SetLike.mem_coe, p.2.2] at hy
        exact hRle p (hS.isCharts.action_mem p.1.1 y hy)
      · rw [p.2.2] at hy
        show α (y / g p.1.2.2) ∈ localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π p.1.2.1)) (S (π p.1.2.1)) (g p.1.2.1)) (h' p)
        rw [map_div₀, div_eq_mul_inv_mul_inv_of_ne (α y) (α (g p.1.2.2)) (hgi p.1.2.1)]
        exact Subalgebra.mul_mem _
          (hBle p (combination_mul_inv_mem (hRw p.2.1) (stab p.1.1 y hy) (hT p.2.1))) (hqinv p)
    exact fun x hx => hsub hx
  · 
    obtain ⟨w, hw1, hw2, hv⟩ := hS.exists_value_one (π i')
    refine ⟨⟨(w, i', i'), hw1.symm, hw2.symm⟩, rfl, rfl, ?_⟩
    rw [hh']
    have := hasGenericValue_mul hv (hasGenericValue_mul (hasGenericValue_pow hv (n ⟨(w, i', i'), hw1.symm, hw2.symm⟩))
      (hasGenericValue_mul (hasGenericValue_action hact (g i'))
        (hasGenericValue_inv (hasGenericValue_algebraMap (r := r) (L := L) (g i')) (hg0 i'))))
    simpa [mul_inv_cancel₀ (hg0 i')] using this

theorem blowup_chart_step {ι Λ ι' : Type} [Fintype Λ] [Fintype ι'] {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hact : IsRationalAction ρ α) {Ch : ι → Subalgebra k K} {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hS : IsNearOneChartSystem α Ch ci cj h)
    (hF : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Ch i)) (π : ι' → ι) (S : ι → Set K) (g : ι' → K)
    (hg : ∀ i', g i' ∈ S (π i')) (hg0 : ∀ i', g i' ≠ 0)
    (stab : ∀ w, ∀ s ∈ S (cj w), IsCombinationOf (localizedCoordinateRing r L (Ch (ci w)) (h w)) (S (ci w)) (α s))
    (cov : ∀ w i', π i' = ci w → ∃ (E : Type) (_ : Fintype E) (sel : E → ι') (d : E → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      (∀ e, π (sel e) = cj w) ∧ (∀ e, d e ∈ localizedCoordinateRing r L (Ch (ci w)) (h w)) ∧
      algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g i') = ∑ e, d e * α (g (sel e))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ci' cj' : Λ' → ι') (par : Λ' → Λ) (h' : Λ' → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      IsNearOneChartSystem α (fun i' => Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π i')) (S (π i')) (g i')) ci' cj' h' ∧
      (∀ p, π (ci' p) = ci (par p) ∧ π (cj' p) = cj (par p)) ∧
      ∀ p, localizedCoordinateRing r L (Ch (ci (par p))) (h (par p)) ≤ localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π (ci' p))) (S (π (ci' p))) (g (ci' p))) (h' p) ∧
        (α (g (cj' p)) * (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (g (ci' p)))⁻¹)⁻¹ ∈
          localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ch (π (ci' p))) (S (π (ci' p))) (g (ci' p))) (h' p) := by
  obtain ⟨h', hsys, hrest⟩ := blowup_chart_step' hact hS hF π S g hg hg0 stab cov
  exact ⟨{p : Λ × ι' × ι' // π p.2.1 = ci p.1 ∧ π p.2.2 = cj p.1}, _, fun p => p.1.2.1, fun p => p.1.2.2, fun p => p.1.1, h', hsys, fun p => p.2, hrest⟩

theorem away_chart_step {ι Λ : Type} [Fintype Λ] {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {Ch : ι → Subalgebra k K} {ci cj : Λ → ι}
    {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hS : IsNearOneChartSystem α Ch ci cj h) (u : ι → K)
    (hu : ∀ w, ∃ ε : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K, ε⁻¹ ∈ localizedCoordinateRing r L (Ch (ci w)) (h w) ∧
      α (u (cj w)) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (u (ci w)) * ε) :
    IsNearOneChartSystem α (fun i => Desingularization.SemistableReduction.BirationalAlgebra.away (Ch i) (u i)) ci cj h := by
  have hle : ∀ i, Ch i ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (Ch i) (u i) := fun i x hx =>
    Algebra.subset_adjoin (Or.inl hx)
  have hinv : ∀ i, (u i)⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Ch i) (u i) := fun i =>
    Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨⟨fun w => extRing_mono (hle _) (hS.isCharts.mem_coordinateRing w), fun i => ?_, fun w => ?_⟩,
    hS.exists_value_one, hS.ne_zero⟩
  · obtain ⟨c, hc, hcu⟩ := hS.isCharts.partition_unity i
    exact ⟨c, fun w => extRing_mono (hle _) (hc w), hcu⟩
  · have hR : localizedCoordinateRing r L (Ch (ci w)) (h w) ≤
        localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.away (Ch (ci w)) (u (ci w))) (h w) :=
      extRingAway_le (extRing_le_extRingAway (hle _) _) (inv_mem_away _ _)
    have hsub : Desingularization.SemistableReduction.BirationalAlgebra.away (Ch (cj w)) (u (cj w)) ≤
        (localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.away (Ch (ci w)) (u (ci w))) (h w)).comap α := by
      refine Algebra.adjoin_le ?_
      rintro f (hf | hf)
      · exact hR (hS.isCharts.action_mem w f hf)
      · rw [Set.mem_singleton_iff] at hf
        subst hf
        obtain ⟨ε, hε, hu'⟩ := hu w
        show α (u (cj w))⁻¹ ∈ localizedCoordinateRing r L (Desingularization.SemistableReduction.BirationalAlgebra.away (Ch (ci w)) (u (ci w))) (h w)
        rw [map_inv₀, hu', mul_inv, mul_comm]
        refine Subalgebra.mul_mem _ (hR hε) ?_
        rw [← map_inv₀]
        exact mem_away_of_mem _ _ (algebraMap_mem_extRing _ (hinv _))
    exact fun f hf => hsub hf

end

end Desingularization.FunctorialResolution.JetTubes.CoefficientExtension
