import Foliation.AllRanks.Global.EtaleSpreading.StalkIsLocalization
import Foliation.AllRanks.Local.Uniformization.GenericSpreading
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverSpanTools
import Foliation.AllRanks.Global.InvariantIdeals.DerivationStableAway
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts IsLocalRing Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_adjoin_range_eq (B : Subalgebra k E) (hfg : B.FG) :
    ∃ (N : ℕ) (g : Fin N → E), Algebra.adjoin k (Set.range g) = B := by
  obtain ⟨t, ht⟩ := hfg
  exact ⟨t.card, fun l => t.equivFin.symm l, by
    rw [← ht]; congr 1; ext z
    exact ⟨by rintro ⟨l, rfl⟩; exact (t.equivFin.symm l).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩⟩

theorem subalgebra_smul_derivation_eq (C : Subalgebra k E) (c : C) (θ : Derivation k E E) : c • θ = (c : E) • θ :=
  Derivation.ext fun _ => rfl

theorem mem_logDer_iff {O : Type*} [CommRing O] [Algebra k O] {ι : Type*} (x : ι → O) (D : Derivation k O O) :
    D ∈ CodimOne.PowerSeries.logDerivations k O x ↔ ∀ i, D (x i) ∈ Ideal.span {x i} := Iff.rfl

section TTE

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem mem_TTO_iff (O : Subalgebra k E) {ι : Type*} (x : ι → O) (V : Derivation k O O) :
    V ∈ logFoliationOn K F O x ↔ (∀ i, V (x i) ∈ Ideal.span {x i}) ∧ ∃ θ ∈ extendedFoliation K F, ∀ s : O, θ (s : E) = ((V s : O) : E) := by
  unfold logFoliationOn; exact Submodule.mem_inf

def logTangentInE (C : Subalgebra k E) {ι : Type*} (x : ι → E) : Submodule C (Derivation k E E) where
  carrier := {θ | θ ∈ extendedFoliation K F ∧ (∀ z ∈ C, θ z ∈ C) ∧ ∀ i, ∃ w ∈ C, θ (x i) = x i * w}
  add_mem' := by
    rintro θ η ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨add_mem h1 h1', fun z hz => ?_, fun i => ?_⟩
    · rw [Derivation.add_apply]; exact add_mem (h2 z hz) (h2' z hz)
    · obtain ⟨w, hw, he⟩ := h3 i
      obtain ⟨w', hw', he'⟩ := h3' i
      exact ⟨w + w', add_mem hw hw', by rw [Derivation.add_apply, he, he', mul_add]⟩
  zero_mem' := ⟨zero_mem _, fun z _ => by rw [Derivation.zero_apply]; exact zero_mem _,
    fun i => ⟨0, zero_mem _, by rw [Derivation.zero_apply, mul_zero]⟩⟩
  smul_mem' := by
    rintro c θ ⟨h1, h2, h3⟩
    rw [subalgebra_smul_derivation_eq]
    refine ⟨Submodule.smul_mem _ _ h1, fun z hz => ?_, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul]; exact mul_mem c.2 (h2 z hz)
    · obtain ⟨w, hw, he⟩ := h3 i
      exact ⟨c * w, mul_mem c.2 hw, by rw [Derivation.smul_apply, smul_eq_mul, he]; ring⟩

theorem mem_logTangentInE_iff {C : Subalgebra k E} {ι : Type*} {x : ι → E} {θ : Derivation k E E} :
    θ ∈ logTangentInE K F C x ↔ θ ∈ extendedFoliation K F ∧ (∀ z ∈ C, θ z ∈ C) ∧ ∀ i, ∃ w ∈ C, θ (x i) = x i * w := Iff.rfl

def logTangentRestrict (C : Subalgebra k E) {ι : Type*} (x : ι → E) (hx : ∀ i, x i ∈ C) :
    logTangentInE K F C x →ₗ[C] logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C)) where
  toFun θ := ⟨Local.Uniformization.restrictDerivation C θ.1 θ.2.2.1, (mem_TTO_iff K F C _ _).2 ⟨fun i => by
      obtain ⟨w, hw, he⟩ := θ.2.2.2 i
      refine Ideal.mem_span_singleton'.2 ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      show w * x i = θ.1 (x i)
      rw [he, mul_comm],
    ⟨θ.1, θ.2.1, fun _ => rfl⟩⟩⟩
  map_add' _ _ := Subtype.ext (Derivation.ext fun _ => Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Derivation.ext fun _ => Subtype.ext rfl)

theorem le_fracE_of_fraction (C : Subalgebra k E) (hfr : ∀ z ∈ K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ z = a / b) :
    K ≤ InvariantIdeals.fractionFieldIn C := by
  intro z hz
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr z hz
  exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)

theorem logTangentRestrict_bijective [CharZero k] (hK : Algebra.IsAlgebraic K E) (C : Subalgebra k E) {ι : Type*} (x : ι → E)
    (hx : ∀ i, x i ∈ C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C) : Function.Bijective (logTangentRestrict K F C x hx) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK C hKC
    intro c hc
    have := congrArg (fun δ : logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C)) => ((δ.1 ⟨c, hc⟩ : C) : E)) h
    exact this
  · rintro ⟨V, hV⟩
    obtain ⟨hlog, θ, hθF, hθ⟩ := (mem_TTO_iff K F C _ V).1 hV
    have hθC : ∀ z ∈ C, θ z ∈ C := fun z hz => by
      have := hθ ⟨z, hz⟩
      rw [show z = ((⟨z, hz⟩ : C) : E) from rfl, this]
      exact (V _).2
    refine ⟨⟨θ, hθF, hθC, fun i => ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hlog i)
      refine ⟨a, a.2, ?_⟩
      calc θ (x i) = ((V ⟨x i, hx i⟩ : C) : E) := hθ ⟨x i, hx i⟩
        _ = ((a * ⟨x i, hx i⟩ : C) : E) := by rw [ha]
        _ = x i * a := by push_cast; ring
    · exact Subtype.ext (Derivation.ext fun c => Subtype.ext (hθ c))

noncomputable def logTangentRestrictEquiv [CharZero k] (hK : Algebra.IsAlgebraic K E) (C : Subalgebra k E) {ι : Type*}
    (x : ι → E) (hx : ∀ i, x i ∈ C) (hKC : K ≤ InvariantIdeals.fractionFieldIn C) :
    logTangentInE K F C x ≃ₗ[C] logFoliationOn K F C (fun i => (⟨x i, hx i⟩ : C)) :=
  LinearEquiv.ofBijective (logTangentRestrict K F C x hx) (logTangentRestrict_bijective K F hK C x hx hKC)

theorem derivation_mapsTo_adjoin_of_gens (S : Subalgebra k E) {N : ℕ} {g : Fin N → E} (θ : Derivation k E E)
    (hS : Algebra.adjoin k (Set.range g) ≤ S) (h : ∀ l, θ (g l) ∈ S) :
    ∀ z ∈ Algebra.adjoin k (Set.range g), θ z ∈ S := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
  | algebraMap c => rw [θ.map_algebraMap]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y hx hy h1 h2 =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hS hx) h2) (mul_mem (hS hy) h1)

theorem logTangentInE_le_locAt (B : Subalgebra k E) {N : ℕ} {g : Fin N → E} (hg : Algebra.adjoin k (Set.range g) = B)
    (Q : Ideal B) (hQ : Q.IsPrime) {ι : Type*} {x : ι → E} {θ : Derivation k E E} (h : θ ∈ logTangentInE K F B x) :
    θ ∈ logTangentInE K F (localizationAt B Q) x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hBQ := Local.Slicing.le_localizationAt B Q hQ
  refine ⟨h1, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨w, -, hw⟩ := Local.Uniformization.derivation_mem_ideal_of_generators hg hQ ⊤ θ
      (fun l => ⟨⟨θ (g l), hBQ (h2 _ (hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩))⟩, trivial, rfl⟩) z hz
    rw [hw]; exact w.2
  · obtain ⟨w, hw, he⟩ := h3 i
    exact ⟨w, hBQ hw, he⟩

theorem exists_common_denominator (B D : Subalgebra k E) (hden : ∀ z ∈ D, ∃ t ∈ B, t ≠ 0 ∧ t⁻¹ ∈ D ∧ t * z ∈ B)
    {α : Type*} [Fintype α] (z : α → E) (hz : ∀ a, z a ∈ D) :
    ∃ t ∈ B, t ≠ 0 ∧ t⁻¹ ∈ D ∧ ∀ a, t * z a ∈ B := by
  choose t htB ht0 hti htz using fun a => hden (z a) (hz a)
  refine ⟨∏ a, t a, prod_mem fun a _ => htB a, Finset.prod_ne_zero_iff.2 fun a _ => ht0 a, ?_, fun a => ?_⟩
  · rw [← Finset.prod_inv_distrib]; exact prod_mem fun a _ => hti a
  · rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ a), mul_comm (t a), mul_assoc]
    exact mul_mem (prod_mem fun b _ => htB b) (htz a)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem logTangentInE_common_basis (B D : Subalgebra k E) (hBD : B ≤ D) {N : ℕ} {g : Fin N → E}
    (hg : Algebra.adjoin k (Set.range g) = B) {ι : Type*} [Fintype ι] (x : ι → E) (hxB : ∀ i, x i ∈ B)
    {κ : Type*} [Fintype κ] (ze : κ → Derivation k E E) {M : ℕ} (τ : Fin M → Derivation k E E)
    (c : Fin M → κ → E)
    (hindB : ∀ a : κ → E, (∀ j, a j ∈ B) → ∑ j, a j • ze j = 0 → ∀ j, a j = 0)
    (hτ : ∀ θ ∈ logTangentInE K F B x, ∃ b : Fin M → E, (∀ m, b m ∈ B) ∧ θ = ∑ m, b m • τ m)
    (hτc : ∀ m, τ m = ∑ j, c m j • ze j)
    (hzeD : ∀ j, ze j ∈ logTangentInE K F D x) (hcD : ∀ m j, c m j ∈ D)
    (hden : ∀ z ∈ D, ∃ t ∈ B, t ≠ 0 ∧ t⁻¹ ∈ D ∧ t * z ∈ B) :
    Module.Free D (logTangentInE K F D x) ∧ Module.Finite D (logTangentInE K F D x) := by

  have hindD : ∀ a : κ → E, (∀ j, a j ∈ D) → ∑ j, a j • ze j = 0 → ∀ j, a j = 0 := by
    intro a ha h0 j
    obtain ⟨t, -, ht0, -, hta⟩ := exists_common_denominator B D hden a ha
    have h1 : ∑ j, (t * a j) • ze j = 0 := by
      simp only [mul_smul, ← Finset.smul_sum, h0, smul_zero]
    have := hindB (fun j => t * a j) hta h1 j
    exact (mul_eq_zero.1 this).resolve_left ht0

  have hspD : ∀ θ ∈ logTangentInE K F D x, ∃ a : κ → E, (∀ j, a j ∈ D) ∧ θ = ∑ j, a j • ze j := by
    intro θ hθ
    obtain ⟨hF, hC, hX⟩ := hθ
    choose w hwD hw using hX
    let z : Fin N ⊕ ι → E := Sum.elim (fun l => θ (g l)) w
    have hz : ∀ a, z a ∈ D := by
      rintro (l | i)
      · exact hC _ (hBD (hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩))
      · exact hwD i
    obtain ⟨t, htB, ht0, hti, htz⟩ := exists_common_denominator B D hden z hz
    have htθ : t • θ ∈ logTangentInE K F B x := by
      refine ⟨Submodule.smul_mem _ _ hF, ?_, fun i => ⟨t * w i, htz (Sum.inr i), ?_⟩⟩
      · intro y hy
        rw [← hg] at hy
        refine derivation_mapsTo_adjoin_of_gens B (t • θ) hg.le (fun l => ?_) y hy
        rw [Derivation.smul_apply, smul_eq_mul]
        exact htz (Sum.inl l)
      · rw [Derivation.smul_apply, smul_eq_mul, hw i]; ring
    obtain ⟨b, hbB, hb⟩ := hτ _ htθ
    refine ⟨fun j => t⁻¹ * ∑ m, b m * c m j, fun j => mul_mem hti (sum_mem fun m _ =>
      mul_mem (hBD (hbB m)) (hcD m j)), ?_⟩
    have e1 : θ = t⁻¹ • (t • θ) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [e1, hb]
    simp only [hτc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]

  let v : κ → logTangentInE K F D x := fun j => ⟨ze j, hzeD j⟩
  have hli : LinearIndependent D v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h1 : ∑ j, (a j : E) • ze j = 0 := by
      have := congrArg Subtype.val ha
      simpa [v, Submodule.coe_sum, subalgebra_smul_derivation_eq] using this
    exact Subtype.ext (hindD (fun j => (a j : E)) (fun j => (a j).2) h1 j)
  have hsp : ⊤ ≤ Submodule.span D (Set.range v) := by
    rintro ⟨θ, hθ⟩ -
    obtain ⟨a, haD, he⟩ := hspD θ hθ
    have : (⟨θ, hθ⟩ : logTangentInE K F D x) = ∑ j, (⟨a j, haD j⟩ : D) • v j := by
      apply Subtype.ext
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, subalgebra_smul_derivation_eq]
      exact he
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bas := Module.Basis.mk hli hsp
  exact ⟨Module.Free.of_basis bas, Module.Finite.of_basis bas⟩

end TTE

end Foliation.AllRanks.Global.EtaleSpreading
