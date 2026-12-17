import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Taylor
import LargeCharacteristic.Invariant.TayAdmissible
import LargeCharacteristic.Invariant.TayFiniteField
import LargeCharacteristic.Invariant.TayTranslation
import LargeCharacteristic.Invariant.TayKernel
import LargeCharacteristic.Invariant.TayGeneric

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

theorem riTay_admissible_map {β σ' : Type*} {k' : Type u} [Field k'] [CharP k' p] {j : k →+* k'} {b : β → k}
    {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    {c : ι → MvPowerSeries ζ k} {v : Centre ζ k} (h : F.Admissible c v) :
    ∃ v' : Centre (ζ ⊕ (s ⊕ σ')) k',
      v'.Y = Sum.elim (fun z => θ (v.Y z)) (fun u => MvPowerSeries.X (Sum.inr u)) ∧
      v'.w = Sum.elim v.w 0 ∧ (∀ a, v'.ideal a = (v.ideal a).map θ) ∧
      (F.map θ).Admissible (fun i => θ (c i)) v' := by
  let v' : Centre (ζ ⊕ (s ⊕ σ')) k' :=
    ⟨Sum.elim (fun z => θ (v.Y z)) (fun u => MvPowerSeries.X (Sum.inr u)), Sum.elim v.w 0,
      riTay_isParameters hθ v.isParameters, by
        rintro (z | x)
        · exact v.nonneg z
        · simp⟩
  have hI : ∀ a, v'.ideal a = (v.ideal a).map θ := riTay_ideal_map v v' rfl rfl
  refine ⟨v', rfl, rfl, hI, ?_, fun i l hl1 hl => ?_⟩
  · rintro (z | x)
    · exact h.1 z
    · simp [v']
  · rw [hI]
    simp only [map_f, map_deg]
    rw [← Polynomial.map_taylor, Polynomial.coeff_map]
    exact Ideal.mem_map_of_mem θ (h.2 i l hl1 hl)

theorem riTay_inv_le [NeZero N] [Finite ι] {β σ' : Type*} {k' : Type u} [Field k'] [CharP k' p]
    {j : k →+* k'} {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) + 1 ≤ N) :
    F.inv g ≤ (F.map θ).inv g := by
  classical
  by_contra hne
  have hlt : (F.map θ).inv g < F.inv g := lt_of_not_ge hne
  obtain ⟨K, _, _, j₃, e, B', θ₃, hθ₃, hB, hgen, hlt₃⟩ := F.riTay_exists_finiteField hθ g hg hcard hlt
  have hcard' : Fintype.card (ζ ⊕ (s ⊕ σ')) ≤ N := by omega
  obtain ⟨c, v, hopt⟩ := (F.map θ₃).exists_isOptimal g hg hcard' (ne_top_of_lt hlt₃)

  set bK : {i // i ∉ s} ⊕ Fin e → K := Sum.elim (fun i => j₃ (b i)) B' with hbK
  let u : (Set.range (Sum.inr : Fin e → {i // i ∉ s} ⊕ Fin e)) → Fin e ⊕ σ' :=
    fun x => Sum.inl x.2.choose
  have hu : ∀ i, u ⟨Sum.inr i, i, rfl⟩ = Sum.inl i := fun i => by
    have h := (⟨i, rfl⟩ : ∃ i', (Sum.inr i' : {i // i ∉ s} ⊕ Fin e) = Sum.inr i).choose_spec
    simp only [u]
    exact congrArg Sum.inl (Sum.inr_injective h)
  obtain ⟨Tr, hTr⟩ := exists_isTaylorMap hB (Set.range Sum.inr) u
  have hTr0 : ∀ a, MvPowerSeries.constantCoeff (Tr a) = a := hTr.constantCoeff_apply
  have hTrB : ∀ i, Tr (B' i) = MvPowerSeries.C (B' i) + MvPowerSeries.X (Sum.inl i) := fun i => by
    have := hTr.apply_of_mem (Sum.inr i) ⟨i, rfl⟩
    rw [hu] at this
    exact this
  have hTrb : ∀ i : {i // i ∉ s}, Tr (j₃ (b i)) = MvPowerSeries.C (j₃ (b i)) := fun i =>
    hTr.apply_of_not_mem (Sum.inl i) (by rintro ⟨x, hx⟩; exact Sum.inr_ne_inl hx)

  let y : ζ ⊕ (s ⊕ σ') → MvPowerSeries (Fin e ⊕ σ') K :=
    Sum.elim (fun _ => 0) (Sum.elim (fun i => MvPowerSeries.C (j₃ (b i)) - Tr (j₃ (b i)))
      (fun x => MvPowerSeries.X (Sum.inr x)))
  have hy : ∀ t, y t ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin e ⊕ σ' → MvPowerSeries (Fin e ⊕ σ') K)) := by
    rintro (z | i | x)
    · exact Ideal.zero_mem _
    · refine riTay_seriesMaximalIdeal_le_span (mem_seriesMaximalIdeal.2 ?_)
      simp [y, hTr0]
    · exact Ideal.subset_span ⟨_, rfl⟩
  obtain ⟨π, ⟨hπC, hπX, hπm⟩, -⟩ := substitution_existsUnique (σ := ζ ⊕ (s ⊕ σ')) (k := K) Tr
    (Ideal.span (Set.range (MvPowerSeries.X : Fin e ⊕ σ' → MvPowerSeries (Fin e ⊕ σ') K))) y hy
  have hspan_le : Ideal.span (Set.range (MvPowerSeries.X : Fin e ⊕ σ' → MvPowerSeries (Fin e ⊕ σ') K)) ≤
      seriesMaximalIdeal (Fin e ⊕ σ') K := by
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact X_mem_seriesMaximalIdeal x
  have hπm' : ∀ n : ℕ, (seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n).map π ≤
      seriesMaximalIdeal (Fin e ⊕ σ') K ^ n := fun n => (hπm n).trans (Ideal.pow_right_mono hspan_le n)
  have hπC' : ∀ a, π (MvPowerSeries.C a) = Tr a := fun a => RingHom.congr_fun hπC a
  have hplus : ∀ t, 0 < v.w t → v.Y t ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K)) := fun t ht =>
    riTay_kernel_le_span hθ₃ hB hgen hTr0 hTrB hTrb hπC' (fun z => hπX _) (fun i => hπX _)
      (fun x => hπX _) hπm'
      (F.riTay_translation_kills hθ₃ hB hTr0 hTrB hTrb hπC' (fun z => hπX _) (fun i => hπX _)
        (fun x => hπX _) hπm' g hg hcard hopt t ht)
  have hle := F.riTay_inv_le_of_plus_mem_span hθ₃ g hg hcard' hopt.1 hplus
  rw [hopt.2] at hle
  exact absurd (hle.trans_lt hlt₃) (lt_irrefl _)

end MonicSystem

end LargeCharacteristic

end
