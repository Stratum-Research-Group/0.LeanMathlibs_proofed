import Mathlib
import Foliation.AllRanks.Global.Stages.BlowupPointRootChart
import Foliation.AllRanks.Global.Stages.MaximalIdealTransportUnderValuation

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def DominatesPoint (K : IntermediateField k E) (W : ValuationSubring E) (R : Subalgebra k K) : Prop :=
  (∀ x ∈ R, ((x : K) : E) ∈ W) ∧ ∀ x ∈ nonUnits R, ((x : K) : E) ∈ W.nonunits

set_option maxHeartbeats 2000000 in
theorem exists_dominated_point_nbl (K : IntermediateField k E) (W : ValuationSubring E) (Y : Model k K) (c : IdealSheaf k K)
    (R : Subalgebra k K) (hRY : R ∈ Y) (hR : DominatesPoint K W R) (S : Finset K) (hS0 : ∃ f ∈ S, f ≠ 0)
    (hcS : c R = spanIn R (S : Set K)) : ∃ R' ∈ normalizedBlowup Y c, DominatesPoint K W R' := by
  classical
  obtain ⟨hRW, hRnu⟩ := hR

  obtain ⟨f, hfS, hf0, hfmax⟩ : ∃ f ∈ S, f ≠ 0 ∧ ∀ g ∈ S, ((g / f : K) : E) ∈ W := by
    have hSne : (S.filter (· ≠ 0)).Nonempty := by
      obtain ⟨f, hf, hf0⟩ := hS0; exact ⟨f, Finset.mem_filter.2 ⟨hf, hf0⟩⟩
    obtain ⟨f, hfS, hmax⟩ := Finset.exists_max_image _ (fun g : K => W.valuation ((g : K) : E)) hSne
    obtain ⟨hf, hf0⟩ := Finset.mem_filter.1 hfS
    refine ⟨f, hf, hf0, fun g hg => ?_⟩
    by_cases hg0 : g = 0
    · rw [hg0, zero_div]; simp
    · rw [← W.valuation_le_one_iff]
      have h1 := hmax g (Finset.mem_filter.2 ⟨hg, hg0⟩)
      have hf0' : ((f : K) : E) ≠ 0 := by simpa using hf0
      have hv0 : W.valuation ((f : K) : E) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hf0'
      push_cast
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.2 hv0)).2 h1
  have hfc : f ∈ c R := by rw [hcS]; exact Submodule.subset_span hfS
  have hcf : ∀ g ∈ c R, ((g / f : K) : E) ∈ W := by
    intro g hg
    rw [hcS] at hg
    have hg' : g ∈ Submodule.span R (S : Set K) := hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx => exact hfmax x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; push_cast at hx hy ⊢; exact W.add_mem _ _ hx hy
    | smul r x _ hx =>
      show (((r : K) * x / f : K) : E) ∈ W
      rw [mul_div_assoc]; push_cast at hx ⊢; exact W.mul_mem _ _ (hRW _ r.2) hx
  set C0 := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' c R) with hC0
  have hC0W : ∀ x ∈ C0, ((x : K) : E) ∈ W := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨g, hg, rfl⟩
      · exact hRW y hy
      · exact hcf g hg
    | algebraMap c0 => simpa using hRW _ (R.algebraMap_mem c0)
    | add x y _ _ hx hy => simpa using W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => simpa using W.mul_mem _ _ hx hy
  set A := normalization C0 with hA
  have hAW : ∀ x ∈ A, ((x : K) : E) ∈ W := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      have hy' : IsIntegral C0 y := hy
      have h1 : IsIntegral (C0.map K.val) ((y : K) : E) :=
        IsIntegral.map_of_comp_eq (K.val.subalgebraMap _).toRingHom K.val.toRingHom (RingHom.ext fun _ => rfl) hy'
      exact mem_valuationSubring_of_isIntegral W (R := C0.map K.val) (fun z => by obtain ⟨_, ⟨w, hw, rfl⟩⟩ := z; exact hC0W w hw) h1
    | algebraMap c0 => simpa using hRW _ (R.algebraMap_mem c0)
    | add x y _ _ hx hy => simpa using W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => simpa using W.mul_mem _ _ hx hy
  let ψ : A →+* W :=
    { toFun := fun a => ⟨((a : K) : E), hAW a a.2⟩, map_one' := Subtype.ext (by simp),
      map_mul' := fun _ _ => Subtype.ext (by simp), map_zero' := Subtype.ext (by simp),
      map_add' := fun _ _ => Subtype.ext (by simp) }
  set p : Ideal A := (IsLocalRing.maximalIdeal W).comap ψ with hp
  haveI hpp : p.IsPrime := Ideal.comap_isPrime _ _
  have hpW : ∀ a : A, a ∈ p ↔ ((a : K) : E) ∈ W.nonunits := fun a => by
    rw [hp, Ideal.mem_comap, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h => ⟨hAW a a.2, h⟩, fun ⟨_, h⟩ => h⟩
  set R' := Desingularization.LogRegularModels.localizationAt A p with hR'
  have hR'W : ∀ y ∈ R', ((y : K) : E) ∈ W := by
    intro y hy
    obtain ⟨a, t, ht, rfl⟩ := exists_eq_div_of_mem_locE A p hpp hy
    have htW := inv_mem_of_not_mem_nonunits (hAW t t.2) (fun h => ht ((hpW t).2 h))
    push_cast
    rw [div_eq_mul_inv]; exact W.mul_mem _ _ (hAW a a.2) htW.2
  have hRA : ∀ x ∈ R, x ∈ A := fun x hx => Algebra.subset_adjoin (show IsIntegral C0 x by
    have e : x = algebraMap C0 K ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ := rfl
    rw [e]; exact isIntegral_algebraMap)
  have hAR' : ∀ x ∈ A, x ∈ R' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨R', ⟨R, hRY, f, hfc, hf0, A, rfl, ⟨p, hpp, rfl⟩, ?_⟩, hR'W, ?_⟩
  · refine ⟨fun x hx => hAR' x (hRA x hx), fun x hx => ⟨hAR' x (hRA x hx.1), fun hU => ?_⟩⟩
    have h1 := hRnu x hx
    have h2 := hR'W _ hU.2.2
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    rcases h1 with h0 | hinv
    · exact hU.2.1 (by simpa using h0)
    · exact hinv (by simpa using h2)
  · rintro y ⟨hy, hyU⟩
    obtain ⟨a, t, ht, rfl⟩ := exists_eq_div_of_mem_locE A p hpp hy
    have htW := inv_mem_of_not_mem_nonunits (hAW t t.2) (fun h => ht ((hpW t).2 h))
    have ht0 : (t : K) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
    have ha : a ∈ p := by
      by_contra ha
      apply hyU
      have ha0 : (a : K) ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h]; exact p.zero_mem)
      refine ⟨hy, div_ne_zero ha0 ht0, ?_⟩
      rw [inv_div, div_eq_mul_inv]
      exact R'.mul_mem (hAR' _ t.2) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
    obtain ⟨haW, hamax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 ((hpW a).1 ha)
    have e : (((a : K) / (t : K) : K) : E) = ((a : K) : E) * ((t : K) : E)⁻¹ := by push_cast; rw [div_eq_mul_inv]
    rw [e, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨W.mul_mem _ _ haW htW.2, (IsLocalRing.maximalIdeal W).mul_mem_right (⟨_, htW.2⟩ : W) hamax⟩

end Foliation.AllRanks.Global.Stages
