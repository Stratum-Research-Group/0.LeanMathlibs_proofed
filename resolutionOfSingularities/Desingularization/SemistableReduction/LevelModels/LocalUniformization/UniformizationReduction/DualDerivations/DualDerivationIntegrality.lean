import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.DualDerivations.DualDerivationBasis
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace DerivationIntegrality
variable {K : IntermediateField k Ω} (C : ValuationChartsAndHenselization.ValuationChart w K)

theorem mem_of_mem_ring {f : Ω} (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, ⟨-, -, hBK⟩, hRB⟩ := C.aff
  rw [← SetLike.mem_coe, hRB] at hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
  exact div_mem ((hBK g).2 ⟨g, hg, 1, B.one_mem, by simp⟩) ((hBK h).2 ⟨h, hh, 1, B.one_mem, by simp⟩)

theorem inv_mem_localizationAtCenter_of_valuation_eq_one {B : Subalgebra (groundValuationRing k w) Ω} {u : Ω} (hu : u ∈ localizationAtCenter w B) (h1 : w u = 1) :
    u⁻¹ ∈ localizationAtCenter w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hu
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, inv_div g h⟩

omit C in
theorem derivation_apply_mem_of_mem_adjoin {S : Set Ω} (E : Derivation k K Ω) (R : Subalgebra (groundValuationRing k w) Ω)
    (hAK : ∀ x ∈ Algebra.adjoin (groundValuationRing k w) S, x ∈ K) (hAR : Algebra.adjoin (groundValuationRing k w) S ≤ R)
    (hS : ∀ s (hs : s ∈ S), E ⟨s, hAK s (Algebra.subset_adjoin hs)⟩ ∈ R) :
    ∀ x (hx : x ∈ Algebra.adjoin (groundValuationRing k w) S), E ⟨x, hAK x hx⟩ ∈ R := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hS x h
  | algebraMap c =>
    have : (⟨algebraMap (groundValuationRing k w) Ω c, hAK _ (Subalgebra.algebraMap_mem _ c)⟩ : K) = algebraMap k K (c : k) :=
      Subtype.ext rfl
    rw [this, E.map_algebraMap]; exact R.zero_mem
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, hAK _ (add_mem hx hy)⟩ : K) = ⟨x, hAK x hx⟩ + ⟨y, hAK y hy⟩ := rfl
    rw [this, map_add]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, hAK _ (mul_mem hx hy)⟩ : K) = ⟨x, hAK x hx⟩ * ⟨y, hAK y hy⟩ := rfl
    rw [this, E.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact add_mem (mul_mem (hAR hx) ihy) (mul_mem (hAR hy) ihx)

omit C in
theorem derivation_prod_eq_mul_sum {ι : Type} (E : Derivation k K Ω) (u : ι → K) (e : ι → Ω)
    (he : ∀ j, E (u j) = (u j : Ω) * e j) (s : Finset ι) :
    E (∏ j ∈ s, u j) = ((∏ j ∈ s, u j : K) : Ω) * ∑ j ∈ s, e j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, E.leibniz, ih, he, Finset.sum_insert ha]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    ring

theorem derivation_apply_complementCoord {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) = C.x0) :
    d i f = StandardEtaleChart.dualDerivationComplementCoord C i := by
  classical
  obtain ⟨xK, hxK⟩ : ∃ xK : Fin C.r → K, ∀ j, (xK j : Ω) = C.x j :=
    ⟨fun j => ⟨C.x j, mem_of_mem_ring C (C.x_mem j).1⟩, fun _ => rfl⟩
  have hxe : ∀ j, d i (xK j) = (xK j : Ω) * (if i = Sum.inl j then 1 else 0) := by
    intro j
    rw [hd i (Sum.inl j) (xK j) (hxK j)]
    split_ifs <;> simp [ValuationChartsAndHenselization.ValuationChart.logScale, hxK]
  have hP := derivation_prod_eq_mul_sum (d i) xK _ hxe Finset.univ
  have hprod : f * ∏ j, xK j = algebraMap k K C.π := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, hxK, hf]
    exact C.prod_eq
  have h0 := congrArg (d i) hprod
  rw [(d i).leibniz, (d i).map_algebraMap, hP] at h0
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at h0
  have hPne : ((∏ j, xK j : K) : Ω) ≠ 0 := by
    rw [IntermediateField.coe_prod]
    simp only [hxK]
    intro h
    have e := C.prod_eq
    rw [h, mul_zero] at e
    exact C.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 e.symm)
  have key : d i f = -(C.x0 * ∑ j, (if i = Sum.inl j then (1 : Ω) else 0)) := by
    rw [← hf]
    apply mul_left_cancel₀ hPne
    linear_combination h0
  rw [key]
  rcases i with i | i
  · simp [StandardEtaleChart.dualDerivationComplementCoord]
  · simp [StandardEtaleChart.dualDerivationComplementCoord]

theorem derivation_apply_mem_ring {θ : Ω} {G : Polynomial Ω} (hS : StandardEtaleChart.IsStandardEtalePresentation C θ G) {d : C.CoordinateIndex → Derivation k K Ω}
    (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : d i f ∈ C.R := by
  classical
  obtain ⟨-, hcoef, h0, h1, hR⟩ := hS
  have hB1R : Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) ≤ C.R := fun x hx => by
    rw [← SetLike.mem_coe, hR]; exact ⟨x, hx, 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hB1K : ∀ x ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))), x ∈ K :=
    fun x hx => mem_of_mem_ring C (hB1R hx)
  have hbase : StandardEtaleChart.coordSubalgebra C ≤ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  have hnuR : ∀ j, C.logScale j ∈ C.R := by
    rintro (j | j)
    · exact (C.x_mem j).1
    · exact C.R.one_mem
  have hgen0 : ∀ s (hs : s ∈ insert C.x0 (Set.range C.coord)),
      d i ⟨s, hB1K s (hbase (Algebra.subset_adjoin hs))⟩ ∈ C.R := by
    rintro s (rfl | ⟨j, rfl⟩)
    · rw [derivation_apply_complementCoord C hd i _ rfl]
      rcases i with i | i
      · exact neg_mem C.x0_mem.1
      · exact C.R.zero_mem
    · rw [hd i j _ rfl]
      split_ifs
      · exact hnuR j
      · exact C.R.zero_mem
  have hbase_d : ∀ x (hx : x ∈ StandardEtaleChart.coordSubalgebra C), d i ⟨x, hB1K x (hbase hx)⟩ ∈ C.R :=
    derivation_apply_mem_of_mem_adjoin (d i) C.R (fun x hx => hB1K x (hbase hx)) (hbase.trans hB1R) hgen0
  have hθB : θ ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  obtain ⟨θK, hθK⟩ : ∃ θK : K, (θK : Ω) = θ := ⟨⟨θ, hB1K θ hθB⟩, rfl⟩
  have hcK : ∀ n, G.coeff n ∈ K := fun n => hB1K _ (hbase (hcoef n))
  choose cK hcK' using fun n => (⟨⟨G.coeff n, hcK n⟩, rfl⟩ : ∃ c : K, (c : Ω) = G.coeff n)
  have hdc : ∀ n, d i (cK n) ∈ C.R := fun n => by
    have : cK n = ⟨G.coeff n, hB1K _ (hbase (hcoef n))⟩ := Subtype.ext (hcK' n)
    rw [this]; exact hbase_d _ (hcoef n)
  have hev : ∑ n ∈ G.support, cK n * θK ^ n = 0 := by
    apply Subtype.ext
    push_cast [hcK', hθK]
    rw [eval_eq_sum, Polynomial.sum_def] at h0
    exact h0
  have hdev := congrArg (d i) hev
  rw [map_sum, map_zero] at hdev
  have hterm : ∀ n, d i (cK n * θK ^ n) =
      (G.coeff n * (n : Ω) * θ ^ (n - 1)) * d i θK + θ ^ n * d i (cK n) := by
    intro n
    rw [(d i).leibniz, (d i).leibniz_pow]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, eq_natCast, IntermediateField.coe_pow,
      hcK', hθK]
    ring
  rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_add_distrib, ← Finset.sum_mul] at hdev
  have hu' : (derivative G).eval θ = ∑ n ∈ G.support, G.coeff n * (n : Ω) * θ ^ (n - 1) := by
    rw [derivative_eval, Polynomial.sum_def]
  rw [← hu'] at hdev
  have huR : (derivative G).eval θ ∈ C.R := by
    rw [hu']
    exact sum_mem fun n _ => mul_mem (mul_mem ((hbase.trans hB1R) (hcoef n)) (natCast_mem _ n))
      (pow_mem (hB1R hθB) _)
  have hu0 : (derivative G).eval θ ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
  have huinv : ((derivative G).eval θ)⁻¹ ∈ C.R := by
    have hc : (derivative G).eval θ ∈ localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) := by
      rw [← hR]; exact huR
    have := inv_mem_localizationAtCenter_of_valuation_eq_one hc h1
    rw [← hR] at this; exact this
  have hθe : d i θK = -(∑ n ∈ G.support, θ ^ n * d i (cK n)) * ((derivative G).eval θ)⁻¹ := by
    field_simp
    linear_combination hdev
  have hθd : d i ⟨θ, hB1K θ hθB⟩ ∈ C.R := by
    have : θK = ⟨θ, hB1K θ hθB⟩ := Subtype.ext hθK
    rw [← this, hθe]
    exact mul_mem (neg_mem (sum_mem fun n _ => mul_mem (pow_mem (hB1R hθB) n) (hdc n))) huinv
  have hB1d := derivation_apply_mem_of_mem_adjoin (d i) C.R hB1K hB1R (by
    rintro s (rfl | hs)
    · exact hθd
    · exact hgen0 s hs)
  have hfc : (f : Ω) ∈ localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) := by
    rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, hh1, hfgh⟩ := hfc
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have hrel : f * ⟨h, hB1K h hh⟩ = ⟨g, hB1K g hg⟩ := by
    apply Subtype.ext
    show (f : Ω) * h = g
    rw [hfgh, div_mul_cancel₀ _ hh0]
  have e := congrArg (d i) hrel
  rw [(d i).leibniz] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  have hhinv : h⁻¹ ∈ C.R := by
    have hc : h ∈ localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) :=
      ⟨h, hh, 1, Subalgebra.one_mem _, by simp, by simp⟩
    have := inv_mem_localizationAtCenter_of_valuation_eq_one hc hh1
    rw [← hR] at this; exact this
  have hdf : d i f = (d i ⟨g, hB1K g hg⟩ - f * d i ⟨h, hB1K h hh⟩) * h⁻¹ := by
    rw [← e]
    field_simp
    ring
  rw [hdf]
  exact mul_mem (sub_mem (hB1d g hg) (mul_mem hf (hB1d h hh))) hhinv

end DerivationIntegrality

theorem dualDerivationMapsRingOfStandardEtale : DualDerivationMapsRingOfStandardEtale k Ω w := fun _ C _ _ hS _ hd =>
  ⟨fun i f hf => DerivationIntegrality.derivation_apply_mem_ring C hS hd i f hf, fun i f hf => DerivationIntegrality.derivation_apply_complementCoord C hd i f hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
