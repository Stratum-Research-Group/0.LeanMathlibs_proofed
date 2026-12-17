import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GroupLawCondition
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace FormalGroupLawCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem expansionCoeff_mem_of_mem (p : ℕ) [hp : Fact p.Prime] [CharP K p] (U : Subalgebra k Ω) (τ : K →ₐ[k] PowerSeries K)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (tt : Fin D → K) (hτt : ∀ i, τ (tt i) ∈ coeffSubring U)
    (hsp : ∀ f : K, (f : Ω) ∈ U → ∃ c : (Fin D → Fin p) → K, (∀ I, ((c I : K) : Ω) ∈ U) ∧
      f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ p) (f : K) (hf : (f : Ω) ∈ U) (e : ℕ) : expansionCoeff τ e f ∈ U := by
  haveI : CharP (PowerSeries K) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := K)) p
  have key : ∀ n : ℕ, ∀ f : K, (f : Ω) ∈ U → ∃ P ∈ coeffSubring (K := K) U, PowerSeries.X ^ (n + 1) ∣ τ f - P := by
    intro n
    induction n with
    | zero =>
      intro f hf
      refine ⟨PowerSeries.C f, fun e => ?_, ?_⟩
      · rw [PowerSeries.coeff_C]; split_ifs
        · exact hf
        · exact zero_mem _
      · rw [zero_add, pow_one, PowerSeries.X_dvd_iff, map_sub, hτ0, PowerSeries.constantCoeff_C, sub_self]
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, rfl⟩ := hsp f hf
      choose P hP hd using fun I => ih (c I) (hc I)
      refine ⟨∑ I, (∏ i, τ (tt i) ^ (I i : ℕ)) * P I ^ p,
        sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (hτt i) _) (pow_mem (hP I) _), ?_⟩
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun I _ => ?_
      rw [map_mul, map_prod, map_pow]
      simp only [map_pow]
      rw [← mul_sub, ← sub_pow_char]
      refine Dvd.dvd.mul_left ?_ _
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd (hd I) p)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by nlinarith [hp.out.two_le])
  obtain ⟨P, hP, hd⟩ := key e f hf
  have h0 := PowerSeries.X_pow_dvd_iff.1 hd e (Nat.lt_succ_self e)
  rw [map_sub, sub_eq_zero] at h0
  unfold expansionCoeff
  rw [h0]; exact hP e

variable (σ : TaylorTranslationChart.RegularLogChart K)
theorem mem_field_of_mem_ring {x : Ω} (hx : x ∈ σ.R) : x ∈ K := by
  obtain ⟨κ, B, hB, hS⟩ := σ.aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩
theorem coords_mem_ring (i : σ.CoordIndex) : σ.coords i ∈ σ.R := by
  rcases i with a | b | c
  exacts [(σ.x_mem a).1, (σ.y_mem b).1, σ.W_mem c]
theorem monomialCoordsOrOne_mem_ring (i : σ.CoordIndex) : σ.monomialCoordsOrOne i ∈ σ.R := by
  rcases i with a | b
  exacts [(σ.x_mem a).1, one_mem _]
theorem normValuation_lt_one_iff {z : Ω} : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by
  rw [show normValuation Ω z = ‖z‖₊ from rfl, ← NNReal.coe_lt_coe]; simp

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents in
theorem hasPBasisComponentsIn_coords [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (e : Fin D ≃ σ.CoordIndex) {f : Ω} (hf : f ∈ σ.R) :
    HasPBasisComponentsIn (ringExpChar Ω) (σ.coords ∘ e) σ.R f := by
  obtain ⟨κ, B, hB, hS⟩ := σ.aff
  have hR : σ.R = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (hS.trans (coe_centerSubalgebra (w := normValuation Ω) B).symm)
  have hT : ∀ i, (σ.coords ∘ e) i ∈ σ.R := fun i => coords_mem_ring σ _
  have h := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness.mem_closure_pow_union_range_of_isAffineModel hk hB (x := σ.x) (y := σ.y) (W := σ.W)
    (fun i => ⟨hR ▸ (σ.x_mem i).1, normValuation_lt_one_iff.2 (σ.x_mem i).2.2⟩) (fun j => ⟨hR ▸ (σ.y_mem j).1, normValuation_lt_one_iff.2 (σ.y_mem j).2⟩)
    (fun l => hR ▸ σ.W_mem l) (fun f hf h1 => hR ▸ σ.max_eq f (hR ▸ hf) (normValuation_lt_one_iff.1 h1))
    (fun f hf => by
      obtain ⟨g, hg, h⟩ := σ.res_pb f (hR ▸ hf)
      exact ⟨g, fun I => hR ▸ hg I, normValuation_lt_one_iff.2 h⟩) f (hR ▸ hf)
  rw [← hR] at h
  clear hf
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · simpa using hasPBasisComponentsIn_mul_pow _ _ (Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_one (p := ringExpChar Ω) hT) ha
    · have := Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_self (p := ringExpChar Ω) hT (e.symm i)
      simpa [TaylorTranslationChart.RegularLogChart.coords] using this
  | zero => exact hasPBasisComponentsIn_zero _ _
  | one => exact Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.hasPBasisComponentsIn_one hT
  | add x y _ _ hx hy => exact hasPBasisComponentsIn_add _ _ hx hy
  | neg x _ hx =>
    have := hasPBasisComponentsIn_mul_pow _ _ hx (neg_mem (one_mem σ.R))
    rwa [neg_one_pow_char, mul_neg_one] at this
  | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul _ _ hT hx hy

end FormalGroupLawCoefficients

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.FormalGroupLawCoefficients in
theorem existsTranslationOfChartTranslation_of_charP {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsTranslationOfChartTranslation k Ω := by
  have hq : p = ringExpChar Ω := by
    haveI : ExpChar Ω p := ExpChar.prime Fact.out
    exact (ringExpChar.eq Ω p).symm
  subst hq
  intro K Ax
  haveI : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP K.val.toRingHom _).2 inferInstance
  let idx : Fin (Fintype.card Ax.σ.CoordIndex) ≃ Ax.σ.CoordIndex := (Fintype.equivFin _).symm
  let tI : Ax.σ.CoordIndex → K := fun i => ⟨Ax.σ.coords i, mem_field_of_mem_ring Ax.σ (coords_mem_ring Ax.σ i)⟩
  let ttK : Fin (Fintype.card Ax.σ.CoordIndex) → K := tI ∘ idx
  let νK : Ax.σ.CoordIndex → K := fun i => ⟨Ax.σ.monomialCoordsOrOne i, mem_field_of_mem_ring Ax.σ (monomialCoordsOrOne_mem_ring Ax.σ i)⟩
  have hcoord : ∀ i, Ax.τ (ttK i) = PowerSeries.C (ttK i) +
      (if idx i = Ax.l then PowerSeries.C (νK (idx i)) * PowerSeries.X else 0) :=
    fun i => Ax.taylor_coord (idx i) (ttK i) (νK (idx i)) rfl rfl
  let c : K := Sum.elim (fun _ => (1 : K)) (fun _ => (0 : K)) Ax.l
  have hc1 : ‖(c : Ω)‖ ≤ 1 := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hcfix : Ax.τ c = PowerSeries.C c := by
    rcases hl : Ax.l with a | b <;> simp [c, hl]
  have hνl : Ax.τ (νK Ax.l) = PowerSeries.C (νK Ax.l) + PowerSeries.C (c * νK Ax.l) * PowerSeries.X := by
    rcases hl : Ax.l with a | b
    · have := Ax.taylor_coord (Sum.inl a) (νK (Sum.inl a)) (νK (Sum.inl a)) rfl rfl
      rw [hl, if_pos rfl] at this
      rw [this]; simp [c, hl]
    · have h1 : νK (Sum.inr b) = 1 := Subtype.ext rfl
      rw [h1]; simp [c, hl]
  have hτt : ∀ i, Ax.τ (ttK i) ∈ coeffSubring Ax.σ.R := by
    intro i
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h]
      intro e; rw [coeff_C_add_C_mul_X]
      split_ifs
      · exact coords_mem_ring Ax.σ _
      · exact monomialCoordsOrOne_mem_ring Ax.σ _
      · exact zero_mem _
    · rw [hcoord, if_neg h, add_zero]
      intro e; rw [PowerSeries.coeff_C]
      split_ifs
      · exact coords_mem_ring Ax.σ _
      · exact zero_mem _
  have hpoly : ∀ i, ∃ d, ∀ e, d < e → expansionCoeff Ax.τ e (ttK i) = 0 := by
    intro i
    refine ⟨1, fun e he => ?_⟩
    simp only [expansionCoeff]
    by_cases h : idx i = Ax.l
    · rw [hcoord, if_pos h, coeff_C_add_C_mul_X, if_neg (by omega), if_neg (by omega)]; rfl
    · rw [hcoord, if_neg h, add_zero, PowerSeries.coeff_C, if_neg (by omega)]; rfl
  have hlaw : ∀ i, SatisfiesLawAt Ax.τ c (ttK i) := by
    intro i
    by_cases h : idx i = Ax.l
    · refine satisfiesLawAt_of_eq_C_add_C_mul_X Ax.τ c (ttK i) (νK (idx i)) (by rw [hcoord, if_pos h]) ?_
      rw [h]; exact hνl
    · exact satisfiesLawAt_of_eq_C Ax.τ c (by rw [hcoord, if_neg h, add_zero])
  have hpI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) tI := by
    intro f
    obtain ⟨a, ⟨ha, hf⟩, hu⟩ := Ax.σ.pb f f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, fun b hb => ?_⟩
    · apply Subtype.ext
      simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      push_cast
      exact hf
    · have := hu (fun I => (b I : Ω)) ⟨fun I => (b I).2, by
        have h := congrArg Subtype.val hb
        simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial] at h
        push_cast at h
        exact h⟩
      funext I
      exact Subtype.ext (congrFun this I)
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) ttK := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv idx hpI
  have hsp : ∀ f : K, (f : Ω) ∈ Ax.σ.R → ∃ c : (Fin (Fintype.card Ax.σ.CoordIndex) → Fin (ringExpChar Ω)) → K,
      (∀ I, ((c I : K) : Ω) ∈ Ax.σ.R) ∧ f = ∑ I, (∏ i, ttK i ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
    intro f hf
    obtain ⟨a, ha, e⟩ := hasPBasisComponentsIn_coords Ax.σ hk idx hf
    refine ⟨fun I => ⟨a I, mem_field_of_mem_ring Ax.σ (ha I)⟩, ha, Subtype.ext ?_⟩
    push_cast
    exact e
  let capN : ℝ≥0 := ⟨Ax.cap, Ax.cap_pos.le⟩
  have hc0 : 0 < capN := NNReal.coe_pos.1 Ax.cap_pos
  have hc1' : capN < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact Ax.cap_lt
  exact ⟨{ τ := Ax.τ, τ0 := Ax.id0, cap := capN, cap_pos := hc0, cap_lt := hc1', Sg := Ax.σ.R
           Sg_aff := Ax.σ.aff, Sg_co := fun f e hf => expansionCoeff_mem_of_mem _ _ Ax.τ Ax.id0 ttK hτt hsp f hf e
           D := _, tt := ttK, tt_mem := fun i => coords_mem_ring Ax.σ _, pb := hpb, span := hsp, poly := hpoly
           lawc := c, law_le := hc1, map_lawConst_eq_C := hcfix
           law := fun f => satisfiesLawAt_of_satisfiesLawAt_pBasis Ax.τ Ax.id0 _ ttK hpb c hlaw f }, rfl, rfl, rfl⟩

end Desingularization.LogResolution.FormalFlows
