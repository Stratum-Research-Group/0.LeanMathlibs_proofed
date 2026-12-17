import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SeparableApproximation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

theorem valuation_lt_iff_norm_lt (a : E) (ε : ℝ≥0) : NormedField.valuation a < ε ↔ ‖a‖ < ε := by
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]

theorem valuation_le_iff_norm_le (a : E) (ε : ℝ≥0) : NormedField.valuation a ≤ ε ↔ ‖a‖ ≤ ε := by
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm]

theorem isCompleteValuation_of_completeSpace [CompleteSpace E] : IsCompleteValuation (NormedField.valuation (K := E)) := by
  intro x hx
  have hc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε.toNNReal (Real.toNNReal_pos.2 hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := (valuation_lt_iff_norm_lt _ _).1 (hN m hm n hn)
    rw [Real.coe_toNNReal _ hε.le] at this
    rwa [dist_eq_norm]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hy
  obtain ⟨N, hN⟩ := hy ε (by exact_mod_cast hε)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [dist_eq_norm] at this
  exact (valuation_lt_iff_norm_lt _ _).2 this

theorem mem_closure_of_mem_closure_normedFieldValuation {S : Set E} {a : E} (h : a ∈ closure (NormedField.valuation (K := E)) S) : a ∈ _root_.closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, hb, hab⟩ := (mem_closure_iff _).1 h ε.toNNReal (Real.toNNReal_pos.2 hε)
  refine ⟨b, hb, ?_⟩
  have := (valuation_lt_iff_norm_lt _ _).1 hab
  rw [Real.coe_toNNReal _ hε.le] at this
  rwa [dist_eq_norm]

end

theorem exists_aeval_eq_of_mem_ringAdjoin {L : Type u} [Field L] (kst : Subfield L) {M : ℕ} (h : Fin M → L) {b : L}
    (hb : b ∈ Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin kst h) : ∃ Q : MvPolynomial (Fin M) kst, aeval h Q = b := by
  have hle : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin kst h ≤ (aeval (R := kst) h).range.toSubring := by
    refine Subring.closure_le.2 ?_
    rintro a (ha | ⟨i, rfl⟩)
    · exact ⟨C ⟨a, ha⟩, by simp; rfl⟩
    · exact ⟨X i, by simp⟩
  obtain ⟨Q, hQ⟩ := hle hb
  exact ⟨Q, hQ⟩

theorem existsSeparableDenseModel (p : ℕ) [hp : Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsSeparableDenseModel.{u} p := by
  intro E _ _ _ _ K' _ L _ _ D M h hG δ hδ
  classical
  obtain ⟨_, _, hfrac, τA, hτA, hτApb⟩ := hG
  set w := NormedField.valuation (K := E)
  set s : Fin D.e0 ⊕ Fin D.e'' → D.kst := Sum.elim D.s0 D.ss
  have hs : ∀ f : D.kst, ∃ a : (Fin D.e0 ⊕ Fin D.e'' → Fin p) → D.kst, f = ∑ I, (∏ i, s i ^ (I i : ℕ)) * a I ^ p :=
    fun f => (D.pbst f).exists
  choose ex hex using hs
  set χ : D.kst →+* E := D.x.comp D.kst.subtype
  have memKxy : ∀ a ∈ K', a ∈ D.adjoinImageCoords := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hs0 : ∀ i, D.x (D.s0 i : L) ∈ K' := fun i => by
    obtain ⟨i', e⟩ := D.s0_tb i; rw [e]; exact D.x_tb i'
  set c0 : Fin D.e0 → D.adjoinImageCoords := fun i => ⟨D.x (D.s0 i : L), memKxy _ (hs0 i)⟩
  set alK : D.kst → D.adjoinImageCoords := fun c => ⟨D.al c, memKxy _ (D.al_mem c)⟩
  set ρ0 : ℝ≥0 := D.ρ0.toNNReal
  have hρ : ρ0 < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal']
    exact max_lt D.ρ0_lt one_pos
  have hcl : ∀ c, w (χ c - alK c) ≤ ρ0 := fun c => by
    rw [valuation_le_iff_norm_le]; exact (D.al_lnk c).trans (Real.le_coe_toNNReal _)
  have hal1 : ∀ c, w (alK c : E) ≤ 1 := fun c => by
    rw [valuation_le_iff_norm_le]; simpa using D.al_le c
  set τ : Fin D.l ⊕ Fin D.m → L := Sum.elim D.tb D.y
  have hτK : ∀ I : Fin D.l ⊕ Fin D.m → Fin p, D.x (∏ i, τ i ^ (I i : ℕ)) ∈ D.adjoinImageCoords := by
    intro I
    rw [map_prod]
    refine D.adjoinImageCoords.prod_mem fun i _ => ?_
    rw [map_pow]
    refine D.adjoinImageCoords.pow_mem ?_ _
    cases i with
    | inl i => exact memKxy _ (D.x_tb i)
    | inr k => exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  set T : (Fin D.l ⊕ Fin D.m → Fin p) → D.adjoinImageCoords := fun I => ⟨_, hτK I⟩
  have hexp : ∀ a ∈ Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin D.kst h, ∃ Q : (Fin D.l ⊕ Fin D.m → Fin p) → MvPolynomial (Fin M) D.kst,
      a = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * aeval h (Q I) ^ p := by
    intro a ha
    obtain ⟨c, hc⟩ := (hτApb ⟨a, ha⟩).exists
    have hc' := congrArg (fun z : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin D.kst h => (z : L)) hc
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, hτA] at hc'
    choose Q hQ using fun I => exists_aeval_eq_of_mem_ringAdjoin D.kst h (c I).2
    refine ⟨Q, ?_⟩
    rw [hc']
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hQ I]
  have hmem : ∀ j : Fin M ⊕ Fin D.e'', Sum.elim (fun i => h i) (fun k => (D.ss k : L)) j ∈
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin D.kst h := by
    intro j
    cases j with
    | inl i => exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    | inr k => exact Subring.subset_closure (Or.inl (D.ss k).2)
  choose P hP using fun j => hexp _ (hmem j)
  set g : Fin M → E := fun i => D.x (h i)
  have hxa : ∀ Q : MvPolynomial (Fin M) D.kst, D.x (aeval h Q) = eval₂ χ g Q := fun Q => by
    rw [aeval_def, MvPolynomial.eval₂_comp_left]; rfl
  have hP' : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, (T I : E) * (eval₂ χ g (P j I)) ^ p := by
    intro j
    have e := congrArg D.x (hP j)
    rw [map_sum] at e
    simp only [map_mul, map_pow, hxa] at e
    cases j with
    | inl i => simpa [g, T] using e
    | inr k => simpa [χ, s, T] using e
  set R0 : Subring E := Subring.closure ((K' : Set E) ∪ Set.range D.x)
  have hCoordMemSubring : ∀ I, (T I : E) ∈ R0 := fun I => Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have hRal : ∀ c, (alK c : E) ∈ R0 := fun c => Subring.subset_closure (Or.inl (D.al_mem c))
  have hRχ : ∀ c, χ c ∈ R0 := fun c => Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have hRg : ∀ i, g i ∈ R0 := fun i => Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  obtain ⟨h', z', hh'δ, hz'δ, hh'R, hz'R, hh'sep, hz'sep, hgK1, hχK1⟩ :=
    exists_separable_approximation_of_pBasis p D.adjoinImageCoords w isCompleteValuation_of_completeSpace R0 s χ ex hex c0 (fun i => rfl) alK hal1 hρ hcl P T g hP' hCoordMemSubring hRal hRχ
      hRg δ.toNNReal (Real.toNNReal_pos.2 hδ)
  set K1 : Subfield E := Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z')
  have hlt : ∀ a : E, w a < δ.toNNReal → ‖a‖ < δ := fun a ha => by
    have := (valuation_lt_iff_norm_lt _ _).1 ha; rwa [Real.coe_toNNReal _ hδ.le] at this
  refine ⟨h', z', fun i => ⟨mem_closure_of_mem_closure_normedFieldValuation (hh'R i), hlt _ (hh'δ i), (hh'sep i).2⟩,
    fun b => ⟨mem_closure_of_mem_closure_normedFieldValuation (hz'R b), hlt _ (hz'δ b), (hz'sep b).2⟩, fun f => ?_⟩
  have hR : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin D.kst h ≤ (closureSubfield w K1).toSubring.comap D.x := by
    refine Subring.closure_le.2 ?_
    rintro a (ha | ⟨i, rfl⟩)
    · exact hχK1 ⟨a, ha⟩
    · exact hgK1 i
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac f
  refine mem_closure_of_mem_closure_normedFieldValuation ?_
  rw [map_div₀]
  exact (closureSubfield w K1).div_mem (hR ha) (hR hb)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
