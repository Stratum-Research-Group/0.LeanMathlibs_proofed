import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem coe_isUnit_unit_inv {A : Subalgebra Λ TD.Kh} {u : A} (h : IsUnit u) :
    ((↑(h.unit⁻¹) : A) : TD.Kh) = ((u : A) : TD.Kh)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← Subalgebra.coe_mul, h.mul_val_inv, Subalgebra.coe_one]

theorem coe_ne_zero_of_isUnit {A : Subalgebra Λ TD.Kh} {u : A} (h : IsUnit u) : ((u : A) : TD.Kh) ≠ 0 := by
  intro h0
  have := congrArg (fun z : A => (z : TD.Kh)) h.mul_val_inv
  simp only [Subalgebra.coe_mul, h0, zero_mul, Subalgebra.coe_one] at this
  exact zero_ne_one this

theorem exists_isUnit_eq_embedding_pow_of_isUnit_uniformizer (CD : TiltChart TD ek) (hπ : IsUnit CD.D.πR) (l : Fin CD.zc.n) :
    ∃ w : CD.D.R, IsUnit w ∧ (w : TD.Kh) = TD.ι (coordinateValue CD.zc l) ^ CD.zc.C.α l := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := TD.clauses
  obtain ⟨-, ⟨e, -, hX⟩, hπR, -⟩ := tie_of_mem_charts CD.mem
  have hZ : CD.D.πR = ∏ i, CD.D.XR (e i) ^ TD.α i := by
    apply Subtype.ext
    rw [hπR]; push_cast
    exact Finset.prod_congr rfl (fun i _ => by rw [(hX i).1])
  have hxu : ∀ i, IsUnit (CD.D.XR (e i)) := fun i => by
    refine isUnit_of_dvd_unit ?_ hπ
    rw [hZ]
    exact (dvd_pow_self _ (by have := h6 i; omega)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  by_cases hl : l ∈ CD.zc.C.xs
  · obtain ⟨w₀, hw₀, hw₀e⟩ : ∃ w : CD.D.R, IsUnit w ∧ (w : TD.Kh) = TD.ι (coordinateValue CD.zc l) := by
      by_cases hJ : l ∈ CD.P.J
      · let i := CD.P.μ.symm ⟨l, hJ⟩
        obtain ⟨hlu, hle, -⟩ := CD.P.hlam i.1 i.2
        have hμ : (CD.P.μ ⟨i.1, i.2⟩).1 = l := by simp [i]
        refine ⟨CD.D.XR (e i.1) * ↑(hlu.unit⁻¹), (hxu _).mul (Units.isUnit _), ?_⟩
        rw [Subalgebra.coe_mul, coe_isUnit_unit_inv, (hX _).1, ← div_eq_mul_inv]
        have h2 := hle
        rw [hμ] at h2
        exact h2.symm
      · exact CD.P.unitJ l hl hJ
    exact ⟨w₀ ^ CD.zc.C.α l, hw₀.pow _, by rw [SubmonoidClass.coe_pow, hw₀e]⟩
  · exact ⟨1, isUnit_one, by rw [CD.zc.C.α_zero l hl, pow_zero, Subalgebra.coe_one]⟩

theorem span_p_monomial_ne_top (CD : TiltChart TD ek) :
    Ideal.span {(p : CD.D.S), ∏ i, CD.D.C.coord i ^ CD.D.C.α i} ≠ ⊤ := by
  intro htop
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (htop ▸ Submodule.mem_top : (1 : CD.D.S) ∈ _)
  have hπ : IsUnit CD.D.πR := by
    have e1 : CD.D.ι 1 = Ideal.Quotient.mk _ (CD.D.C.monomial ^ 1 * (u * CD.D.C.g + v)) := by
      rw [map_one, ← map_one (Ideal.Quotient.mk _), ← huv, Ideal.Quotient.eq]
      have : u * (p : CD.D.S) + v * ∏ i, CD.D.C.coord i ^ CD.D.C.α i -
          CD.D.C.monomial ^ 1 * (u * CD.D.C.g + v) = u * CD.D.C.definingEquation p := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    obtain ⟨z, hz⟩ := (CD.D.modπ 1).2 1 ⟨_, e1⟩
    rw [pow_one] at hz
    exact isUnit_iff_exists_inv.2 ⟨z, hz.symm⟩
  choose w hw hwe using exists_isUnit_eq_embedding_pow_of_isUnit_uniformizer CD hπ
  have hU : IsUnit (∏ l, w l) := by
    rw [show (∏ l, w l) = ((∏ l, (hw l).unit : CD.D.Rˣ) : CD.D.R) by simp]
    exact Units.isUnit _
  let f : KV := ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV)
  have hf : ((∏ l, w l : CD.D.R) : TD.Kh) = TD.ι f := by
    simp only [f]
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl (fun l _ => by rw [hwe l, map_pow]; rfl)
  obtain ⟨P0, hP0, hR0⟩ := CD.R0_mem
  have hAR0 : ∀ y ∈ CD.zc.A, y ∈ CD.R0 := fun y hy => by rw [hR0]; exact Algebra.subset_adjoin (Or.inl hy)
  have hfN : f ∈ nonUnitsIn CD.R0 := by
    refine ⟨hAR0 _ (∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A).2, fun hU0 => CD.R0_bd ?_⟩
    obtain ⟨-, hf0, hfi⟩ := hU0
    rw [CD.zc.pi _ CD.R0_mem]
    show (1 : KV) ∈ (Submodule.span CD.R0 {f} : Set KV)
    have hmem : (⟨f⁻¹, hfi⟩ : CD.R0) • f ∈ Submodule.span CD.R0 {f} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 : (⟨f⁻¹, hfi⟩ : CD.R0) • f = 1 := by
      rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hf0
    rw [h1] at hmem; exact hmem
  obtain ⟨R, ⟨P, hP, hRP⟩, -, hN⟩ := CD.overR
  have hDR : ∀ y ∈ CD.D.R, y ∈ R := fun y hy => by rw [hRP]; exact Algebra.subset_adjoin (Or.inl hy)
  apply (hN f hfN).2
  refine ⟨hDR _ (hf ▸ (∏ l, w l).2), hf ▸ coe_ne_zero_of_isUnit hU, ?_⟩
  rw [← hf, ← coe_isUnit_unit_inv hU]
  exact hDR _ (Subtype.property _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates
