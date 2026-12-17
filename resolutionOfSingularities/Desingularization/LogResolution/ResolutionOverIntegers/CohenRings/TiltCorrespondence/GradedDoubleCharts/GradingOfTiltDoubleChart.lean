import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChartOfChartMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [hp : Fact p.Prime]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb] {j : ℕ}
variable {r : ℕ} (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem exists_mem_piece_modUniformizerMap_eq_of_isDoubleChartOfTilt (G : TorusGrading Λ K j) (Gb : TorusGrading κ Kb j) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb}
    (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) (g : AA) (hb : AAb) {l : Fin j → ℤ} (hg : (g : K) ∈ G.pc l)
    (hhb : (hb : Kb) ∈ Gb.pc l) (hg0 : (g : K) ≠ 0) (hb0 : (hb : Kb) ≠ 0) (hR : D.R = adjoinInverse AA (g : K))
    (hRb : D.Rb = adjoinInverse AAb (hb : Kb)) (hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (hκ : ∀ (w : Fin j → ℤ) (b : AAb), (b : Kb) ∈ Gb.pc w →
      ∃ a : AA, (a : K) ∈ G.pc w ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)
    (w : Fin j → ℤ) (b : D.Rb) (hw : (b : Kb) ∈ Gb.pc w) :
    ∃ a : D.R, (a : K) ∈ G.pc w ∧ D.e1 a = Ideal.Quotient.mk _ b := by
  have he1 := hT.2.2.2.2.1
  have mA : ∀ a : AA, (a : K) ∈ D.R := fun a => by rw [hR]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ a.2
  have mB : ∀ a : AAb, (a : Kb) ∈ D.Rb := fun a => by rw [hRb]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ a.2
  have mg : (g : K)⁻¹ ∈ D.R := by rw [hR]; exact TiltIntegrality.inv_mem_adjoinInverse _ _
  have mh : (hb : Kb)⁻¹ ∈ D.Rb := by rw [hRb]; exact TiltIntegrality.inv_mem_adjoinInverse _ _
  have hbm : (b : Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv AAb (hb : Kb) := hRb.le b.2
  obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff hb.2 hb0).1 hbm
  obtain ⟨a, ha, e⟩ := hκ (n • l + w) ⟨_, hn⟩ (Gb.mul _ _ _ _ (pow_mem_piece_nsmul Gb hhb n) hw)
  have e1 := he1 a _ ⟨_, mA a⟩ ⟨_, mB ⟨_, hn⟩⟩ e rfl rfl
  have e2 := he1 g hb ⟨_, mA g⟩ ⟨_, mB hb⟩ hgb rfl rfl
  have e3 : D.e1 ⟨_, mg⟩ = Ideal.Quotient.mk _ (⟨_, mh⟩ : D.Rb) := by
    have k1 : D.e1 ⟨_, mA g⟩ * D.e1 ⟨_, mg⟩ = 1 := by
      rw [← map_mul, show (⟨_, mA g⟩ * ⟨_, mg⟩ : D.R) = 1 from Subtype.ext (mul_inv_cancel₀ hg0), map_one]
    have k2 : D.e1 ⟨_, mA g⟩ * Ideal.Quotient.mk _ (⟨_, mh⟩ : D.Rb) = 1 := by
      rw [e2, ← map_mul, show (⟨_, mB hb⟩ * ⟨_, mh⟩ : D.Rb) = 1 from Subtype.ext (mul_inv_cancel₀ hb0), map_one]
    exact (IsUnit.of_mul_eq_one _ k1).mul_left_cancel (k1.trans k2.symm)
  refine ⟨⟨_, mA a⟩ * ⟨_, mg⟩ ^ n, ?_, ?_⟩
  · have := G.mul _ _ _ _ ha (pow_mem_piece_nsmul G (G.inv _ _ hg) n)
    rwa [smul_neg, add_comm (n • l), add_neg_cancel_right] at this
  · rw [map_mul, map_pow, e1, e3, ← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    show (hb : Kb) ^ n * b * ((hb : Kb)⁻¹) ^ n = b
    rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, one_mul]

theorem exists_prod_mem_piece {k L : Type u} [CommRing k] [Field L] [Algebra k L] (G : TorusGrading k L j) {ι : Type} (F : Finset ι)
    (x : ι → L) (h : ∀ i, ∃ w, x i ∈ G.pc w) : ∃ w, ∏ i ∈ F, x i ∈ G.pc w := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simpa using G.one⟩
  | insert a F ha ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨w', hw'⟩ := h a
    exact ⟨_, by rw [Finset.prod_insert ha]; exact G.mul _ _ _ _ hw' hw⟩

theorem isGradedDoubleChart_of_isDoubleChartOfTilt (G : TorusGrading Λ K j) (Gb : TorusGrading κ Kb j) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb}
    (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) (g : AA) (hb : AAb) {l : Fin j → ℤ} (hg : (g : K) ∈ G.pc l)
    (hhb : (hb : Kb) ∈ Gb.pc l) (hg0 : (g : K) ≠ 0) (hb0 : (hb : Kb) ≠ 0) (hR : D.R = adjoinInverse AA (g : K))
    (hRb : D.Rb = adjoinInverse AAb (hb : Kb)) (hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (hκ : ∀ (w : Fin j → ℤ) (b : AAb), (b : Kb) ∈ Gb.pc w →
      ∃ a : AA, (a : K) ∈ G.pc w ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)
    (hXb : ∀ i, ∃ w, ((Xb i : AAb) : Kb) ∈ Gb.pc w) (hI : G.IsHomogeneous D.R) (hIb : Gb.IsHomogeneous D.Rb)
    (𝒢 : GradedChart (p := p) D.C j) (hι : IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι)
    (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
    (hw : ∀ l, ((xb l : D.Rb) : Kb) ∈ Gb.pc (𝒢.wt l)) : IsGradedDoubleChart G Gb D := by
  obtain ⟨d, hd⟩ := exists_prod_mem_piece Gb Finset.univ (fun i => ((Xb i : AAb) : Kb) ^ α i) fun i =>
    (hXb i).elim fun w hw => ⟨_, pow_mem_piece_nsmul Gb hw _⟩
  exact isGradedDoubleChart_of_isGradedChartMap D 𝒢 Gb G hI hι hIb xb hxb hw (dπ := d) (by rw [hT.2.2.2.1]; exact hd)
    (exists_mem_piece_modUniformizerMap_eq_of_isDoubleChartOfTilt AA AAb α X Xb eκ G Gb hT g hb hg hhb hg0 hb0 hR hRb hgb hκ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
